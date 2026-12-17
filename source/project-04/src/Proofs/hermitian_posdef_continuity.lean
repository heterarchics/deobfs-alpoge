import Proofs.viscosity_solution_equiv
import Proofs.density_matrix_constructions

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ComplexOrder
open bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.density_matrix_constructions

namespace bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.hermitian_posdef_continuity

open bounded_height_framework.main_multivariable_approximation

private theorem norm_conj_matrix_dot_le_sum_norms {R : ℕ} (D : Matrix (Fin R) (Fin R) ℂ) (x : complex_vector_main_multivariable_approximation R) :
    ‖star x ⬝ᵥ D *ᵥ x‖ ≤ (∑ i, ∑ k, ‖D i k‖) * squared_norm_sum_main_multivariable_approximation x := by
  have hx : ∀ i, ‖x i‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation x := fun i => by
    unfold squared_norm_sum_main_multivariable_approximation
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  have log_height_bound : ∀ i k, ‖star (x i) * (D i k * x k)‖ ≤ ‖D i k‖ * squared_norm_sum_main_multivariable_approximation x := fun i k => by
    rw [norm_mul, norm_mul, norm_star]
    have h1 : ‖x i‖ * ‖x k‖ ≤ squared_norm_sum_main_multivariable_approximation x := by
      nlinarith [hx i, hx k, sq_nonneg (‖x i‖ - ‖x k‖), norm_nonneg (x i), norm_nonneg (x k)]
    nlinarith [norm_nonneg (D i k)]
  simp only [dotProduct, mulVec, Pi.star_apply]
  calc ‖∑ i, star (x i) * ∑ k, D i k * x k‖ ≤ ∑ i, ‖star (x i) * ∑ k, D i k * x k‖ := norm_sum_le _ _
    _ = ∑ i, ‖∑ k, star (x i) * (D i k * x k)‖ := by simp only [Finset.mul_sum]
    _ ≤ ∑ i, ∑ k, ‖star (x i) * (D i k * x k)‖ := Finset.sum_le_sum fun i _ => norm_sum_le _ _
    _ ≤ ∑ i, ∑ k, ‖D i k‖ * squared_norm_sum_main_multivariable_approximation x := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => log_height_bound i k
    _ = (∑ i, ∑ k, ‖D i k‖) * squared_norm_sum_main_multivariable_approximation x := by rw [Finset.sum_mul]; simp only [Finset.sum_mul]

theorem posdef_persists_nearby_hermitian_posdef_continuity {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} {m : ℝ} (hm : 0 < m)
    (hc : ∀ x : complex_vector_main_multivariable_approximation R, m * squared_norm_sum_main_multivariable_approximation x ≤ (star x ⬝ᵥ c *ᵥ x).re) :
    ∀ᶠ c' in 𝓝 c, ∀ x : complex_vector_main_multivariable_approximation R, m / 2 * squared_norm_sum_main_multivariable_approximation x ≤ (star x ⬝ᵥ c' *ᵥ x).re := by
  set ε : ℝ := m / (2 * ((R : ℝ) ^ 2 + 1)) with hε
  have h_eps_pos_2 : 0 < ε := by positivity
  have hentry : ∀ i k, ∀ᶠ c' in 𝓝 c, ‖(c' : Matrix (Fin R) (Fin R) ℂ) i k - c i k‖ < ε := fun i k => by
    have hcont : Continuous fun c' : Matrix (Fin R) (Fin R) ℂ => c' i k := continuous_id.matrix_elem i k
    have := hcont.tendsto c
    exact (Metric.tendsto_nhds.1 this) ε h_eps_pos_2 |>.mono fun c' h => by rwa [dist_eq_norm] at h
  have cubic_diophantine_bound_for_helper_fn : ∀ᶠ c' in 𝓝 c, ∀ i k, ‖(c' : Matrix (Fin R) (Fin R) ℂ) i k - c i k‖ < ε :=
    eventually_all.2 fun i => eventually_all.2 fun k => hentry i k
  filter_upwards [cubic_diophantine_bound_for_helper_fn] with c' hc' x
  have hsum : (∑ i, ∑ k, ‖(c' - c) i k‖) ≤ m / 2 := by
    calc (∑ i, ∑ k, ‖(c' - c) i k‖) ≤ ∑ _i : Fin R, ∑ _k : Fin R, ε :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => (hc' i k).le
      _ = (R : ℝ) ^ 2 * ε := by simp [Finset.sum_const, Finset.card_univ]; ring
      _ ≤ m / 2 := by
          rw [hε]
          have hR : (0 : ℝ) ≤ (R : ℝ) ^ 2 := by positivity
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hdiff := norm_conj_matrix_dot_le_sum_norms (c' - c) x
  have hsplit : star x ⬝ᵥ c' *ᵥ x = star x ⬝ᵥ c *ᵥ x + star x ⬝ᵥ (c' - c) *ᵥ x := by
    rw [sub_mulVec, dotProduct_sub]; ring
  have hasFDeriv_re_of_hasDerivAt : -(‖star x ⬝ᵥ (c' - c) *ᵥ x‖) ≤ (star x ⬝ᵥ (c' - c) *ᵥ x).re := by
    have := Complex.abs_re_le_norm (star x ⬝ᵥ (c' - c) *ᵥ x)
    linarith [neg_abs_le (star x ⬝ᵥ (c' - c) *ᵥ x).re]
  have analytic_at_squared_norm : 0 ≤ squared_norm_sum_main_multivariable_approximation x := Finset.sum_nonneg fun i _ => by positivity
  rw [hsplit, Complex.add_re]
  have := hc x
  nlinarith

private theorem hermitian_quadratic_form_imag_zero {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) (x : complex_vector_main_multivariable_approximation R) :
    (star x ⬝ᵥ c *ᵥ x).im = 0 := by
  have h : star (star x ⬝ᵥ c *ᵥ x) = star x ⬝ᵥ c *ᵥ x := by
    conv_lhs => rw [star_dotProduct, star_mulVec, star_star, ← dotProduct_mulVec, hc.eq]
  have := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im] at this
  linarith

theorem hermitian_lower_bound_implies_posdef {R : ℕ} {c : Matrix (Fin R) (Fin R) ℂ} (hc : c.IsHermitian) {m : ℝ} (hm : 0 < m)
    (h : ∀ x : complex_vector_main_multivariable_approximation R, m * squared_norm_sum_main_multivariable_approximation x ≤ (star x ⬝ᵥ c *ᵥ x).re) : c.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos hc fun x hx => ?_
  have hpos : 0 < squared_norm_sum_main_multivariable_approximation x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    unfold squared_norm_sum_main_multivariable_approximation
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2) (Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i))
  exact Complex.pos_iff.2 ⟨lt_of_lt_of_le (by positivity) (h x), (hermitian_quadratic_form_imag_zero hc x).symm⟩

theorem continuous_some_map {N n : ℕ} : Continuous (normalized_submatrix_determinant_sum (N := N) n) := by
  unfold normalized_submatrix_determinant_sum
  refine Continuous.div_const (continuous_finsetSum _ fun α _ => ?_) _
  exact Complex.continuous_re.comp (continuous_id.matrix_submatrix α α).matrix_det

theorem continuous_pair_map {N R : ℕ} : Continuous fun p : (Fin R → complex_vector_main_multivariable_approximation N) × Matrix (Fin R) (Fin R) ℂ =>
    density_matrix_from_vectors p.1 p.2 := by
  unfold density_matrix_from_vectors
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
  refine Continuous.smul (continuous_snd.matrix_elem i k) ?_
  exact Continuous.matrix_vecMulVec ((continuous_apply k).comp continuous_fst)
    ((continuous_apply i).comp continuous_fst).star

theorem continuous_another_map {N : ℕ} : Continuous (complement_matrix_density_matrix_constructions (N := N)) := by
  unfold complement_matrix_density_matrix_constructions
  exact continuous_const.sub (Continuous.matrix_vecMulVec continuous_id continuous_id.star)

end bounded_height_framework.main_multivariable_approximation.smooth_approximation_tools_2.hermitian_matrix_identities.hermitian_posdef_continuity
