import Mathlib
import Proofs.theta_series_modular
import Proofs.eigenvalue_summability_bounds
import Proofs.symmetrization_matrix_bounds

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology matrix_quadratic_form_bounds.good_uniformization_hypotheses.summability_and_eigenvalues matrix_quadratic_form_bounds.good_uniformization_hypotheses.symmetrization_bounds

variable {g : ℕ}

private def int_to_complex_embedding_symmetric_matrix_foundation (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

private def continuous_linear_form (n : Fin g → ℤ) : (upper_triangle_function g × (Fin g → ℂ)) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => 2 * Real.pi * I * (int_to_complex_embedding_symmetric_matrix_foundation n ⬝ᵥ sym e.1 *ᵥ int_to_complex_embedding_symmetric_matrix_foundation n / 2 + int_to_complex_embedding_symmetric_matrix_foundation n ⬝ᵥ e.2)
      map_add' := fun e e' => by
        simp only [Prod.fst_add, Prod.snd_add, sym_additive, add_mulVec, dotProduct_add]
        ring
      map_smul' := fun c e => by
        simp only [Prod.smul_fst, Prod.smul_snd, sym_smul_x, smul_mulVec, dotProduct_smul,
          smul_eq_mul, RingHom.id_apply]
        ring }

private lemma continuous_linear_form_apply (n : Fin g → ℤ) (e : upper_triangle_function g × (Fin g → ℂ)) :
    continuous_linear_form n e = 2 * Real.pi * I * (int_to_complex_embedding_symmetric_matrix_foundation n ⬝ᵥ sym e.1 *ᵥ int_to_complex_embedding_symmetric_matrix_foundation n / 2 + int_to_complex_embedding_symmetric_matrix_foundation n ⬝ᵥ e.2) :=
  rfl

private def neg_inr_component (y : topologically_generates g → ℂ) : Fin g → ℂ := fun j => -y (.inr j)

private def inl_component (y : topologically_generates g → ℂ) : Fin g → ℂ := fun j => y (.inl j)

private def quadratic_form_value_symmetric_matrix_foundation (v : upper_triangle_function g) (y : topologically_generates g → ℂ) : ℂ :=
  ex (neg_inr_component y ⬝ᵥ sym v *ᵥ neg_inr_component y / 2 + neg_inr_component y ⬝ᵥ inl_component y / 2)

private def linear_combination_sym (v : upper_triangle_function g) (y : topologically_generates g → ℂ) : Fin g → ℂ :=
  sym v *ᵥ neg_inr_component y + inl_component y

private lemma fst_component_analytic (k : finset_inr_univ g) (q : upper_triangle_function g × (topologically_generates g → ℂ)) :
    AnalyticAt ℂ (fun p : upper_triangle_function g × (topologically_generates g → ℂ) => p.1 k) q :=
  ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℂ (upper_triangle_function g) (topologically_generates g → ℂ))).analyticAt q

private lemma snd_component_analytic (k : topologically_generates g) (q : upper_triangle_function g × (topologically_generates g → ℂ)) :
    AnalyticAt ℂ (fun p : upper_triangle_function g × (topologically_generates g → ℂ) => p.2 k) q :=
  ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℂ (upper_triangle_function g) (topologically_generates g → ℂ))).analyticAt q

private lemma sym_matrix_entry_analytic (i j : Fin g) (q : upper_triangle_function g × (topologically_generates g → ℂ)) :
    AnalyticAt ℂ (fun p : upper_triangle_function g × (topologically_generates g → ℂ) => sym p.1 i j) q := by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dite_eq_left h]
    exact fst_component_analytic _ q
  · simp only [sym, of_apply, dite_eq_right h]
    exact fst_component_analytic _ q

private lemma linear_combination_analytic (q : upper_triangle_function g × (topologically_generates g → ℂ)) :
    AnalyticAt ℂ (fun p : upper_triangle_function g × (topologically_generates g → ℂ) => linear_combination_sym p.1 p.2) q := by
  show AnalyticAt ℂ (fun p : upper_triangle_function g × (topologically_generates g → ℂ) => fun i => linear_combination_sym p.1 p.2 i) q
  refine AnalyticAt.pi fun i => ?_
  have h1 := fun j => sym_matrix_entry_analytic i j q
  have h2 := fun k => snd_component_analytic (g := g) k q
  simp only [linear_combination_sym, Pi.add_apply, mulVec, dotProduct, neg_inr_component, inl_component]
  fun_prop

private lemma quadratic_form_analytic_symmetric_matrix_foundation (q : upper_triangle_function g × (topologically_generates g → ℂ)) :
    AnalyticAt ℂ (fun p : upper_triangle_function g × (topologically_generates g → ℂ) => quadratic_form_value_symmetric_matrix_foundation p.1 p.2) q := by
  have h1 := fun i j => sym_matrix_entry_analytic (g := g) i j q
  have h2 := fun k => snd_component_analytic (g := g) k q
  simp only [quadratic_form_value_symmetric_matrix_foundation, ex, mulVec, dotProduct, neg_inr_component, inl_component]
  fun_prop


private lemma operator_norm_bound_symmetric_matrix_foundation (n : Fin g → ℤ) :
    ‖continuous_linear_form n‖ ≤ 2 * Real.pi * ((g : ℝ) ^ 2 * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ ^ 2 + g * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [continuous_linear_form_apply]
  have hQ := (dot_product_norm_bound_symmetrization_bounds (int_to_complex_embedding_symmetric_matrix_foundation n) (sym e.1 *ᵥ int_to_complex_embedding_symmetric_matrix_foundation n)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sym_matvec_norm_bound e.1 (int_to_complex_embedding_symmetric_matrix_foundation n))
      (norm_nonneg _)) (Nat.cast_nonneg g))
  have hL := dot_product_norm_bound_symmetrization_bounds (int_to_complex_embedding_symmetric_matrix_foundation n) e.2
  have h1 : ‖e.1‖ ≤ ‖e‖ := norm_fst_le e
  have h2 : ‖e.2‖ ≤ ‖e‖ := norm_snd_le e
  have hN := norm_nonneg (int_to_complex_embedding_symmetric_matrix_foundation n)
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_coeff_eq_15 : (g : ℝ) ^ 2 * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ ^ 2 * ‖e.1‖ ≤ (g : ℝ) ^ 2 * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ ^ 2 * ‖e‖ :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h2' : (g : ℝ) * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ * ‖e.2‖ ≤ (g : ℝ) * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ * ‖e‖ :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have bound_add_diophantine_approximation_bounds_7 : ‖int_to_complex_embedding_symmetric_matrix_foundation n ⬝ᵥ sym e.1 *ᵥ int_to_complex_embedding_symmetric_matrix_foundation n / 2 + int_to_complex_embedding_symmetric_matrix_foundation n ⬝ᵥ e.2‖ ≤
      ‖int_to_complex_embedding_symmetric_matrix_foundation n ⬝ᵥ sym e.1 *ᵥ int_to_complex_embedding_symmetric_matrix_foundation n‖ / 2 + ‖int_to_complex_embedding_symmetric_matrix_foundation n ⬝ᵥ e.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
  have hnn : 0 ≤ ‖int_to_complex_embedding_symmetric_matrix_foundation n ⬝ᵥ sym e.1 *ᵥ int_to_complex_embedding_symmetric_matrix_foundation n‖ := norm_nonneg _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hpi := Real.pi_pos
  nlinarith

private lemma imaginary_part_dot_product_symmetric_matrix_foundation_2 (A : triplet_structure g) (n : Fin g → ℤ) :
    (int_to_complex_embedding_symmetric_matrix_foundation n ⬝ᵥ A *ᵥ int_to_complex_embedding_symmetric_matrix_foundation n).im = (fun j => (n j : ℝ)) ⬝ᵥ A.map im *ᵥ fun j => (n j : ℝ) := by
  simp [dotProduct, mulVec, int_to_complex_embedding_symmetric_matrix_foundation, Complex.im_sum, Complex.mul_im, Finset.mul_sum]

private lemma real_complex_norm_equal (n : Fin g → ℤ) : ‖(fun j => (n j : ℝ))‖ = ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ := by
  have h : ∀ j, ‖(n j : ℝ)‖ = ‖int_to_complex_embedding_symmetric_matrix_foundation n j‖ := fun j => by simp [int_to_complex_embedding_symmetric_matrix_foundation]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
  · rw [h j]
    exact norm_le_pi_norm (int_to_complex_embedding_symmetric_matrix_foundation n) j
  · rw [← h j]
    exact norm_le_pi_norm (fun j => (n j : ℝ)) j

private lemma real_part_phase_quadratic_bound {v : upper_triangle_function g} {m : ℝ}
    (hm : ∀ x : Fin g → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ (sym v).map im *ᵥ x) (n : Fin g → ℤ) (z : Fin g → ℂ) :
    (continuous_linear_form n (v, z)).re ≤ -(Real.pi * m * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ ^ 2) + 2 * Real.pi * g * ‖z‖ * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ := by
  have hasFDeriv_re_of_hasDerivAt : (continuous_linear_form n (v, z)).re = -(Real.pi * (int_to_complex_embedding_symmetric_matrix_foundation n ⬝ᵥ sym v *ᵥ int_to_complex_embedding_symmetric_matrix_foundation n).im) -
      2 * Real.pi * (int_to_complex_embedding_symmetric_matrix_foundation n ⬝ᵥ z).im := by
    rw [continuous_linear_form_apply]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hQ := hm (fun j => (n j : ℝ))
  rw [real_complex_norm_equal, ← imaginary_part_dot_product_symmetric_matrix_foundation_2] at hQ
  have hL : -(int_to_complex_embedding_symmetric_matrix_foundation n ⬝ᵥ z).im ≤ g * (‖int_to_complex_embedding_symmetric_matrix_foundation n‖ * ‖z‖) :=
    (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (dot_product_norm_bound_symmetrization_bounds _ _))
  have hpi := Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left hQ hpi.le
  have h2 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  rw [hasFDeriv_re_of_hasDerivAt]
  nlinarith

private lemma linear_map_additivity_symmetric_matrix_foundation (v : upper_triangle_function g) (y η : topologically_generates g → ℂ) (s : ℂ) :
    linear_combination_sym v (y + s • η) = linear_combination_sym v y + s • linear_combination_sym v η := by
  have h1 : neg_inr_component (y + s • η) = neg_inr_component y + s • neg_inr_component η := by
    ext j; simp only [neg_inr_component, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : inl_component (y + s • η) = inl_component y + s • inl_component η := by
    ext j; simp only [inl_component, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [linear_combination_sym, h1, h2, mulVec_add, mulVec_smul, smul_add]
  abel

private lemma gaussian_quadratic_expansion (v : upper_triangle_function g) (y η : topologically_generates g → ℂ) (s : ℂ) :
    quadratic_form_value_symmetric_matrix_foundation v (y + s • η) = exp (2 * Real.pi * I *
      ((neg_inr_component y ⬝ᵥ sym v *ᵥ neg_inr_component y / 2 + neg_inr_component y ⬝ᵥ inl_component y / 2) +
        s * (neg_inr_component η ⬝ᵥ sym v *ᵥ neg_inr_component y +
          (neg_inr_component η ⬝ᵥ inl_component y + neg_inr_component y ⬝ᵥ inl_component η) / 2) +
        s ^ 2 * (neg_inr_component η ⬝ᵥ sym v *ᵥ neg_inr_component η / 2 + neg_inr_component η ⬝ᵥ inl_component η / 2))) := by
  have h1 : neg_inr_component (y + s • η) = neg_inr_component y + s • neg_inr_component η := by
    ext j; simp only [neg_inr_component, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : inl_component (y + s • η) = inl_component y + s • inl_component η := by
    ext j; simp only [inl_component, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc := symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 (sym_is_symmetric_symmetrization_bounds v) (neg_inr_component y) (neg_inr_component η)
  rw [quadratic_form_value_symmetric_matrix_foundation, ex, h1, h2]
  congr 1
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [hc]
  ring

private lemma symplectic_form_decomposition_symmetric_matrix_foundation (η X : topologically_generates g → ℂ) :
    η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ X = (fun j => η (.inr j)) ⬝ᵥ (fun j => X (.inl j)) -
      (fun j => η (.inl j)) ⬝ᵥ (fun j => X (.inr j)) := by
  simp only [Matrix.J, dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
    zero_mulVec, neg_mulVec, one_mulVec, Pi.neg_apply, zero_add, add_zero,
    Function.comp_apply, mul_neg, Finset.sum_neg_distrib]
  ring
private lemma theta_term_factorization_symmetric_matrix_foundation (v : upper_triangle_function g) (y : topologically_generates g → ℂ) (n : Fin g → ℤ) :
    positive_definite_endomorphism (sym v) y n = quadratic_form_value_symmetric_matrix_foundation v y * exp (continuous_linear_form n (v, linear_combination_sym v y)) := by
  have hs := sym_is_symmetric_symmetrization_bounds v
  have e1 : neg_inr_component y = fun j => -y (.inr j) := rfl
  have e2 : inl_component y = fun j => y (.inl j) := rfl
  have g_inverse_lipschitz : int_to_complex_embedding_symmetric_matrix_foundation n = fun j => (n j : ℂ) := rfl
  simp only [positive_definite_endomorphism, quadratic_form_value_symmetric_matrix_foundation, continuous_linear_form_apply, linear_combination_sym, ex, e1, e2, g_inverse_lipschitz]
  rw [← Complex.exp_add]
  congr 1
  have key : ∀ u w : Fin g → ℂ, u ⬝ᵥ sym v *ᵥ w = w ⬝ᵥ sym v *ᵥ u := fun u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]
  set a : Fin g → ℂ := fun j => -y (.inr j)
  set b : Fin g → ℂ := fun j => y (.inl j)
  set m : Fin g → ℂ := fun j => (n j : ℂ)
  have hu : (fun j => (n j : ℂ) - y (.inr j)) = m + a := by
    ext j; simp [m, a, sub_eq_add_neg]
  have hy : (fun j => y (.inr j)) = -a := by ext j; simp [a]
  rw [hu, hy, key (m + a) (m + a)]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, neg_dotProduct]
  rw [key a m]
  ring

private lemma theta_series_as_sum (v : upper_triangle_function g) (y : topologically_generates g → ℂ) :
    base_scale_factor (sym v) y = quadratic_form_value_symmetric_matrix_foundation v y * ∑' n, exp (continuous_linear_form n (v, linear_combination_sym v y)) := by
  simp only [base_scale_factor, theta_term_factorization_symmetric_matrix_foundation, tsum_mul_left]

private lemma summability_with_exponential_decay_symmetric_matrix_foundation {v : upper_triangle_function g} (boolean_component_weight : v ∈ transcendence_flatness_framework g) (z : Fin g → ℂ) :
    ∃ r > 0, Summable fun n : Fin g → ℤ =>
      (1 + ‖int_to_complex_embedding_symmetric_matrix_foundation n‖) * Real.exp ((continuous_linear_form n (v, z)).re + r * ‖continuous_linear_form n‖) := by
  obtain ⟨-, hY⟩ : sym v ∈ symm_implies g := boolean_component_weight
  obtain ⟨m, hm, map_witt_vector_eq⟩ := posdef_matrix_lower_eigenvalue_bound hY
  set r : ℝ := m / (4 * ((g : ℝ) ^ 2 + 1)) with hr
  have hr0 : 0 < r := by positivity
  have place_log_norm_eq : r * (g : ℝ) ^ 2 ≤ m / 4 := by
    rw [hr, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (g : ℝ)]
  set D : ℝ := 2 * Real.pi * g * (‖z‖ + r) with hD
  set c : ℝ := 1 / ((g : ℝ) + 1) with hc
  have hc0 : 0 < c := by positivity
  have hcg : c * g ≤ 1 := by
    rw [hc, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  set K : ℝ := (D + 2) ^ 2 / (2 * Real.pi * m) with hK
  have hpi := Real.pi_pos
  refine ⟨r, hr0, ((product_summable_from_summable_summability_and_eigenvalues (fun x => (Real.exp_pos _).le)
    (summable_exp_neg_c_abs hc0) g).mul_left (Real.exp K)).of_nonneg_of_le
      (fun n => by positivity) fun n => ?_⟩
  have valuation_bound_submodule_2 : 0 ≤ ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ := norm_nonneg _
  have hnorm := operator_norm_bound_symmetric_matrix_foundation n
  have hasFDeriv_re_of_hasDerivAt := real_part_phase_quadratic_bound map_witt_vector_eq n z
  have hsum : c * ∑ j, |(n j : ℝ)| ≤ ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ := by
    have hs1 : ∑ j, |(n j : ℝ)| ≤ g * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ :=
      calc ∑ j, |(n j : ℝ)| ≤ ∑ _j : Fin g, ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ := Finset.sum_le_sum fun j _ => by
            have hj : |(n j : ℝ)| = ‖int_to_complex_embedding_symmetric_matrix_foundation n j‖ := by simp [int_to_complex_embedding_symmetric_matrix_foundation]
            rw [hj]
            exact norm_le_pi_norm (int_to_complex_embedding_symmetric_matrix_foundation n) j
        _ = g * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ := by simp
    nlinarith [mul_le_mul_of_nonneg_left hs1 hc0.le, mul_le_mul_of_nonneg_right hcg valuation_bound_submodule_2]
  have H_product_rule : ∏ j, Real.exp (-(c * |(n j : ℝ)|)) = Real.exp (-(c * ∑ j, |(n j : ℝ)|)) := by
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [H_product_rule, ← Real.exp_add]
  have h1 := mul_le_mul_of_nonneg_left hnorm hr0.le
  have h2 : 2 * Real.pi * (r * (g : ℝ) ^ 2) * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ ^ 2 ≤
      2 * Real.pi * (m / 4) * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ ^ 2 := by gcongr
  have hsq : -(Real.pi * m / 2) * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ ^ 2 + (D + 2) * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ ≤ K := by
    rw [← sub_nonneg]
    have h : K - (-(Real.pi * m / 2) * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ ^ 2 + (D + 2) * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖) =
        (Real.pi * m * ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ - (D + 2)) ^ 2 / (2 * Real.pi * m) := by
      rw [hK]
      field_simp
      ring
    rw [h]
    positivity
  calc (1 + ‖int_to_complex_embedding_symmetric_matrix_foundation n‖) * Real.exp ((continuous_linear_form n (v, z)).re + r * ‖continuous_linear_form n‖)
      ≤ Real.exp ‖int_to_complex_embedding_symmetric_matrix_foundation n‖ * Real.exp ((continuous_linear_form n (v, z)).re + r * ‖continuous_linear_form n‖) := by
        gcongr
        linarith [Real.add_one_le_exp ‖int_to_complex_embedding_symmetric_matrix_foundation n‖]
    _ = Real.exp (‖int_to_complex_embedding_symmetric_matrix_foundation n‖ + ((continuous_linear_form n (v, z)).re + r * ‖continuous_linear_form n‖)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (K + -(c * ∑ j, |(n j : ℝ)|)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [hD] at hsq
        nlinarith

private lemma summable_perturbation_in_ball {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ι → ℂ} {ℓ : ι → E →L[ℂ] ℂ} {e e' : E} {r : ℝ}
    (hs : Summable fun n => ‖c n‖ * Real.exp ((ℓ n e).re + r * ‖ℓ n‖)) (he : e' ∈ Metric.ball e r) :
    Summable fun n => c n * exp (ℓ n e') := by
  refine Summable.of_norm_bounded hs fun n => ?_
  rw [norm_mul, Complex.norm_exp]
  gcongr
  have h1 : (ℓ n e').re = (ℓ n e).re + (ℓ n (e' - e)).re := by simp [map_sub]
  have h2 : (ℓ n (e' - e)).re ≤ ‖ℓ n‖ * ‖e' - e‖ :=
    (re_le_norm _).trans ((ℓ n).le_opNorm _)
  have h3 : ‖e' - e‖ < r := by rwa [← dist_eq_norm]
  nlinarith [norm_nonneg (ℓ n), norm_nonneg (e' - e)]

private lemma dft_coefficient_identity (v : upper_triangle_function g) (y : topologically_generates g → ℂ) (j : Fin g)
    (h1 : Summable fun n => exp (continuous_linear_form n (v, linear_combination_sym v y)))
    (h2 : Summable fun n => int_to_complex_embedding_symmetric_matrix_foundation n j * exp (continuous_linear_form n (v, linear_combination_sym v y))) :
    tau_shifted_sum (sym v) y j = quadratic_form_value_symmetric_matrix_foundation v y * (∑' n, int_to_complex_embedding_symmetric_matrix_foundation n j * exp (continuous_linear_form n (v, linear_combination_sym v y)) +
      neg_inr_component y j * ∑' n, exp (continuous_linear_form n (v, linear_combination_sym v y))) := by
  have log_height_bound_2 : ∀ n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * positive_definite_endomorphism (sym v) y n =
      quadratic_form_value_symmetric_matrix_foundation v y * (int_to_complex_embedding_symmetric_matrix_foundation n j * exp (continuous_linear_form n (v, linear_combination_sym v y)) +
        neg_inr_component y j * exp (continuous_linear_form n (v, linear_combination_sym v y))) := by
    intro n
    rw [theta_term_factorization_symmetric_matrix_foundation]
    simp only [int_to_complex_embedding_symmetric_matrix_foundation, neg_inr_component]
    ring
  show ∑' n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * positive_definite_endomorphism (sym v) y n = _
  simp_rw [log_height_bound_2]
  rw [tsum_mul_left, h2.tsum_add (h1.mul_left _), tsum_mul_left]

private lemma rational_to_complex_theta (τ : triplet_structure g) (y : topologically_generates g → ℚ) : coefficient_true_branch τ y = base_scale_factor τ fun i => (y i : ℂ) := by
  simp only [coefficient_true_branch, base_scale_factor, positive_definite_endomorphism]
  congr 1
  ext n
  congr 1
  have hu : (fun j => (n j : ℂ) + -((y (.inr j) : ℚ) : ℂ)) = fun j => (n j : ℂ) - ((y (.inr j) : ℚ) : ℂ) := by
    ext j; ring
  have ha : (fun j => -((y (.inr j) : ℚ) : ℂ)) = -fun j => ((y (.inr j) : ℚ) : ℂ) := rfl
  rw [hu, ha, neg_dotProduct]
  ring

private lemma analyticity_of_sym_eval (hM : analytic_sum_exp_series) {v : upper_triangle_function g} (boolean_component_weight : v ∈ transcendence_flatness_framework g) (y : topologically_generates g → ℂ) :
    AnalyticAt ℂ (fun p : upper_triangle_function g × (topologically_generates g → ℂ) => base_scale_factor (sym p.1) p.2) (v, y) := by
  obtain ⟨r, hr, hs⟩ := summability_with_exponential_decay_symmetric_matrix_foundation boolean_component_weight (linear_combination_sym v y)
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(1 : ℂ)‖ * Real.exp ((continuous_linear_form n (v, linear_combination_sym v y)).re + r * ‖continuous_linear_form n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [norm_one]
      gcongr
      linarith [norm_nonneg (int_to_complex_embedding_symmetric_matrix_foundation n)]
  have hG := (hM (upper_triangle_function g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => (1 : ℂ)) continuous_linear_form
    (v, linear_combination_sym v y) r hr hs1).1
  have hcomp : AnalyticAt ℂ (fun p : upper_triangle_function g × (topologically_generates g → ℂ) => (p.1, linear_combination_sym p.1 p.2)) (v, y) :=
    analyticAt_fst.prod (linear_combination_analytic _)
  refine ((quadratic_form_analytic_symmetric_matrix_foundation (v, y)).mul (hG.comp_of_eq hcomp rfl)).congr
    (Eventually.of_forall fun p => ?_)
  show quadratic_form_value_symmetric_matrix_foundation p.1 p.2 * ∑' n, 1 * exp (continuous_linear_form n (p.1, linear_combination_sym p.1 p.2)) =
    base_scale_factor (sym p.1) p.2
  rw [theta_series_as_sum]
  simp only [one_mul]

private lemma component_analytic (hM : analytic_sum_exp_series) {v : upper_triangle_function g} (boolean_component_weight : v ∈ transcendence_flatness_framework g) (y : topologically_generates g → ℂ) (j : Fin g) :
    AnalyticAt ℂ (fun p : upper_triangle_function g × (topologically_generates g → ℂ) => tau_shifted_sum (sym p.1) p.2 j) (v, y) := by
  obtain ⟨r, hr, hs⟩ := summability_with_exponential_decay_symmetric_matrix_foundation boolean_component_weight (linear_combination_sym v y)
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(1 : ℂ)‖ * Real.exp ((continuous_linear_form n (v, linear_combination_sym v y)).re + r * ‖continuous_linear_form n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [norm_one]
      gcongr
      linarith [norm_nonneg (int_to_complex_embedding_symmetric_matrix_foundation n)]
  have hsj : Summable fun n : Fin g → ℤ =>
      ‖int_to_complex_embedding_symmetric_matrix_foundation n j‖ * Real.exp ((continuous_linear_form n (v, linear_combination_sym v y)).re + r * ‖continuous_linear_form n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      gcongr
      linarith [norm_le_pi_norm (int_to_complex_embedding_symmetric_matrix_foundation n) j]
  have hG := (hM (upper_triangle_function g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => (1 : ℂ)) continuous_linear_form
    (v, linear_combination_sym v y) r hr hs1).1
  have hH := (hM (upper_triangle_function g × (Fin g → ℂ)) (Fin g → ℤ) (fun n => int_to_complex_embedding_symmetric_matrix_foundation n j) continuous_linear_form
    (v, linear_combination_sym v y) r hr hsj).1
  have hcomp : AnalyticAt ℂ (fun p : upper_triangle_function g × (topologically_generates g → ℂ) => (p.1, linear_combination_sym p.1 p.2)) (v, y) :=
    analyticAt_fst.prod (linear_combination_analytic _)
  have hu : AnalyticAt ℂ (fun p : upper_triangle_function g × (topologically_generates g → ℂ) => neg_inr_component p.2 j) (v, y) :=
    (snd_component_analytic _ (v, y)).neg
  refine ((quadratic_form_analytic_symmetric_matrix_foundation (v, y)).mul ((hH.comp_of_eq hcomp rfl).add
    (hu.mul (hG.comp_of_eq hcomp rfl)))).congr ?_
  have hball : ∀ᶠ p in 𝓝 (v, y), (p.1, linear_combination_sym p.1 p.2) ∈ Metric.ball (v, linear_combination_sym v y) r :=
    hcomp.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hball] with p hp
  rw [dft_coefficient_identity p.1 p.2 j (by simpa using summable_perturbation_in_ball hs1 hp) (summable_perturbation_in_ball hsj hp)]
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, one_mul]

private lemma fderiv_theta_series (hM : analytic_sum_exp_series) {v : upper_triangle_function g} (boolean_component_weight : v ∈ transcendence_flatness_framework g) (y : topologically_generates g → ℂ) (η : topologically_generates g → ℂ) :
    fderiv ℂ (base_scale_factor (sym v)) y η = -(2 * Real.pi * I) * (η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ
      (fromRows (sym v) (1 : triplet_structure g) *ᵥ tau_shifted_sum (sym v) y + (base_scale_factor (sym v) y / 2) • y)) := by
  have hτ := sym_is_symmetric_symmetrization_bounds v
  obtain ⟨r, hr, hs⟩ := summability_with_exponential_decay_symmetric_matrix_foundation boolean_component_weight (linear_combination_sym v y)
  set e0 : upper_triangle_function g × (Fin g → ℂ) := (v, linear_combination_sym v y) with he0
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(fun _ => (1 : ℂ)) n‖ * Real.exp ((continuous_linear_form n e0).re + r * ‖continuous_linear_form n‖) := by
    refine hs.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    rw [norm_one]
    gcongr
    linarith [norm_nonneg (int_to_complex_embedding_symmetric_matrix_foundation n)]
  obtain ⟨hA, hD⟩ := hM (upper_triangle_function g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => 1) continuous_linear_form e0 r hr hs1
  simp only [one_mul] at hA hD
  set G : upper_triangle_function g × (Fin g → ℂ) → ℂ := fun e => ∑' n, exp (continuous_linear_form n e) with hG
  have hsj : ∀ j, Summable fun n => int_to_complex_embedding_symmetric_matrix_foundation n j * exp (continuous_linear_form n e0) := fun j =>
    summable_perturbation_in_ball (c := fun n => int_to_complex_embedding_symmetric_matrix_foundation n j) (hs.of_nonneg_of_le (fun n => by positivity)
      (fun n => by gcongr; exact (norm_le_pi_norm (int_to_complex_embedding_symmetric_matrix_foundation n) j).trans (le_add_of_nonneg_left zero_le_one)))
      (Metric.mem_ball_self hr)
  have hs0 : Summable fun n => exp (continuous_linear_form n e0) := by
    simpa using summable_perturbation_in_ball hs1 (Metric.mem_ball_self hr)
  set S : Fin g → ℂ := fun j => ∑' n, int_to_complex_embedding_symmetric_matrix_foundation n j * exp (continuous_linear_form n e0) with hS
  set P := quadratic_form_value_symmetric_matrix_foundation v y with hP
  have hW : tau_shifted_sum (sym v) y = P • (S + G e0 • neg_inr_component y) := by
    ext j
    rw [dft_coefficient_identity v y j hs0 (hsj j)]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hS, hG]
    ring
  have hT : base_scale_factor (sym v) y = P * G e0 := theta_series_as_sum v y
  set w : upper_triangle_function g × (Fin g → ℂ) := (0, linear_combination_sym v η) with hw
  have h_denominator_bound : fderiv ℂ G e0 w = 2 * Real.pi * I * (linear_combination_sym v η ⬝ᵥ S) := by
    refine (hD w).unique ?_
    have hsum := (hasSum_sum fun j (_ : j ∈ Finset.univ) =>
      ((hsj j).hasSum.mul_left (linear_combination_sym v η j))).mul_left (2 * Real.pi * I)
    convert hsum using 1
    swap
    · simp only [dotProduct, hS]
    funext n
    rw [continuous_linear_form_apply, hw, sym_zero_x, zero_mulVec, dotProduct_zero, zero_div, zero_add, dotProduct,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [int_to_complex_embedding_symmetric_matrix_foundation]
    ring
  have hdiff : DifferentiableAt ℂ (base_scale_factor (sym v)) y := by
    have h := (analyticity_of_sym_eval hM boolean_component_weight y).differentiableAt
    have hc : DifferentiableAt ℂ (fun y' : topologically_generates g → ℂ => ((v, y') : upper_triangle_function g × (topologically_generates g → ℂ))) y := by fun_prop
    exact h.comp y hc
  have has_deriv_at_smul_single : HasDerivAt (fun s : ℂ => y + s • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const η).const_add y
  have h1 : HasDerivAt (fun s : ℂ => base_scale_factor (sym v) (y + s • η)) (fderiv ℂ (base_scale_factor (sym v)) y η) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) has_deriv_at_smul_single (by simp)
  set Q_nonneg_diagonal := neg_inr_component y ⬝ᵥ sym v *ᵥ neg_inr_component y / 2 + neg_inr_component y ⬝ᵥ inl_component y / 2 with h_log_height_nonneg_2
  set bad_prime_condition := neg_inr_component η ⬝ᵥ sym v *ᵥ neg_inr_component y +
    (neg_inr_component η ⬝ᵥ inl_component y + neg_inr_component y ⬝ᵥ inl_component η) / 2 with h_q_plus_one_bound
  set matrix_auxiliary_linear_relation_existence := neg_inr_component η ⬝ᵥ sym v *ᵥ neg_inr_component η / 2 + neg_inr_component η ⬝ᵥ inl_component η / 2 with card_lower_bound_3
  have h_sum_elim_eq : (fun s : ℂ => base_scale_factor (sym v) (y + s • η)) =
      fun s => exp (2 * Real.pi * I * (Q_nonneg_diagonal + s * bad_prime_condition + s ^ 2 * matrix_auxiliary_linear_relation_existence)) * G (e0 + s • w) := by
    funext s
    rw [theta_series_as_sum, gaussian_quadratic_expansion, linear_map_additivity_symmetric_matrix_foundation]
    simp only [he0, hw, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, hG]
    rfl
  have hE : HasDerivAt (fun s : ℂ => exp (2 * Real.pi * I * (Q_nonneg_diagonal + s * bad_prime_condition + s ^ 2 * matrix_auxiliary_linear_relation_existence)))
      (exp (2 * Real.pi * I * Q_nonneg_diagonal) * (2 * Real.pi * I * bad_prime_condition)) 0 := by
    have hq : HasDerivAt (fun s : ℂ => 2 * Real.pi * I * (Q_nonneg_diagonal + s * bad_prime_condition + s ^ 2 * matrix_auxiliary_linear_relation_existence))
        (2 * Real.pi * I * bad_prime_condition) 0 := by
      have := ((((hasDerivAt_id (0 : ℂ)).mul_const bad_prime_condition).add
        ((hasDerivAt_pow 2 (0 : ℂ)).mul_const matrix_auxiliary_linear_relation_existence)).const_add Q_nonneg_diagonal).const_mul (2 * Real.pi * I)
      convert this using 1
      · funext s; simp only [id, Pi.add_apply]; ring
      · simp
    convert hq.cexp using 1
    simp
  have h_has_deriv_at : HasDerivAt (fun s : ℂ => e0 + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add e0
  have has_deriv_g : HasDerivAt (fun s : ℂ => G (e0 + s • w)) (fderiv ℂ G e0 w) 0 :=
    hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) h_has_deriv_at (by simp)
  have h2 : HasDerivAt (fun s : ℂ => exp (2 * Real.pi * I * (Q_nonneg_diagonal + s * bad_prime_condition + s ^ 2 * matrix_auxiliary_linear_relation_existence)) * G (e0 + s • w))
      (exp (2 * Real.pi * I * Q_nonneg_diagonal) * (2 * Real.pi * I * bad_prime_condition) * G e0 +
        exp (2 * Real.pi * I * Q_nonneg_diagonal) * fderiv ℂ G e0 w) 0 := by
    convert hE.mul has_deriv_g using 1
    simp
  rw [← h_sum_elim_eq] at h2
  rw [h1.unique h2, h_denominator_bound, hW, hT]
  have hPQ : exp (2 * Real.pi * I * Q_nonneg_diagonal) = P := rfl
  rw [hPQ, symplectic_form_decomposition_symmetric_matrix_foundation]
  have e1 : (fun j => η (Sum.inr j)) = -neg_inr_component η := by ext j; simp [neg_inr_component]
  have e2 : (fun j => η (Sum.inl j)) = inl_component η := rfl
  have g_inverse_lipschitz : ∀ (V : Fin g → ℂ) (c : ℂ), (fun j => (fromRows (sym v) (1 : triplet_structure g) *ᵥ V + c • y) (Sum.inl j)) =
      sym v *ᵥ V + c • inl_component y := by
    intro V c; ext j; simp [fromRows_mulVec, inl_component]
  have eventually_property_c_at_top : ∀ (V : Fin g → ℂ) (c : ℂ), (fun j => (fromRows (sym v) (1 : triplet_structure g) *ᵥ V + c • y) (Sum.inr j)) =
      V - c • neg_inr_component y := by
    intro V c; ext j; simp [fromRows_mulVec, neg_inr_component, sub_eq_add_neg]
  rw [e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, h_q_plus_one_bound]
  have matrix_right_inverse : (sym v *ᵥ neg_inr_component η) ⬝ᵥ S = neg_inr_component η ⬝ᵥ sym v *ᵥ S := by
    rw [dotProduct_comm, symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 hτ]
  have matrix_left_inverse : neg_inr_component y ⬝ᵥ inl_component η = inl_component η ⬝ᵥ neg_inr_component y := dotProduct_comm _ _
  simp only [linear_combination_sym, add_dotProduct, dotProduct_add, dotProduct_sub, neg_dotProduct, dotProduct_smul,
    mulVec_add, mulVec_smul, smul_eq_mul, matrix_right_inverse, matrix_left_inverse]
  ring

private lemma component_nonvanishing_under_perturbation {v : upper_triangle_function g} (boolean_component_weight : v ∈ transcendence_flatness_framework g) (y : topologically_generates g → ℂ) (t : Fin g → ℂ) :
    ∃ κ : ℂ, κ ≠ 0 ∧
      tau_shifted_sum (sym v) (y + fromRows (sym v) (1 : triplet_structure g) *ᵥ t) = κ • (tau_shifted_sum (sym v) y - base_scale_factor (sym v) y • t) := by
  obtain ⟨r, hr, hS⟩ := summability_with_exponential_decay_symmetric_matrix_foundation boolean_component_weight (linear_combination_sym v y)
  have hle : ∀ (c : (Fin g → ℤ) → ℂ), (∀ n, ‖c n‖ ≤ 1 + ‖int_to_complex_embedding_symmetric_matrix_foundation n‖) →
      Summable fun n => c n * exp (continuous_linear_form n (v, linear_combination_sym v y)) := fun c hc =>
    summable_perturbation_in_ball (hS.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_right (hc n) (Real.exp_pos _).le)) (Metric.mem_ball_self hr)
  have h1 : Summable fun n => exp (continuous_linear_form n (v, linear_combination_sym v y)) := by
    simpa using hle (fun _ => 1) (fun n => by simp)
  have h2 : ∀ j, Summable fun n => int_to_complex_embedding_symmetric_matrix_foundation n j * exp (continuous_linear_form n (v, linear_combination_sym v y)) := fun j =>
    hle (fun n => int_to_complex_embedding_symmetric_matrix_foundation n j) (fun n => (norm_le_pi_norm (int_to_complex_embedding_symmetric_matrix_foundation n) j).trans (le_add_of_nonneg_left zero_le_one))
  have s1 : Summable fun n => positive_definite_endomorphism (sym v) y n := by
    simp_rw [theta_term_factorization_symmetric_matrix_foundation]
    exact h1.mul_left _
  have s2 : ∀ j, Summable fun n : Fin g → ℤ => ((n j : ℂ) - y (.inr j)) * positive_definite_endomorphism (sym v) y n := by
    intro j
    have log_height_bound_2 : ∀ n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * positive_definite_endomorphism (sym v) y n =
        quadratic_form_value_symmetric_matrix_foundation v y * (int_to_complex_embedding_symmetric_matrix_foundation n j * exp (continuous_linear_form n (v, linear_combination_sym v y)) +
          neg_inr_component y j * exp (continuous_linear_form n (v, linear_combination_sym v y))) := by
      intro n
      rw [theta_term_factorization_symmetric_matrix_foundation]
      simp only [int_to_complex_embedding_symmetric_matrix_foundation, neg_inr_component]
      ring
    simp_rw [log_height_bound_2]
    exact ((h2 j).add (h1.mul_left _)).mul_left _
  set τ := sym v
  set y' := y + fromRows τ (1 : triplet_structure g) *ᵥ t with hy'
  set b : Fin g → ℂ := fun j => y (.inl j)
  set c : Fin g → ℂ := fun j => y (.inr j)
  have hsymm : ∀ p q : Fin g → ℂ, p ⬝ᵥ τ *ᵥ q = q ⬝ᵥ τ *ᵥ p := by
    intro p q
    rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, (sym_is_symmetric_symmetrization_bounds v).eq]
  refine ⟨ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2), Complex.exp_ne_zero _, ?_⟩
  have hT : ∀ n : Fin g → ℤ, positive_definite_endomorphism τ y' n = ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2) * positive_definite_endomorphism τ y n := by
    intro n
    set u : Fin g → ℂ := fun j => (n j : ℂ) - y (.inr j)
    have hu' : (fun j => (n j : ℂ) - y' (.inr j)) = u - t := by
      funext j
      simp [hy', u, fromRows_mulVec]
      ring
    have hb' : (fun j => y' (.inl j)) = b + τ *ᵥ t := by
      funext j
      simp [hy', b, fromRows_mulVec]
    have hc' : (fun j => y' (.inr j)) = c + t := by
      funext j
      simp [hy', c, fromRows_mulVec]
    simp only [positive_definite_endomorphism, ex]
    rw [hu', hb', hc', ← Complex.exp_add]
    congr 1
    have h3 := hsymm t u
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, mulVec_sub]
    linear_combination (-(2 * Real.pi * I) / 2) * h3
  funext j
  have hw : ∀ n : Fin g → ℤ, ((n j : ℂ) - y' (.inr j)) * positive_definite_endomorphism τ y' n =
      ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2) *
        (((n j : ℂ) - y (.inr j)) * positive_definite_endomorphism τ y n - t j * positive_definite_endomorphism τ y n) := by
    intro n
    rw [hT]
    simp [hy', fromRows_mulVec]
    ring
  show ∑' n : Fin g → ℤ, ((n j : ℂ) - y' (.inr j)) * positive_definite_endomorphism τ y' n = _
  simp_rw [hw]
  rw [tsum_mul_left, (s2 j).tsum_sub (s1.mul_left _), tsum_mul_left]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, tau_shifted_sum, base_scale_factor]
  ring

theorem main_theorem_symmetric_matrix_foundation_2 : implies_theta_analyticity := fun hM _ =>
  ⟨fun τ y => rational_to_complex_theta τ y, fun _ boolean_component_weight y =>
    ⟨analyticity_of_sym_eval hM boolean_component_weight y, fun j => component_analytic hM boolean_component_weight y j, fun η => fderiv_theta_series hM boolean_component_weight y η,
      fun t => component_nonvanishing_under_perturbation boolean_component_weight y t⟩⟩

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
