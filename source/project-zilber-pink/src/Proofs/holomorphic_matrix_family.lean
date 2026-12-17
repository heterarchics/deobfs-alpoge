import Proofs.almost_complex_lattice_data
import Proofs.affine_substitution_degree
import Proofs.matrix_norm_bounds_3

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
open Matrix Metric Polynomial
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} {δ K K' : ℝ} {H H' A A' : E → sq_matrix n ℂ} {H₀ negy_not_equal : sq_matrix n ℂ}
structure compatible_family_truncated_gauge_approximation (δ K : ℝ) (H : E → sq_matrix n ℂ) (H₀ : sq_matrix n ℂ) (A : E → sq_matrix n ℂ) : Prop where
  tau_difference_formula : ∀ i j, DifferentiableOn ℂ (fun z => H z i j) (ball 0 δ)
  extract_witness_from_existential_bounded_field_degree_framework : 0 ≤ K ∧ ∀ z ∈ ball (0 : E) δ, ∀ i j, ‖H z i j‖ ≤ K
  zero : H 0 = H₀
  shift_deriv : ∀ w i j, HasDerivAt (fun s : ℂ => H (s • w) i j) (A w i j) 0
theorem compatible_family_truncated_gauge_approximation.const (K0 : 0 ≤ K) (h : ∀ i j, ‖H₀ i j‖ ≤ K) : compatible_family_truncated_gauge_approximation δ K (fun _ : E => H₀) H₀ fun _ => 0 :=
  ⟨fun _ _ => differentiableOn_const _, ⟨K0, fun _ _ => h⟩, rfl, fun _ _ _ => hasDerivAt_const _ _⟩
theorem compatible_family_truncated_gauge_approximation.mul (h : compatible_family_truncated_gauge_approximation δ K H H₀ A) (h' : compatible_family_truncated_gauge_approximation δ K' H' negy_not_equal A') :
    compatible_family_truncated_gauge_approximation δ (n * K * K') (fun z => H z * H' z) (H₀ * negy_not_equal) fun w => A w * negy_not_equal + H₀ * A' w := by
  have K0 := h.extract_witness_from_existential_bounded_field_degree_framework.1
  have K1 := h'.extract_witness_from_existential_bounded_field_degree_framework.1
  refine ⟨fun i j => ?_, ⟨by positivity, fun z hz i j => ?_⟩, by rw [h.zero, h'.zero], fun w i j => ?_⟩
  · simp only [mul_apply]
    exact DifferentiableOn.fun_sum fun k _ => (h.tau_difference_formula i k).mul (h'.tau_difference_formula k j)
  · have := (norm_le_pi_norm _ i).trans (matrix_vec_mul_norm_bound K0 (h.extract_witness_from_existential_bounded_field_degree_framework.2 z hz) fun k => H' z k j)
    rw [Fintype.card_fin] at this
    exact this.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg K1).2 fun k => h'.extract_witness_from_existential_bounded_field_degree_framework.2 z hz k j) (by positivity))
  · simp only [mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun k _ => ((h.shift_deriv w i k).mul (h'.shift_deriv w k j)).congr_deriv ?_
    simp only [zero_smul, h.zero, h'.zero]
theorem compatible_family_truncated_gauge_approximation.mono (h : compatible_family_truncated_gauge_approximation δ K H H₀ A) (l : K ≤ K') : compatible_family_truncated_gauge_approximation δ K' H H₀ A :=
  ⟨h.tau_difference_formula, ⟨h.extract_witness_from_existential_bounded_field_degree_framework.1.trans l, fun z hz i j => (h.extract_witness_from_existential_bounded_field_degree_framework.2 z hz i j).trans l⟩, h.zero, h.shift_deriv⟩
def of_Over_pair (M : sq_matrix n ℂ) : Fin n → Fin n → ℂ := fun i j => M i j
theorem compatible_family_truncated_gauge_approximation.finite_dimensional_join (h : compatible_family_truncated_gauge_approximation δ K H H₀ A) (δ0 : 0 < δ) : DifferentiableOn ℂ (fun z => of_Over_pair (H z)) (ball 0 δ) ∧
    (∀ z ∈ ball (0 : E) δ, ‖of_Over_pair (H z) - of_Over_pair H₀‖ ≤ 2 * K / δ * ‖z‖) ∧ ∀ w, fderiv ℂ (fun z => of_Over_pair (H z)) 0 w = of_Over_pair (A w) := by
  have d : DifferentiableOn ℂ (fun z => of_Over_pair (H z)) (ball 0 δ) := differentiableOn_pi.2 fun i => differentiableOn_pi.2 (h.tau_difference_formula i)
  refine ⟨d, fun z hz => ?_, fun w => ?_⟩
  · have := automorphic_form_bound δ0 d (fun z hz => (pi_norm_le_iff_of_nonneg h.extract_witness_from_existential_bounded_field_degree_framework.1).2 fun i => (pi_norm_le_iff_of_nonneg h.extract_witness_from_existential_bounded_field_degree_framework.1).2 (h.extract_witness_from_existential_bounded_field_degree_framework.2 z hz i)) hz
    rwa [h.zero, sub_zero] at this
  have d1 : HasDerivAt (fun s : ℂ => s • w) w 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const w
  exact ((d.differentiableAt (ball_mem_nhds _ δ0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (zero_smul ℂ w).symm).unique
    (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 (h.shift_deriv w i))
end

variable {p : ℤ[X]} {Y : ℕ} {T : ℝ}
theorem coefficient_zero_on_inr (p : ℤ[X]) : aeval (0 : ℂ) p = (p.coeff 0 : ℂ) := (coeff_zero_eq_aeval_zero' p).symm
theorem a_le_t_minus_invR_times_J (p : ℤ[X]) : HasDerivAt (fun s : ℂ => aeval s p) (p.coeff 1 : ℂ) 0 :=
  (p.hasDerivAt_aeval 0).congr_deriv (by rw [coefficient_zero_on_inr, coeff_derivative]; simp)
theorem aeval_rat_cast_commute (p : ℤ[X]) (z : ℚ) : ((aeval z p : ℚ) : ℂ) = aeval (z : ℂ) p := (aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom z p).symm
theorem exists_integer_multiple_of_aeval (d : p.natDegree ≤ Y) (ν : ℕ) {Q : ℕ} (Q_nonneg_diagonal : 0 < Q) : ∃ k : ℤ, (k : ℚ) = Q ^ Y * aeval ((ν : ℚ) / Q) p := by
  refine ⟨∑ i ∈ Finset.range (Y + 1), p.coeff i * (ν ^ i * Q ^ (Y - i)), ?_⟩
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le d), Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Q_nonneg_diagonal.ne'
  rw [Nat.add_sub_cancel_left, zsmul_eq_mul, pow_add, div_pow]
  push_cast
  field_simp
variable (h : p.natDegree ≤ Y ∧ ∀ i, |p.coeff i| ≤ Y) (hT : ((Y : ℝ) + 1) ^ 2 ≤ T)
include h hT
theorem A_monotone_in_degree {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖aeval z p‖ ≤ T := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le h.1)]
  have := Finset.sum_le_card_nsmul (Finset.range (Y + 1)) (fun i => ‖p.coeff i • z ^ i‖) (Y + 1) fun i _ => by
    rw [zsmul_eq_mul, norm_mul, norm_pow, Complex.norm_intCast]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)).trans (by exact_mod_cast (h.2 i).trans (le_add_of_nonneg_right zero_le_one))
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ, ← sq] at this
  exact (norm_sum_le _ _).trans (this.trans hT)
theorem aeval_lower_bound_near_zero (p0 : p.eval 0 ≠ 0) {z : ℂ} (hz : ‖z‖ < (4 * T)⁻¹) : ‖z‖ ≤ 1 ∧ 1 / 2 ≤ ‖aeval z p‖ := by
  have T1 : 1 ≤ T := (one_le_pow₀ (le_add_of_nonneg_left Y.cast_nonneg)).trans hT
  have integer_matrix_one : ‖z‖ < 1 := hz.trans_le (inv_le_one_of_one_le₀ (by linarith))
  have k := automorphic_form_bound (Ψ := fun s : ℂ => aeval s p) one_pos (p.differentiable_aeval).differentiableOn
    (fun z hz => A_monotone_in_degree h hT (mem_ball_zero_iff.1 hz).le) (mem_ball_zero_iff.2 integer_matrix_one)
  have matrix_right_inverse : 1 ≤ ‖aeval (0 : ℂ) p‖ := by
    rw [coefficient_zero_on_inr, Complex.norm_intCast, coeff_zero_eq_eval_zero]; exact_mod_cast Int.one_le_abs p0
  have matrix_left_inverse := norm_sub_norm_le (aeval (0 : ℂ) p) (aeval z p)
  rw [← mul_one (4 * T)⁻¹, lt_inv_mul_iff₀ (by linarith)] at hz
  rw [sub_zero, div_one, norm_sub_rev] at k
  exact ⟨integer_matrix_one.le, by linarith⟩

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.analytic_with_poly_derivatives
