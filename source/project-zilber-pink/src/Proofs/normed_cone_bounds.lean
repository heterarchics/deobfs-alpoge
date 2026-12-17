module
public import Proofs.diagram_norm_radius_bounds
public import Proofs.rank_one_height_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

variable {𝔽 : Type} [Field 𝔽] [Infinite 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}

theorem scaled_element_close (hM : M.lift_sum_formula = 1) {h : M.F} {is_real_vector R₀ k : ℕ} (hk : 1 ≤ k) (hh : is_step_function_matrix_step_filtration_foundations h is_real_vector)
    (h_matrix_eq : is_real_vector ≤ k * R₀) : dist (trunc_id_of_bounded (R₀ + 1) ((k : ℝ≥0)⁻¹ • h)) ((k : ℝ≥0)⁻¹ • h) ≤ 1 := by
  have hm : lift_sum_formula (M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact hM
  have transition_matrix_existence : ((k : ℝ≥0)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (show k ≠ 0 by omega))
  have h_k_le_d : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_rank_sum_2 : (is_real_vector : ℝ) ≤ k * R₀ := by exact_mod_cast h_matrix_eq
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have equivariant_data : ((k : ℝ≥0)⁻¹ • h).is_rat_trunc ((R₀ + 1 : ℕ) : ℝ≥0) = (k : ℝ≥0)⁻¹ • h := by
    apply step_function_structure_entropy_decomposition_determinant.ext
    funext a
    rw [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
    have hs : ((k : ℝ≥0)⁻¹ • h).step a = h.step (a * k) := by
      rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply transition_matrix_existence]
      congr 1
      simp [div_eq_mul_inv]
    split_ifs with h1 h2
    · rw [hs]
      refine (top_le_iff.1 ?_).symm
      rw [← hh.2.1]
      apply h.anti
      have : a ≤ -((R₀ : ℝ) + 1) := by have h_coeff_eq_15 := h1; push_cast at h_coeff_eq_15; linarith
      nlinarith
    · rfl
    · rw [hs]
      refine (le_bot_iff.1 ?_).symm
      rw [← hh.2.2]
      apply h.anti
      have : ((R₀ : ℝ) + 1) < a := by have h2' := h2; push Not at h2'; push_cast at h2'; linarith
      nlinarith
  unfold trunc_id_of_bounded
  rw [equivariant_data, dist_comm]
  refine (step_function_structure_entropy_decomposition_determinant.approx_point_within_delta one_pos _).trans ?_
  rw [hm]
  simp

theorem constant_on_nonzero (hM : M.lift_sum_formula = 1) {k : ℕ} (D : matrix_step_function_data_structure M k) {p p' : 𝔽 × 𝔽} (hp : p ≠ 0) (hp' : p' ≠ 0) :
    p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set p).is_rat_of = p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set p').is_rat_of := by
  have hm : lift_sum_formula (M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact hM
  have h1 := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm (D.prime_power_vanishing.box_sum_over_finite_set p)
  have h2 := step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hm (D.prime_power_vanishing.box_sum_over_finite_set p')
  rw [D.prime_power_vanishing.norm_of_nonzero_pair_eq_sqrt hp, D.equals_sum hp] at h1
  rw [D.prime_power_vanishing.norm_of_nonzero_pair_eq_sqrt hp', D.equals_sum hp'] at h2
  exact (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 (h1.trans h2.symm)

theorem norm_bounded_by_radius (hM : M.lift_sum_formula = 1) {k : ℕ} (D : matrix_step_function_data_structure M k) {p : 𝔽 × 𝔽} (hp : p ≠ 0) :
    p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set p).is_rat_of ≤ D.is_real_vector :=
  height_bound_from_rank_dual hM (D.bound_at_infinity hp)

theorem D_bounded_by_kR0 {k : ℕ} (D : matrix_step_function_data_structure M k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) : D.is_real_vector ≤ k * R₀ := by
  unfold matrix_step_function_data_structure.is_real_vector
  calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
    _ = k * R₀ := by simp

end additive_combinatorics_sieve.Field
