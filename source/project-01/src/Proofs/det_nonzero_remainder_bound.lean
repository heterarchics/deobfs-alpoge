import Proofs.symmetric_matrix_weighted_bounds

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.P
open matrix_quadratic_form_bounds Matrix Complex
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym main_result_3_2 transcendence_flatness_framework)
variable {g M : ℕ} {w w' : upper_triangle_function g → ℝ} {f f' : upper_triangle_function g → ℂ} {n n' a b c : ℤ} {F F' : upper_triangle_function g → valuation_ring_structure g} {v : upper_triangle_function g}

namespace grid_pair

theorem det_nonzero_under_bound (ratio_le_sum_cross : v ∈ reduction_structure_residue_map_module_structure g) (hB : (theta_matrix_first_moment M v).det ≠ 0) (h : ∀ p, bounded_degree_condition_witness_weighted_valuation (fun _ => 1 / (not_of_pred g : ℝ) ^ 4) fun v : upper_triangle_function g => teichmuller_product M v p) :
    (taylor_expand_map M v).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_vecMul_eq_zero_iff.2 z
  obtain ⟨N₁, N₂⟩ := o_real_lower_bounds g
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = ∑ p, x p • shifted_basis_vector M p v := ⟨_, rfl⟩
  have a : ∀ k, ‖Δ k‖ ≤ 1 / (not_of_pred g : ℝ) ^ 4 * (not_of_pred g ^ 2 * ∑ p, ‖Δ p‖) := fun k => by
    have b : Δ k + fderiv ℂ (teichmuller_product M) v Δ k = 0 := by
      simpa [hΔ, vecMul, dotProduct, taylor_expand_map, mul_add, Finset.sum_add_distrib] using congrFun e k
    rw [eq_neg_of_add_eq_zero_left b, norm_neg, fderiv_pi fun p => (h p v ratio_le_sum_cross).1.differentiableAt]
    refine ((h k v ratio_le_sum_cross).2.2 Δ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rcases min_choice (tail_2 v p.1.1 p.1.1) (tail_2 v p.1.2 p.1.2) with m | m <;>
      rw [m, div_le_iff₀ (pow_pos (diagonal_entry_positive_lower_bound ratio_le_sum_cross _).1 2), mul_right_comm] <;>
      exact le_mul_of_one_le_left (norm_nonneg _) (zpow_ofNat (not_of_pred g : ℝ) 2 ▸ (diagonal_entry_positive_lower_bound ratio_le_sum_cross _).2)
  have s := Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => a k
  have s0 : 0 ≤ ∑ p, ‖Δ p‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have cd : ((Finset.univ : Finset (finset_inr_univ g)).card : ℝ) ≤ g * g := by
    exact_mod_cast (Fintype.card_subtype_le _).trans_eq (by simp)
  rw [nsmul_eq_mul, ← mul_assoc (1 / _), show 1 / (not_of_pred g : ℝ) ^ 4 * not_of_pred g ^ 2 = 1 / not_of_pred g ^ 2 by field_simp,
    one_div_mul_eq_div, ← mul_div_assoc, le_div_iff₀' (by positivity)] at s
  have s1 : ∑ p, ‖Δ p‖ = 0 := le_antisymm (not_lt.1 fun l => by
    nlinarith [le_of_mul_le_mul_right s l, g.cast_nonneg (α := ℝ)]) s0
  have t : Δ = main_result_3_2 ((theta_matrix_first_moment M v)⁻¹ * sym x * (theta_matrix_first_moment M v)⁻¹ᵀ) := by
    have : sym x = ∑ p, x p • sym (Pi.single p 1) :=
      (congrArg antisym_to_sym_linear (pi_eq_sum_univ' x)).trans (by simp only [map_sum, _root_.map_smul]; rfl)
    rw [hΔ, this, Matrix.mul_sum, Matrix.sum_mul]
    ext p
    simp [shifted_basis_vector, main_result_3_2, Matrix.sum_apply]
  have u : (theta_matrix_first_moment M v)⁻¹ * sym x * (theta_matrix_first_moment M v)⁻¹ᵀ = 0 := by
    have y : ((theta_matrix_first_moment M v)⁻¹ * sym x * (theta_matrix_first_moment M v)⁻¹ᵀ)ᵀ = (theta_matrix_first_moment M v)⁻¹ * sym x * (theta_matrix_first_moment M v)⁻¹ᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, show (sym x)ᵀ = sym x from Matrix.ext (sym_transpose_eq_self x),
        Matrix.mul_assoc]
    have z := fun p => (congrFun t p).symm.trans (norm_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => norm_nonneg _).1 s1 p (Finset.mem_univ p)))
    ext i j
    exact (le_total i j).elim (fun l => z ⟨(i, j), l⟩) fun l => (congrFun₂ y j i).trans (z ⟨(j, i), l⟩)
  have i := isUnit_nonsing_inv_det _ (Ne.isUnit hB)
  rw [((isUnit_iff_isUnit_det _).2 (isUnit_det_transpose _ i)).mul_left_eq_zero,
    ((isUnit_iff_isUnit_det _).2 i).mul_right_eq_zero] at u
  exact x0 (funext fun p => by simpa [sym, p.2] using congrFun₂ u p.1.1 p.1.2)

end grid_pair
end approximation_growth_bounds.P
