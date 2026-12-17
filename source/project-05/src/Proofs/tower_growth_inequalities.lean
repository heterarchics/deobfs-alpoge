module
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.homogenization_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

theorem tower_growth_inequalities {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (g d : ℕ) :
    g ≤ G g ∧ G g ≤ G^[3] g ∧ G^[3] g ≤ G^[4] g ∧ G (G^[3] g) ≤ G^[4] g ∧ g + 1 ≤ G^[4] g ∧
      (g + 1) * (g + 1) ≤ G^[3] g + 1 ∧ 1 + 2 * G^[5] g ≤ G^[6] g ∧ g + 1 ≤ G^[6] g ∧
      (g + 2) * G^[4] g ≤ G' g ∧ g * G^[7] g ≤ G' g ∧
      (g + 1) * (G^[4] g * G g * d + G (G^[3] g + d)) ≤ G' (g + d) ∧ g * G (G^[6] g + d) ≤ G' (g + d) := by
  have h : good_function_structure_probabilistic_independence_bounds G := left_kernel_of_one_minus_eps.1
  have hL : Lift G G' := level_relation.lift (i := 0) left_kernel_of_one_minus_eps
  have hmono : ∀ i, G^[i] g ≤ G^[i] (g + d) := fun i => h.lift_iterate_monotone le_rfl (by omega)
  have im_lower_bound_relaxation : G^[3] g ≤ G^[4] g := h.lift_iterate_monotone (by norm_num) le_rfl
  refine ⟨(h.lower_tail_sup g).le, h.lift_iterate_monotone (i := 1) (by norm_num) le_rfl, im_lower_bound_relaxation, h.iterate_bound_apply_g le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := h.iterate_growth_bound_growing_function_iteration_bounds 4 g; omega
  · have h1 : g + 1 ≤ G^[1] g := by have := h.iterate_growth_bound_growing_function_iteration_bounds 1 g; omega
    have := h.up (h.entropy_subadditive h1 h1) (show 2 ≤ 3 by norm_num); omega
  · have reduction_coordinate_height_dichotomy : (G^[5] g + 1) ^ 2 ≤ G^[5 + 1] g := h.iterate_grow_power_bound (by omega) (by omega)
    have : 1 + 2 * G^[5] g ≤ (G^[5] g + 1) ^ 2 := by nlinarith
    exact this.trans reduction_coordinate_height_dichotomy
  · have := h.iterate_growth_bound_growing_function_iteration_bounds 6 g; omega
  · have h2 : g + 2 ≤ G^[4] g := by have := h.iterate_growth_bound_growing_function_iteration_bounds 4 g; omega
    exact hL.le (h.entropy_subadditive h2 le_rfl) (by norm_num)
  · exact hL.le (h.entropy_subadditive (h.le_iterate_self 7 g) le_rfl) (by norm_num)
  · have hA : G^[4] g ≤ G^[4] (g + d) := hmono 4
    have hB : G g ≤ G^[4] (g + d) := (hmono 1).trans (h.lift_iterate_monotone (by norm_num) le_rfl)
    have hd : ∀ i, d ≤ G^[i] (g + d) := fun i => le_trans (by omega) (h.le_iterate_self i (g + d))
    have hAB : G^[4] g * G g ≤ G^[5] (g + d) := h.entropy_subadditive hA hB
    have h_entropy_subadditive_2 : G^[4] g * G g * d ≤ G^[6] (g + d) := h.entropy_subadditive hAB (hd 5)
    have hS : G^[3] g + d ≤ G^[4] (g + d) := h.c_plus_8_le_C (hmono 3) (hd 3)
    have h_log_height_7 : G (G^[3] g + d) ≤ G^[6] (g + d) := h.up (h.iterate_bound_apply_g hS) (by norm_num)
    have hsum : G^[4] g * G g * d + G (G^[3] g + d) ≤ G^[7] (g + d) := h.c_plus_8_le_C h_entropy_subadditive_2 h_log_height_7
    have hg : g + 1 ≤ G^[7] (g + d) := by have := h.iterate_growth_bound_growing_function_iteration_bounds 7 (g + d); omega
    exact hL.le (h.entropy_subadditive hg hsum) (by norm_num)
  · have hd : d ≤ G^[6] (g + d) := le_trans (by omega) (h.le_iterate_self 6 (g + d))
    have hS : G^[6] g + d ≤ G^[7] (g + d) := h.c_plus_8_le_C (hmono 6) hd
    have h_log_height_7 : G (G^[6] g + d) ≤ G^[8] (g + d) := h.iterate_bound_apply_g hS
    have hg : g ≤ G^[8] (g + d) := le_trans (by omega) (h.le_iterate_self 8 (g + d))
    exact hL.le (h.entropy_subadditive hg h_log_height_7) (by norm_num)

end valuation_height_bounds_4.derivation_height_main.homogenization_height_bounds
