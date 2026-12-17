module
public import Proofs.valuation_height_framework_2
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

namespace bounded_height_framework.V.height_bound_framework_2
open bounded_height_framework.V.algebraic_independence_bounding

namespace auxiliary_homotopy_bounds

private theorem g_bounded_by_auxiliary {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : G b ≤ iterate_lift_bounded G b := by
  simpa [iterate_lift_bounded] using hG.iterate_f_omega_monotone 0 (4 * b + 8) b

private theorem auxiliary_is_monotone {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) : Monotone (iterate_lift_bounded G) := by
  intro b b' hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  calc iterated_99_composition^[4 * b + 8] G b ≤ iterated_99_composition^[4 * b + 8] G (b + k) := (hG.iterate_pair_distinct _).1 hb
    _ ≤ iterated_99_composition^[4 * b + 8 + 4 * k] G (b + k) := hG.iterate_f_omega_monotone _ _ _
    _ = iterate_lift_bounded G (b + k) := by rw [iterate_lift_bounded, show 4 * b + 8 + 4 * k = 4 * (b + k) + 8 by ring]

private theorem auxiliary_satisfies_property {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) : good_function_structure_probabilistic_independence_bounds (iterate_lift_bounded G) :=
  ⟨auxiliary_is_monotone hG, fun b => (hG.2 b).trans (g_bounded_by_auxiliary hG b)⟩

private theorem iterated_composition_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {s b : ℕ} (quadratic_form_bound_by_rank : s ≤ b) :
    (iterated_99_composition^[4 * s + 4] G)^[3] b ≤ iterate_lift_bounded G b := by
  have hH := hG.iterate_pair_distinct (4 * s + 4)
  calc (iterated_99_composition^[4 * s + 4] G)^[3] b ≤ iterated_99_composition (iterated_99_composition^[4 * s + 4] G) b :=
        hH.iterate_le_bounded_iterate (le_trans (by omega) (hH.iterate_growth_bound_growing_function_iteration_bounds 99 b))
    _ = iterated_99_composition^[4 * s + 5] G b := by rw [← Function.iterate_succ_apply' iterated_99_composition]
    _ ≤ iterated_99_composition^[4 * s + 5 + (4 * (b - s) + 3)] G b := hG.iterate_f_omega_monotone _ _ _
    _ = iterate_lift_bounded G b := by rw [iterate_lift_bounded, show 4 * s + 5 + (4 * (b - s) + 3) = 4 * b + 8 by omega]

end auxiliary_homotopy_bounds

open auxiliary_homotopy_bounds in
theorem main_theorem_32 : auxiliary_homotopy_bounds := by
  intro h_approx_monotone G hG
  refine ⟨auxiliary_satisfies_property hG, g_bounded_by_auxiliary hG, fun h_indep_pair_6 G' hG' => ?_⟩
  intro X E Φ g J _ h_bound_mono_exp h_transfer_9
  have hs : X.s ≤ g := by have := h_bound_mono_exp.1.card_le; omega
  refine h_indep_pair_6 X.s X E Φ g J le_rfl ?_ h_transfer_9
  refine h_approx_monotone (iterated_99_composition^[4 * X.s + 4] G) G' X g g 0 J (hG.iterate_pair_distinct _) le_rfl (by simp) (fun b hb => ?_) h_bound_mono_exp
  exact (iterated_composition_bound hG (hs.trans hb)).trans (hG' b)

end bounded_height_framework.V.height_bound_framework_2
