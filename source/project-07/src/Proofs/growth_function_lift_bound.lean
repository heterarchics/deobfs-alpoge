module
public import Proofs.integral_lift_descent_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial bounded_height_framework.V.algebraic_independence_bounding

private lemma g_lower_bound_double {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (x : ℕ) : 2 * x ≤ G x :=
  calc 2 * x ≤ (x + 2) ^ 2 := by nlinarith
    _ ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G x := hG.2 x

private lemma growing_func_dominates_id {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) : id ≤ G := fun x =>
  (Nat.le_mul_of_pos_left x two_pos).trans (g_lower_bound_double hG x)

private lemma lift_subadditivity_inequality {G G' : ℕ → ℕ} (hL : Lift G G') {n d g : ℕ} (hg : g ≤ G n) :
    G (g + d) + G n ≤ G' (n + d) := by
  obtain ⟨hG, hG'⟩ := hL
  have fiber_product_construction := growing_func_dominates_id hG
  set b := n + d
  have hn : G n ≤ G b := hG.1 (by omega)
  have hb : b ≤ G b := fiber_product_construction b
  have h1 : g + d ≤ G (G b) :=
    calc g + d ≤ 2 * G b := by omega
      _ ≤ G (G b) := g_lower_bound_double    hG _
  have h2 : G (g + d) ≤ G^[3] b := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 h1
  have h3 : G n ≤ G^[3] b := hn.trans (by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 (hb.trans (fiber_product_construction _)))
  calc G (g + d) + G n ≤ 2 * G^[3] b := by omega
    _ ≤ G^[4] b := by rw [Function.iterate_succ_apply']; exact g_lower_bound_double hG _
    _ ≤ G^[99] b := Function.monotone_iterate_of_id_le fiber_product_construction (by norm_num) b
    _ ≤ G' b := hG' b

theorem lift_preserves_zero_set_cardinality_bound_heights_valuations_kahler : lift_preserves_prop_h_heights_valuations_kahler := by
  intro G G' hL hP hU n F _ _ K _ _ P t y hC hg hM hD h_t_2
  obtain ⟨h_solution_exists, hgen⟩ := hP F K P t y n hC hM hD
  calc {p : F × F | P.evalEval p.1 p.2 = 0}.encard
      ≤ (upper_range_set F K).encard + G n := h_solution_exists h_t_2
    _ ≤ (G (kaehler_differential_rank F K + finrank ℚ F) : ℕ∞) + G n := add_le_add (hU F K hC hg) le_rfl
    _ = ((G (kaehler_differential_rank F K + finrank ℚ F) + G n : ℕ) : ℕ∞) := by push_cast; rfl
    _ ≤ (G' (n + finrank ℚ F) : ℕ∞) := by exact_mod_cast lift_subadditivity_inequality hL hgen

end valuation_height_bounds_4.heights_valuations_kahler
