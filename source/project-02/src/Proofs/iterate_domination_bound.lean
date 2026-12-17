module
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.valuation_height_and_degree_bounds
open bounded_height_framework.V.algebraic_independence_bounding

private theorem iterate_bound_under_domination {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {c b b' : ℕ} (hc : c ≤ 99) (hb : b ≤ b') :
    G^[c] b ≤ G' b' := by
  obtain ⟨h_bounded_4, hj⟩ := left_kernel_of_one_minus_eps
  obtain ⟨-, -, -, hmono, -, -, -, -, growth_hierarchy_witness, -⟩ := bounded_height_framework.V.algebraic_independence_bounding.growth_hierarchy_axioms_holds G h_bounded_4
  calc G^[c] b ≤ G^[99 ^ 1] b' := hmono _ _ _ _ (by simpa using hc) hb
    _ ≤ iterated_99_composition G b' := growth_hierarchy_witness 1 (by norm_num) b'
    _ ≤ G' b' := by simpa using hj b'

theorem transitive_iterate_bound {G G' G'' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (hJ' : level_relation 1 G' G'') {g m g₁ d : ℕ}
    (hg₁ : g₁ ≤ (g + 2) ^ (g + 6)) (hm : G^[30] m ≤ G' g₁) : G m ≤ G'' g ∧ G (m + d) ≤ G'' (g + d) := by
  have hG := left_kernel_of_one_minus_eps.1
  have hG' := hJ'.1
  have house_pow_le_pow_house : (g + 2) ^ (g + 6) ≤ G^[4] g := by
    have a3 : g + 6 ≤ G^[3] g := hG.c_plus_8_le_C (hG.le_iterate_self 2 g) (le_trans (by norm_num) (hG.thousand_le_double_iterate g))
    exact hG.two_pow_q_le_C (le_trans (by omega) a3) a3
  have fderiv_eq_second : G' g₁ ≤ G'^[2] g :=
    hG'.1 (hg₁.trans (house_pow_le_pow_house.trans (iterate_bound_under_domination left_kernel_of_one_minus_eps (by norm_num) le_rfl)))
  have measurable_g : G m ≤ G^[30] m := hG.lift_iterate_monotone (i := 1) (by norm_num) le_rfl
  constructor
  · calc G m ≤ G^[30] m := measurable_g
      _ ≤ G' g₁ := hm
      _ ≤ G'^[2] g := fderiv_eq_second
      _ ≤ G'' g := iterate_bound_under_domination hJ' (by norm_num) le_rfl
  · have hm' : m ≤ G'^[2] (g + d) :=
      ((hG.le_iterate_self 30 m).trans (hm.trans fderiv_eq_second)).trans (hG'.lift_iterate_monotone le_rfl (by omega))
    have hd : d ≤ G'^[2] (g + d) := le_trans (by omega) (hG'.le_iterate_self 2 (g + d))
    have hs : m + d ≤ G'^[3] (g + d) := hG'.c_plus_8_le_C hm' hd
    calc G (m + d) ≤ G' (m + d) := iterate_bound_under_domination (c := 1) left_kernel_of_one_minus_eps (by norm_num) le_rfl
      _ ≤ G' (G'^[3] (g + d)) := hG'.1 hs
      _ = G'^[4] (g + d) := (Function.iterate_succ_apply' G' 3 _).symm
      _ ≤ G'' (g + d) := iterate_bound_under_domination hJ' (by norm_num) le_rfl

theorem tower_bound_arithmetic {a p r g n : ℕ} (h : a + r + p ≤ g) (hn : n ≤ (a + p * ((r + 1) * (r + 1))) * (g + 1) ^ (r + 1)) :
    n + g + (g + 2) ^ (g + 2) ≤ (g + 2) ^ (g + 6) := by
  have hr : r + 1 ≤ g + 1 := by omega
  have h₁ : a + p * ((r + 1) * (r + 1)) ≤ (g + 2) ^ 3 := by
    have : p * ((r + 1) * (r + 1)) ≤ g * ((g + 1) * (g + 1)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hr hr)
    nlinarith
  have h₂ : (g + 1) ^ (r + 1) ≤ (g + 2) ^ (g + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hr)
  have hX : n ≤ (g + 2) ^ (g + 4) :=
    hn.trans ((Nat.mul_le_mul h₁ h₂).trans (le_of_eq (by rw [← pow_add]; ring_nf)))
  have hg : g ≤ (g + 2) ^ (g + 4) := le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2))
  have hY : (g + 2) ^ (g + 2) ≤ (g + 2) ^ (g + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have morphism_evaluation_at_points : (g + 2) ^ (g + 6) = (g + 2) ^ 2 * (g + 2) ^ (g + 4) := by rw [← pow_add]; ring_nf
  have h₄ : 4 ≤ (g + 2) ^ 2 := by nlinarith
  rw [morphism_evaluation_at_points]
  nlinarith

end valuation_height_bounds_3.derivation_height_main.valuation_height_and_degree_bounds
