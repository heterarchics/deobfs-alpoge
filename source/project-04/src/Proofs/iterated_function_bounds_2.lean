module
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

namespace bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
open bounded_height_framework.V.algebraic_independence_bounding

variable {G G' : ℕ → ℕ}

theorem iterated_function_lower_bound (hG : good_function_structure_probabilistic_independence_bounds G) {g n M t : ℕ} (hn : n ≤ g) (hM : M ≤ g) (ht : t ≤ g) :
    n + M + 2 * t + t ^ n + 2 ≤ G^[8] g := by
  have h0 : ∀ {x : ℕ}, x ≤ g → x ≤ G^[0] g := fun hx => hx
  have house_pow_le_pow_house : t ^ n ≤ G^[1] g := hG.two_pow_q_le_C (h0 ht) (h0 hn)
  have htwo : 2 ≤ G^[1] g := by
    have := hG.grows_at_least_b_plus_two g
    rw [Function.iterate_one]
    omega
  have hm_root : n + M ≤ G^[2] g :=
    hG.c_plus_8_le_C (hG.up (h0 hn) (by norm_num)) (hG.up (h0 hM) (by norm_num))
  have h2t : 2 * t ≤ G^[2] g := hG.entropy_subadditive htwo (hG.up (h0 ht) (by norm_num))
  have hs₁ : n + M + 2 * t ≤ G^[3] g := hG.c_plus_8_le_C hm_root h2t
  have hs₂ : t ^ n + 2 ≤ G^[3] g := hG.c_plus_8_le_C (hG.up house_pow_le_pow_house (by norm_num)) (hG.up htwo (by norm_num))
  have hs : n + M + 2 * t + (t ^ n + 2) ≤ G^[4] g := hG.c_plus_8_le_C hs₁ hs₂
  have := hG.up hs (j := 8) (by norm_num)
  omega

theorem lift_iterate_chain_of_inequalities (hL : Lift G G') {g n t c : ℕ} (hn : n ≤ g) (ht : t ≤ g)
    (hc : c ≤ t ^ n) :
    c + (G (G^[8] g)).factorial ≤ G' g ∧ G (G (G^[8] g)) ≤ G' g ∧ G (G^[8] g) ≤ G' g ∧
      G^[8] g ≤ G (G^[8] g) ∧ 0 < G (G^[8] g) := by
  have hG := hL.1
  have hA : G (G^[8] g) ≤ G^[9] g := (Function.iterate_succ_apply' G 8 g).ge
  have h_iso : G (G (G^[8] g)) ≤ G^[10] g := hG.iterate_bound_apply_g hA
  have house_pow_le_pow_house : t ^ n ≤ G^[1] g := hG.two_pow_q_le_C (i := 0) ht hn
  have hc' : c ≤ G^[10] g := hG.up (hc.trans house_pow_le_pow_house) (by norm_num)
  have hfac : (G (G^[8] g)).factorial ≤ G^[10] g := hG.factorial_le_iterate_succ_iterate_growth_coefficient hA
  refine ⟨hL.le (hG.c_plus_8_le_C hc' hfac) (by norm_num), hL.le h_iso (by norm_num), hL.le hA (by norm_num),
    (hG.lower_tail_sup _).le, lt_of_le_of_lt (Nat.zero_le _) (hG.lower_tail_sup _)⟩

end bounded_height_framework.height_bound_counting_lift.lift_preserves_main_bound
