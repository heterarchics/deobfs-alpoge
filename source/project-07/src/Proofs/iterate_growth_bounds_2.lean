module
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

namespace valuation_height_bounds_4.Integral
open bounded_height_framework.V.algebraic_independence_bounding

def integral_bound_function (G : ℕ → ℕ) (d H : ℕ) : ℕ :=
  let g := 10 ^ 4 * (40400 * (G d + 1) + 1)
  let B := 25 + 6 * H + 4 * G g
  let D := G d * (1 + 10100 * (1 + B) + H)
  2 * G g + 20 + G (d + 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * D + 2 * G g + 10))) ^ 2

private lemma iterate_upper_bound_transitivity_teichmuller_lift_construction {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b x i : ℕ} (j : ℕ) (hx : x ≤ G^[i] b)
    (hij : i ≤ j := by norm_num) : x ≤ G^[j] b :=
  hx.trans ((growth_hierarchy_axioms_holds G hG).2.2.2.1 i j b b hij le_rfl)

private lemma constant_bounded_by_triple_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b c : ℕ) (hc : c ≤ 10 ^ 9 := by norm_num) :
    c ≤ G^[3] b :=
  hc.trans ((growth_hierarchy_axioms_holds G hG).2.2.2.2.2.1 b)

private lemma sum_le_iterate_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x + y ≤ G^[k + 1] b :=
  ((growth_hierarchy_axioms_holds G hG).2.2.2.2.1 k b x y (iterate_upper_bound_transitivity_teichmuller_lift_construction hG k hx hi) (iterate_upper_bound_transitivity_teichmuller_lift_construction hG k hy hj)).1

private lemma mul_le_iterate_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x * y ≤ G^[k + 1] b :=
  ((growth_hierarchy_axioms_holds G hG).2.2.2.2.1 k b x y (iterate_upper_bound_transitivity_teichmuller_lift_construction hG k hx hi) (iterate_upper_bound_transitivity_teichmuller_lift_construction hG k hy hj)).2.1

private lemma power_bounded_by_iterate {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b x y i j : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) (hi : i ≤ k := by norm_num) (hj : j ≤ k := by norm_num) : x ^ y ≤ G^[k + 1] b :=
  ((growth_hierarchy_axioms_holds G hG).2.2.2.2.1 k b x y (iterate_upper_bound_transitivity_teichmuller_lift_construction hG k hx hi) (iterate_upper_bound_transitivity_teichmuller_lift_construction hG k hy hj)).2.2.1

private lemma apply_G_le_iterate_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b x i : ℕ} (k : ℕ) (hx : x ≤ G^[i] b)
    (hi : i ≤ k := by norm_num) : G x ≤ G^[k + 1] b :=
  ((growth_hierarchy_axioms_holds G hG).2.2.2.2.1 k b x x (iterate_upper_bound_transitivity_teichmuller_lift_construction hG k hx hi)
    (iterate_upper_bound_transitivity_teichmuller_lift_construction hG k hx hi)).2.2.2.2.2

theorem lift_bound_inequality_integral_point_heights {G G' : ℕ → ℕ} (h : Lift G G') (d H : ℕ) :
    d * (integral_bound_function G d H + 1) + 5 ≤ G' (d + H) := by
  obtain ⟨hG, hG'⟩ := h
  have hd : d ≤ G^[0] (d + H) := Nat.le_add_right d H
  have hH : H ≤ G^[0] (d + H) := Nat.le_add_left H d
  have h_log_height_bound_6 : G d ≤ G^[0 + 1] (d + H) := apply_G_le_iterate_bound hG 0 hd
  have hg : 10 ^ 4 * (40400 * (G d + 1) + 1) ≤ G^[6 + 1] (d + H) :=
    mul_le_iterate_bound hG 6 (constant_bounded_by_triple_iterate hG _ (10 ^ 4)) (sum_le_iterate_bound hG 5
      (mul_le_iterate_bound hG 4 (constant_bounded_by_triple_iterate hG _ 40400) (sum_le_iterate_bound hG 3 h_log_height_bound_6 (constant_bounded_by_triple_iterate hG _ 1)))
      (constant_bounded_by_triple_iterate hG _ 1))
  have h_thousand_le : G (10 ^ 4 * (40400 * (G d + 1) + 1)) ≤ G^[7 + 1] (d + H) := apply_G_le_iterate_bound hG 7 hg
  have hB : 25 + 6 * H + 4 * G (10 ^ 4 * (40400 * (G d + 1) + 1)) ≤ G^[9 + 1] (d + H) :=
    sum_le_iterate_bound hG 9 (sum_le_iterate_bound hG 4 (constant_bounded_by_triple_iterate hG _ 25)
      (mul_le_iterate_bound hG 3 (constant_bounded_by_triple_iterate hG _ 6) hH)) (mul_le_iterate_bound hG 8 (constant_bounded_by_triple_iterate hG _ 4) h_thousand_le)
  simp only [integral_bound_function]
  generalize 10 ^ 4 * (40400 * (G d + 1) + 1) = g at h_thousand_le hB ⊢
  generalize 25 + 6 * H + 4 * G g = B at hB ⊢
  have hB' : 10100 * (1 + B) ≤ G^[11 + 1] (d + H) :=
    mul_le_iterate_bound hG 11 (constant_bounded_by_triple_iterate hG _ 10100) (sum_le_iterate_bound hG 10 (constant_bounded_by_triple_iterate hG _ 1) hB)
  have hA : 1 + 10100 * (1 + B) ≤ G^[12 + 1] (d + H) := sum_le_iterate_bound hG 12 (constant_bounded_by_triple_iterate hG _ 1) hB'
  have hD : G d * (1 + 10100 * (1 + B) + H) ≤ G^[14 + 1] (d + H) :=
    mul_le_iterate_bound hG 14 h_log_height_bound_6 (sum_le_iterate_bound hG 13 hA hH)
  generalize G d * (1 + 10100 * (1 + B) + H) = D at hD ⊢
  have h2g : 2 * G g ≤ G^[8 + 1] (d + H) := mul_le_iterate_bound hG 8 (constant_bounded_by_triple_iterate hG _ 2) h_thousand_le
  have hE : 10100 * (1 + B) + H + 2 * D + 2 * G g + 10 ≤ G^[18 + 1] (d + H) :=
    sum_le_iterate_bound hG 18 (sum_le_iterate_bound hG 17 (sum_le_iterate_bound hG 16 (sum_le_iterate_bound hG 12 hB' hH)
      (mul_le_iterate_bound hG 15 (constant_bounded_by_triple_iterate hG _ 2) hD)) h2g) (constant_bounded_by_triple_iterate hG _ 10)
  have hsq : G (d + 100 * (1 + 10100 * (1 + B) + (10100 * (1 + B) + H + 2 * D + 2 * G g + 10))) ^ 2 ≤
      G^[23 + 1] (d + H) :=
    power_bounded_by_iterate hG 23 (apply_G_le_iterate_bound hG 22 (sum_le_iterate_bound hG 21 hd (mul_le_iterate_bound hG 20
      (constant_bounded_by_triple_iterate hG _ 100) (sum_le_iterate_bound hG 19 hA hE)))) (constant_bounded_by_triple_iterate hG _ 2)
  have hS := sum_le_iterate_bound hG 24 (sum_le_iterate_bound hG 9 h2g (constant_bounded_by_triple_iterate hG _ 20)) hsq
  have hT := sum_le_iterate_bound hG 27 (mul_le_iterate_bound hG 26 hd (sum_le_iterate_bound hG 25 hS
    (constant_bounded_by_triple_iterate hG _ 1))) (constant_bounded_by_triple_iterate hG (d + H) 5)
  exact (iterate_upper_bound_transitivity_teichmuller_lift_construction hG 99 hT).trans (hG' _)

end valuation_height_bounds_4.Integral
