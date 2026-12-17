import Proofs.cone_system_height
import Proofs.place_height_cone_fundamentals

namespace bounded_height_framework.height_bound_conjectures_2.Cone.growing_function_iterate_bounds
open bounded_height_framework.V.algebraic_independence_bounding

private theorem lt_z_self {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b < G b := by
  have : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b; omega

private theorem le_iterate_self {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (i b : ℕ) : b ≤ G^[i] b := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (lt_z_self hG _).le

private theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') :
    G^[i] b ≤ G^[j] b' := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (hb.trans (le_iterate_self hG k b'))

private theorem iterate_upper_bound_transitivity_teichmuller_lift_construction {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) : x ≤ G^[j] b :=
  hx.trans (iterate_monotone_teichmuller_lift_construction_3 hG hij le_rfl)

private theorem pow_le_iterate_succ_plus_two_growing_function_iterate_bounds_2 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b + 2) (hy : y ≤ G^[i] b + 2) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact ((Nat.pow_le_pow_left hx y).trans (Nat.pow_le_pow_right (by omega) hy)).trans (hG.2 _)

private theorem two_pow_q_le_C {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b := pow_le_iterate_succ_plus_two_growing_function_iterate_bounds_2 hG (by omega) (by omega)

private theorem entropy_subadditive {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b :=
  le_trans (by nlinarith [Nat.mul_le_mul hx hy]) (pow_le_iterate_succ_plus_two_growing_function_iterate_bounds_2 hG (i := i) (b := b) (y := 2) le_rfl (by omega))

private theorem c_plus_8_le_C {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b :=
  le_trans (by nlinarith) (pow_le_iterate_succ_plus_two_growing_function_iterate_bounds_2 hG (i := i) (b := b) (y := 2) le_rfl (by omega))

private theorem factorial_le_iterate_succ_iterate_growth_coefficient {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  x.factorial_le_pow.trans (two_pow_q_le_C hG hx hx)

private theorem iterate_bound_apply_g {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem grows_faster_than_linear {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {s : ℕ} (hs : 1 ≤ s) : s + 5 ≤ G s := by
  refine le_trans ?_ (hG.2 s)
  have h2 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

theorem graph_system_iterate_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {Q : System} {s n i : ℕ} (hQ : Q.size_bound_class s) (hn : n ≤ s)
    (hi : i ≤ (n + 3) * Q.W) (hW : 0 < Q.W) :
    0 < (s * ((n + 5) * Q.E + 1) * Q.step_three s + (n + 5) * Q.E + 1) * Q.W ∧
    0 < (s * ((n + 5) * Q.E + 1) * Q.step_three s + i) * Q.W ∧
    s * ((s * ((n + 5) * Q.E + 1) * Q.step_three s + (n + 5) * Q.E + 1) * Q.W) ≤
      (s + 1) * ((s * ((n + 5) * Q.E + 1) * Q.step_three s + i) * Q.W) ∧
    (s * ((n + 5) * Q.E + 1) * Q.step_three s + (n + 5) * Q.E + 1) * Q.W ≤ G^[10] s ∧
    G (s + Q.W + (s * ((n + 5) * Q.E + 1) * Q.step_three s + i) * Q.W) ≤ G^[10] s ∧
    ∀ L ≤ G^[11] s, (s * ((n + 5) * Q.E + 1) * Q.step_three s + (n + 5) * Q.E + 1) * Q.W * L +
      (s * ((n + 5) * Q.E + 1) * Q.step_three s + i) * Q.W * L + L ≤ G^[14] s := by
  obtain ⟨log_height_upper_bound_height_bounds_and_monotonicity, -⟩ := hQ
  have hWs : Q.W ≤ s := by omega
  have h_family_bound : Q.N ≤ s := by omega
  have h_trans_4 : Q.E ≤ s := by omega
  have hs1 : 1 ≤ s := by omega
  have h_covering_param : 0 < Q.step_three s := Nat.mul_pos hW (Nat.factorial_pos _)
  set K := (n + 5) * Q.E + 1 with hK
  set lv := Q.step_three s with hlv
  have integer_null_vector_existence_result : s + 5 ≤ G^[1] s := grows_faster_than_linear hG hs1
  have l1 : ∀ x, x ≤ s + 5 → x ≤ G^[1] s := fun x hx => hx.trans integer_null_vector_existence_result
  have hA1 : (Q.N + 1) ^ (s + 1) ≤ G^[2] s := two_pow_q_le_C hG (l1 _ (by omega)) (l1 _ (by omega))
  have hA2 : (Q.N + 1) ^ (s + 1) * (s + 1) ≤ G^[3] s := entropy_subadditive hG hA1 (iterate_upper_bound_transitivity_teichmuller_lift_construction hG (l1 _ (by omega)) (by norm_num))
  have coeff_map_2 : ((Q.N + 1) ^ (s + 1) * (s + 1)).factorial ≤ G^[4] s := factorial_le_iterate_succ_iterate_growth_coefficient hG hA2
  have hL : lv ≤ G^[5] s := entropy_subadditive hG (iterate_upper_bound_transitivity_teichmuller_lift_construction hG (l1 _ (by omega)) (by norm_num)) coeff_map_2
  have hK1 : (n + 5) * Q.E ≤ G^[2] s := entropy_subadditive hG (l1 _ (by omega)) (l1 _ (by omega))
  have hK2 : K ≤ G^[3] s := c_plus_8_le_C hG hK1 (iterate_upper_bound_transitivity_teichmuller_lift_construction hG (l1 _ (by omega)) (by norm_num))
  have left_kernel_of_one_minus_eps : s * K ≤ G^[4] s := entropy_subadditive hG (iterate_upper_bound_transitivity_teichmuller_lift_construction hG (l1 _ (by omega)) (by norm_num)) hK2
  have h_mul_le_succ : s * K * lv ≤ G^[6] s := entropy_subadditive hG (iterate_upper_bound_transitivity_teichmuller_lift_construction hG left_kernel_of_one_minus_eps (by norm_num)) hL
  have hM1 : s * K * lv + (n + 5) * Q.E + 1 ≤ G^[7] s := by
    have := c_plus_8_le_C hG h_mul_le_succ (iterate_upper_bound_transitivity_teichmuller_lift_construction hG hK2 (by norm_num))
    rw [hK] at this; omega
  have hM : (s * K * lv + (n + 5) * Q.E + 1) * Q.W ≤ G^[8] s :=
    entropy_subadditive hG hM1 (iterate_upper_bound_transitivity_teichmuller_lift_construction hG (l1 _ (by omega)) (by norm_num))
  have norm_inv_two_i_complex_le_one : i ≤ G^[6] s := iterate_upper_bound_transitivity_teichmuller_lift_construction hG (hi.trans (entropy_subadditive hG (l1 _ (by omega)) (l1 _ (by omega)))) (by norm_num)
  have he : (s * K * lv + i) * Q.W ≤ G^[8] s :=
    entropy_subadditive hG (c_plus_8_le_C hG h_mul_le_succ norm_inv_two_i_complex_le_one) (iterate_upper_bound_transitivity_teichmuller_lift_construction hG (l1 _ (by omega)) (by norm_num))
  have iter_bound_growth : s + Q.W + (s * K * lv + i) * Q.W ≤ G^[9] s :=
    c_plus_8_le_C hG (iterate_upper_bound_transitivity_teichmuller_lift_construction hG (c_plus_8_le_C hG (l1 _ (by omega)) (l1 _ (by omega))) (by norm_num)) he
  refine ⟨Nat.mul_pos (by omega) hW, Nat.mul_pos ?_ hW, ?_, iterate_upper_bound_transitivity_teichmuller_lift_construction hG hM (by norm_num), iterate_bound_apply_g hG iter_bound_growth, ?_⟩
  · have : 0 < s * K * lv := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) h_covering_param
    omega
  · have h1 : s * K ≤ s * K * lv := Nat.le_mul_of_pos_right _ h_covering_param
    have h2 : s * (s * K * lv + (n + 5) * Q.E + 1) ≤ (s + 1) * (s * K * lv + i) := by
      have : s * (s * K * lv + (n + 5) * Q.E + 1) = s * (s * K * lv) + s * K := by rw [hK]; ring
      rw [this]; nlinarith
    calc s * ((s * K * lv + (n + 5) * Q.E + 1) * Q.W) = s * (s * K * lv + (n + 5) * Q.E + 1) * Q.W := by ring
      _ ≤ (s + 1) * (s * K * lv + i) * Q.W := Nat.mul_le_mul_right _ h2
      _ = (s + 1) * ((s * K * lv + i) * Q.W) := by ring
  · intro L lie_decomp
    have hm_unit := iterate_upper_bound_transitivity_teichmuller_lift_construction hG hM (show 8 ≤ 11 by norm_num)
    have iterate_upper_bound := iterate_upper_bound_transitivity_teichmuller_lift_construction hG he (show 8 ≤ 11 by norm_num)
    have := c_plus_8_le_C hG (c_plus_8_le_C hG (entropy_subadditive hG hm_unit lie_decomp) (entropy_subadditive hG iterate_upper_bound lie_decomp)) (iterate_upper_bound_transitivity_teichmuller_lift_construction hG lie_decomp (show 11 ≤ 13 by norm_num))
    exact this

end bounded_height_framework.height_bound_conjectures_2.Cone.growing_function_iterate_bounds
