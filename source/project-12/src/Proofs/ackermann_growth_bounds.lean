import Proofs.diophantine_height_bounds_3
import Proofs.iterate_max_approximation_bound
import Proofs.valuation_height_bounds_4

namespace bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main
open valuation_height_bounds_4

theorem ack_monotone_right_shift (m n k : ℕ) : ack m (n + k) ≤ ack (m + k) n := by
  induction k generalizing m with
  | zero => rfl
  | succ k h => exact (ack_succ_right_le_ack_succ_left m _).trans ((h _).trans_eq (by congr 1; omega))

theorem ack_iterate_bound_diophantine_approximation_framework_3 (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (b + n) := by
  induction n with
  | zero => exact (lt_ack_right _ _).le
  | succ n h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right m h

theorem ack4_dominates_sum_product_power {a b x y : ℕ} (ha : a ≤ x) (hb : b ≤ x) (hy : ack 4 (x + 3) ≤ y) :
    a + b ≤ y ∧ a * b ≤ y ∧ a ^ b ≤ y := by
  have p : ∀ y, 2 * 2 ^ y ≤ ack 3 y := fun y => by
    have := Nat.one_le_two_pow (n := y); rw [ack_three, pow_add]; omega
  have q : ∀ y z, y ≤ z → 2 ^ y ≤ ack 3 z := fun y z h => by
    have := p y; have : ack 3 y ≤ ack 3 z := ack_mono_right 3 h; omega
  have l : x ≤ 2 ^ x := Nat.lt_two_pow_self.le
  have h1 : x + x ≤ ack 3 x := by have := p x; omega
  have h2 : x * x ≤ ack 3 (ack 3 x) := (Nat.mul_le_mul l l).trans (pow_add 2 x x ▸ q _ _ h1)
  have h3 : a ^ b ≤ ack 3 (ack 3 (ack 3 x)) := (Nat.pow_le_pow_left (ha.trans l) b).trans
    (pow_mul 2 x b ▸ q _ _ ((Nat.mul_le_mul_left x hb).trans h2))
  have h4 : ack 3 (ack 3 (ack 3 x)) ≤ y := (ack_iterate_bound_diophantine_approximation_framework_3 3 3 x).trans hy
  have := lt_ack_right 3 (ack 3 x); have := lt_ack_right 3 (ack 3 (ack 3 x)); have := Nat.mul_le_mul ha hb
  omega

theorem ack_m7_dominates_sum_product_power {a b x : ℕ} (m : ℕ) (ha : a ≤ x) (hb : b ≤ x) :
    a + b ≤ ack (m + 7) x ∧ a * b ≤ ack (m + 7) x ∧ a ^ b ≤ ack (m + 7) x :=
  ack4_dominates_sum_product_power ha hb ((ack_monotone_right_shift 4 x 3).trans (ack_mono_left x (by omega)))

theorem power_dominated_by_ack4_iterate (b : ℕ) : (b + 2) ^ (b + 2) ≤ (ack 4)^[5] b := by
  refine (ack4_dominates_sum_product_power le_rfl le_rfl (ack_mono_right 4 (?_ : _ ≤ ack 4 (ack 4 (ack 4 (ack 4 b)))))).2.2
  have := add_lt_ack 4 b; have := lt_ack_right 4 (ack 4 b); have := lt_ack_right 4 (ack 4 (ack 4 b))
  have := lt_ack_right 4 (ack 4 (ack 4 (ack 4 b)))
  omega

structure Le (m j x a : ℕ) : Prop where
  le : a ≤ (ack (m + 7))^[j] x

variable {m i j x a b : ℕ}
theorem Le.le_ack_bound {c : ℕ} (h : c ≤ ack (m + 7) ((ack (m + 7))^[j] x)) : Le m (j + 1) x c :=
  ⟨by rwa [Function.iterate_succ_apply']⟩
theorem Le.add (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a + b) := .le_ack_bound (ack_m7_dominates_sum_product_power m ha.le hb.le).1
theorem Le.mul (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a * b) := .le_ack_bound (ack_m7_dominates_sum_product_power m ha.le hb.le).2.1
theorem Le.pow (ha : Le m j x a) (hb : Le m j x b) : Le m (j + 1) x (a ^ b) := .le_ack_bound (ack_m7_dominates_sum_product_power m ha.le hb.le).2.2
theorem Le.le_domination {k : ℕ} (h : b ≤ ack k a) (hk : k ≤ m + 7) (ha : Le m j x a) : Le m (j + 1) x b :=
  .le_ack_bound (h.trans (ack_le_ack hk ha.le))
theorem Le.mono (ha : Le m i x a) (h : i ≤ j) : Le m j x a := by
  induction h with
  | refl => exact ha
  | step _ k => exact .le_ack_bound (k.le.trans (lt_ack_right _ _).le)
theorem Le.le_base (h : a ≤ x) : Le m j x a := Le.mono (i := 0) ⟨h⟩ j.zero_le
theorem Le.max (ha : Le m j x a) (hb : Le m j x b) : Le m j x (max a b) := ⟨max_le ha.le hb.le⟩

macro "piecewise_reflection_function" : tactic => `(tactic| repeat' first
  | exact Le.mono (by with_reducible assumption) (by omega)
  | with_reducible apply Le.add | with_reducible apply Le.mul | with_reducible apply Le.pow | exact Le.le_base (by omega))

theorem step_family {e H n : ℕ} (hx : 4 ≤ x) (he : Le 0 j x e) (hH : Le 0 j x H) (hn : Le 0 j x n) :
    (Le 0 (j + 30) x (square_of_odd e) ∧ Le 0 (j + 30) x (aux_bound_d e H + H) ∧ Le 0 (j + 30) x (e * (n + 1))) ∧
    Le 0 (j + 30) x (variable_count_bound_valuation_height_bounds_5 e H n) ∧ Le 0 (j + 30) x (total_complexity_bound e H n) ∧
    Le 0 (j + 30) x (height_bound_formula_def e H) ∧ Le 0 (j + 30) x (height_bound_composite e H) := by
  have a : Le 0 (j + 4) x (bound_2_pow_e_e_plus_1_H e H) := by unfold bound_2_pow_e_e_plus_1_H; piecewise_reflection_function
  have b : Le 0 (j + 18) x (aux_bound_c e H) := by
    unfold aux_bound_c; rw [bound_2_pow_e_e_plus_1_H.eq_1 (2 * e + 1)]; unfold aux_bound_b aux_bound_a tower_bound_valuation_height_bounds_5_4; piecewise_reflection_function
  have c : Le 0 (j + 5) x (tower_bound_valuation_height_bounds_5_2 e H) := by unfold tower_bound_valuation_height_bounds_5_2; piecewise_reflection_function
  have d : Le 0 (j + 12) x (height_bound_e_H e H) := by unfold height_bound_e_H; piecewise_reflection_function
  unfold square_of_odd aux_bound_d height_bound_formula_valuation_height_bounds_5 variable_count_bound_valuation_height_bounds_5 total_complexity_bound height_bound_formula_def height_bound_composite
    height_bound_fn coefficient_bound_formula height_bound_function_valuation_height_bounds_5 degree_bound_e_H
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> piecewise_reflection_function

theorem le_iterated_growth (hx : 4 ≤ x) (k : ℕ) : ∀ j e H n, Le 0 j x e → Le 0 j x H → Le 0 j x n →
    Le 0 (j + 32 * k + 30) x (iterate_max k (e, H, n)) ∧ Le 0 (j + 32 * k + 30) x (iterate_max_with_increment k (e, H, n)) := by
  induction k with
  | zero => exact fun j e H n he hH hn => have s := (step_family hx he hH hn).2; ⟨s.1, s.2.1⟩
  | succ k ih =>
    intro j e H n he hH hn
    obtain ⟨⟨s1, s2, main_theorem_chain_2_main_implication_chains⟩, main_theorem_chain_3_main_implication_chains, hypotheses_implication_chain, -⟩ := step_family hx he hH hn
    have e6_weight_finset : Le 0 (j + 30) x (aux_bound_d e H) := ⟨(Nat.le_add_right _ _).trans s2.le⟩
    obtain ⟨t1, t2⟩ := ih _ _ _ _ s1 e6_weight_finset main_theorem_chain_2_main_implication_chains
    refine ⟨(main_theorem_chain_3_main_implication_chains.mono (by omega)).max (t1.mono (by omega)), (hypotheses_implication_chain.mono (by omega)).max ?_⟩
    exact ((t2.add ((step_family hx s1 e6_weight_finset main_theorem_chain_2_main_implication_chains).2.2.2.1.mono (by omega))).add
      ((step_family hx s1 s2 main_theorem_chain_2_main_implication_chains).2.2.2.2.mono (by omega))).mono (by omega)

theorem bound_lemma_5_19 {G K : ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b) (hK : ∀ n, K n ≤ ack 4 (10 + 2 ^ 15 * (n + 2)))
    (hx : 84 ≤ x) : Le 5 19 x (bound x ((x + 3) ^ 3) G (bound_function_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound K)) ∧
      Le 5 19 x (2 * quadratic_growth_bound_diophantine_approximation_framework_3 ((x + 3) ^ 3) + 2) := by
  have hn : Le 5 2 x ((x + 3) ^ 3) := by piecewise_reflection_function
  generalize (x + 3) ^ 3 = n at hn
  have h1 : Le 5 6 x (quadratic_growth_bound_diophantine_approximation_framework_3 n) := by unfold quadratic_growth_bound_diophantine_approximation_framework_3; piecewise_reflection_function
  have h2 : Le 5 4 x (polynomial_seventh_power_bound n) := by unfold polynomial_seventh_power_bound; piecewise_reflection_function
  have h3 : Le 5 6 x (G (polynomial_seventh_power_bound n ^ 4)) := .le_domination (hG _) le_rfl (by piecewise_reflection_function)
  have h4 : Le 5 7 x (param_b_n_k_exp n + 1) := by unfold param_b_n_k_exp; piecewise_reflection_function
  have h5 : Le 5 7 x (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n) := by piecewise_reflection_function
  have reduction_coordinate_height_dichotomy : Le 5 4 x (6 * n ^ 2) := by piecewise_reflection_function
  have h7 : Le 5 16 x ((Finset.range (6 * n ^ 2 + 1)).sup fun d =>
      bound_function_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound K d (param_b_n_k_exp n) (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n)) := ⟨Finset.sup_le fun d hd => by
    have hd : Le 5 4 x d := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)).trans reduction_coordinate_height_dichotomy.le⟩
    have hy : Le 5 7 x ((ack (5 + 7))^[7] x) := ⟨le_rfl⟩
    obtain ⟨a, b⟩ := le_iterated_growth (Le.le_base (m := 5) (j := 7) (show 4 ≤ x by omega)).le d 0 _ _ _
      ⟨(hd.mono (by omega)).le⟩ ⟨h4.le⟩ ⟨h5.le⟩
    generalize (ack (5 + 7))^[7] x = y at hy a b
    have a : Le 5 9 x (def_a_iterate_max_bound d (param_b_n_k_exp n) (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n)) := .le_domination (a.le.trans (ack_iterate_bound_diophantine_approximation_framework_3 _ _ _)) (by omega) (by piecewise_reflection_function)
    have b : Le 5 9 x (def_b_iterate_max_with_increment_bound d (param_b_n_k_exp n) (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n)) := .le_domination (b.le.trans (ack_iterate_bound_diophantine_approximation_framework_3 _ _ _)) (by omega) (by piecewise_reflection_function)
    have c : Le 5 13 x (K (def_a_iterate_max_bound d (param_b_n_k_exp n) (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n))) := .le_domination (hK _) (by omega) (by piecewise_reflection_function)
    refine Le.le ?_
    unfold bound_function_valuation_height_bounds_5; piecewise_reflection_function⟩
  unfold bound g_of_n_fourth_power_product
  constructor <;> piecewise_reflection_function

theorem bound_power_inequality {G K : ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b) (hK : ∀ n, K n ≤ ack 4 (10 + 2 ^ 15 * (n + 2)))
    (he : x = ack 12 8) {R k : ℕ} (hR : R ≠ 0) (hk : k ≤ 2 * quadratic_growth_bound_diophantine_approximation_framework_3 ((x + 3) ^ 3) + 2) :
    bound x ((x + 3) ^ 3) G (bound_function_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound K) * R ^ k ≤ (2 * R) ^ ack 13 28 := by
  subst he
  have hx : 84 ≤ ack 12 8 := le_trans (by norm_num) (ack_m7_dominates_sum_product_power (a := 8) (b := 8) 5 le_rfl le_rfl).2.2
  obtain ⟨⟨a⟩, ⟨b⟩⟩ := bound_lemma_5_19 hG hK hx
  have c : (ack (5 + 7))^[19] (ack 12 8) ≤ ack 13 28 :=
    (Function.iterate_succ_apply (ack 12) 19 8).ge.trans (ack_iterate_bound_diophantine_approximation_framework_3 12 20 8)
  rw [mul_pow]
  exact Nat.mul_le_mul ((a.trans c).trans Nat.lt_two_pow_self.le)
    (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hR) (hk.trans (b.trans c)))

end bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main
