import Proofs.iterated_power_growth_bound
import Proofs.diophantine_complexity_bounds_4

namespace bounded_height_framework.E
open height_bound_monomial_system diophantine_approximation_height_bounds

namespace hydra_growth_complexity_bounds

theorem tower_function_add_monotonicity (h y c : ℕ) : sub_fin_succ h y + c ≤ sub_fin_succ h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ sub_fin_succ h y := Nat.two_pow_pos _
    rw [sub_fin_succ, pow_add]
    nlinarith

theorem tower_function_monotone_in_second_arg (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : sub_fin_succ h y ≤ sub_fin_succ h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (tower_function_add_monotonicity h y c)

theorem nat_leq_tower_function (h y : ℕ) : y ≤ sub_fin_succ h y := by
  simpa using (Nat.le_add_left y _).trans (tower_function_add_monotonicity h 0 y)

def equiv_structure (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ sub_fin_succ h (y + c)

variable {h y c c' a b : ℕ}

theorem equiv_structure.mono (ha : equiv_structure h y c a) (hc : c ≤ c') : equiv_structure h y c' a :=
  ha.trans (tower_function_monotone_in_second_arg (h + 2) (Nat.add_le_add_left hc y))
theorem equiv_structure.weight_dominate (ha : equiv_structure h y c a) (hb : b ≤ a) : equiv_structure h y c b := hb.trans ha
theorem tower_bound_of_single_exp (ha : a ≤ 2 ^ (y + c)) : equiv_structure h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (nat_leq_tower_function (h + 1) _))
theorem tower_bound_large_y (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : equiv_structure h y 0 a :=
  tower_bound_of_single_exp (ha.trans (Nat.pow_le_pow_right two_pos hy))
theorem equiv_structure.pow (ha : equiv_structure h y c a) (e : ℕ) : equiv_structure h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_ (Nat.pow_le_pow_right two_pos (tower_function_add_monotonicity h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
theorem equiv_structure.mul (ha : equiv_structure h y c a) (hb : equiv_structure h y c' b) : equiv_structure h y (max c c' + 2) (a * b) :=
  (equiv_structure.pow (a := 2 ^ 2 ^ sub_fin_succ h (y + max c c')) le_rfl 2).weight_dominate
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
theorem equiv_structure.add (ha : equiv_structure h y c a) (hb : equiv_structure h y c' b) : equiv_structure h y (max c c' + 2) (a + b) := by
  refine (equiv_structure.pow (a := 2 ^ 2 ^ sub_fin_succ h (y + max c c')) le_rfl 2).weight_dominate
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
theorem equiv_structure.exp (ha : equiv_structure h y c a) : equiv_structure (h + 1) y c (2 ^ a) := Nat.pow_le_pow_right two_pos ha
theorem equiv_structure.up (ha : equiv_structure h y c a) : equiv_structure (h + 1) y c a := ha.exp.weight_dominate Nat.lt_two_pow_self.le
theorem equiv_structure.pow_step (ha : equiv_structure (h + 1) y c a) (hb : equiv_structure h y c' b) : equiv_structure (h + 1) y (max c c' + 2) (a ^ b) :=
  (equiv_structure.mul (a := 2 ^ 2 ^ sub_fin_succ h (y + c)) le_rfl hb).exp.weight_dominate
    ((Nat.pow_le_pow_left ha b).trans (pow_mul 2 _ b).ge)
theorem equiv_structure.shift_y (ha : equiv_structure h y c a) : equiv_structure h (y + c) 0 a := ha
theorem equiv_structure.shift_y_back (ha : equiv_structure h (y + c) c' a) : equiv_structure h y (c + c') a := by
  rwa [equiv_structure, ← add_assoc]

variable (hy : 20 ≤ y) {k : ℕ} (hk : equiv_structure h y 0 k)
include hy hk

theorem base_bound : equiv_structure h y 30 (combined_degree_bound_bounded_height_framework k) := by
  have n := @tower_bound_large_y h y hy
  have ceiling_quotient_formula := hk.add (n 1)
  have degree_formula_local_embedding_approximation := hk.add (n 2)
  exact (((n 32).mul (ceiling_quotient_formula.pow 2)).mul (((((n 128).mul (degree_formula_local_embedding_approximation.pow 2)).mul (degree_formula_local_embedding_approximation.pow 5)).add ((n 16).mul (degree_formula_local_embedding_approximation.pow 5))).add
    ((n 16).mul (ceiling_quotient_formula.pow 3)))).mono (by decide)

theorem bound_tower_function_bounds_2 : equiv_structure (h + 1) y 80 (pair_correlation_complexity.diagonal_complexity k) := by
  have n₀ := @tower_bound_large_y h y hy
  have n := @tower_bound_large_y (h + 1) y hy
  have b₀ := hk.pow 2
  have b := b₀.up
  have k' := hk.up
  have E := ((((n 100).mul (b.add (n 1))).mul k').mul ((((((n (10 ^ 4)).mul (b.pow 2)).mul
    (((n 2).mul b).pow_step b₀)).mul k').add (n 1)))).mono (c' := 20) (by decide)
  have A := (((n 4).mul k').mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono (c' := 30) (by decide)
  have H := ((((n 3).pow_step ((n₀ 25).add b₀)).mul (E.pow_step (b₀.add (n₀ 2)))).pow_step ((n₀ 8).mul (hk.pow 2))).mono
    (c' := 30) (by decide)
  have Y := ((((((n 7).mul k').mul H).mul b).mul (E.pow 3)).mul (A.pow 2)).mono (c' := 50) (by decide)
  exact (((((((n 100).mul b).mul k').mul (E.pow 3)).mul A).mul (Y.pow_step ((n₀ 2).mul b₀))).add (n 100)).mono (by decide)

theorem bound_tower_function_bounds_3 : equiv_structure (h + 3) y 100 (composite_bound_p pair_correlation_complexity.diagonal_complexity tower_double_exp_approximation_framework k) := by
  have n := @tower_bound_large_y (h + 1) y hy
  have D := (bound_tower_function_bounds_2 (le_add_right hy) ((tower_bound_large_y hy 20).mul (hk.pow 4)).shift_y).shift_y_back
  exact (((n 100000).mul (((n 2).mul hk.up).mul D)).add (n 100000)).exp.exp.mono (by decide)

theorem bound_tower_function_bounds_4 : equiv_structure (h + 6) y 130 (e_base_sequence k) := by
  have n := @tower_bound_large_y (h + 6) y hy
  have S : equiv_structure (h + 3) y 12 (hilbert_nullstellensatz_core.tower_height (1000 * k ^ 8)) :=
    (((tower_bound_large_y hy 1000).mul (hk.pow 8)).add (tower_bound_large_y hy 4)).exp.exp.exp.mono (by decide)
  have M := (bound_tower_function_bounds_3 (le_add_right hy) S.shift_y).shift_y_back
  exact ((((n (10 ^ 4)).mul (hk.up.up.up.up.up.up.pow 8)).mul
    (((M.add (n 1)).mul S.up.up.up).add (n 1))).pow 2).mono (by decide)

omit hy hk

theorem succ_le_tower_bound (S N : ℕ) : witt_approximation_core.iterate_next_n S N + 1 ≤ (N + 1) ^ 2 ^ S := by
  induction S with
  | zero => simp [witt_approximation_core.iterate_next_n]
  | succ S ih =>
    rw [witt_approximation_core.iterate_next_n, Function.iterate_succ_apply', pow_succ 2, pow_mul]
    refine le_trans ?_ (Nat.pow_le_pow_left ih 2)
    rw [witt_approximation_core.next_n_formula, witt_approximation_core.iterate_next_n]
    nlinarith

theorem at_height_7 (d t : ℕ) : equiv_structure 7 (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t) 300 (e_two_arg_function d t) := by
  have e : s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t = 100 * rank_bound_height_bound_monomial_system d t := by rw [s_eq_lam, rank_bound_height_bound_monomial_system, witt_approximation_core.final_param_eq_54]; ring
  have h1 := at_least_two_bounded_height_framework d t
  have h2 := opaque_function_lower_bound_8d d t
  rw [e_two_arg_function, composite_bound_function_bounded_height_framework, auxiliary_bound_computation, linear_factor_bound_expression_positivity]
  generalize s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t = l at e ⊢
  generalize rank_bound_height_bound_monomial_system d t = r at e h1 h2 ⊢
  have hy : 20 ≤ l := by omega
  have n₀ := @tower_bound_large_y 0 l hy
  have n := @tower_bound_large_y 1 l hy
  have L : equiv_structure 0 l 0 l := tower_bound_of_single_exp Nat.lt_two_pow_self.le
  have R : equiv_structure 0 l 0 r := L.weight_dominate (by omega)
  have D : equiv_structure 0 l 0 d := L.weight_dominate (by omega)
  have m0 : 2 * witt_approximation_core.specialized_power_bound l ≤ 2 ^ (l + 8) := by
    have : 4 ^ ((l + 6 + 1) / 2) ≤ 2 ^ (l + 7) := by
      rw [show 4 = 2 ^ 2 from rfl, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [witt_approximation_core.specialized_power_bound, witt_approximation_core.power_bound_formula, witt_approximation_core.base_parameter_b, pow_succ]
    omega
  have M : equiv_structure 0 l 8 (witt_approximation_core.specialized_power_bound l) := tower_bound_of_single_exp (by omega)
  have T := (n₀ 8).mul ((M.add (n₀ 1)).pow 2)
  have S : equiv_structure 0 l 8 (2 ^ (2 * witt_approximation_core.specialized_power_bound l)) := Nat.pow_le_pow_right two_pos m0
  have κ : equiv_structure 1 l 30 (witt_approximation_core.main_bound_power_sum_bounds l + 1) :=
    (((((n₀ 2).mul (T.mul (L.add (n₀ (witt_approximation_core.combined_param + 2) (by decide))))).add (n₀ 1)).up.pow_step S).weight_dominate (succ_le_tower_bound _ _)).mono
      (by decide)
  have K : equiv_structure 1 l 40 (threshold_k d r witt_approximation_core.Q_times_opaque_zero_le_J l (witt_approximation_core.specialized_power_bound l) (witt_approximation_core.main_bound_power_sum_bounds l)) :=
    ((((n 100).mul D.up).mul (R.up.pow 4)).mul ((T.mul ((L.add (n₀ witt_approximation_core.Q_times_opaque_zero_le_J (by decide))).add (n₀ 1))).up.add
      ((((n 8).mul D.up).pow_step (D.add (n₀ 1))).mul κ))).mono (by decide)
  have O := (base_bound (le_add_right hy) K.shift_y).shift_y_back
  have B := (bound_tower_function_bounds_4 (le_add_right hy) O.shift_y).shift_y_back
  have C : equiv_structure 0 l 20 (r * F.extended_degree_bound d r) :=
    (R.mul ((n₀ 100).mul (((n₀ 100).mul ((D.add (n₀ 1)).pow 3)).add ((D.add (n₀ 1)).mul (R.pow 4))))).mono (by decide)
  have one := @tower_bound_large_y 7 l hy 1
  exact (((C.up.up.up.up.up.up.up.add B).add ((B.add one).mul O.up.up.up.up.up.up)).add one).mono (by decide)

theorem plus_bound (d t : ℕ) : s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t + 302 ≤ 2 ^ (d + 14) * (t + 2) := by
  have h : 0 < 2 ^ d * (t + 2) := by positivity
  have e : s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J d t = 8800 * (2 ^ d * (t + 2)) := by rw [s_eq_lam, witt_approximation_core.final_param_eq_54]; ring
  have e' : 2 ^ (d + 14) * (t + 2) = 16384 * (2 ^ d * (t + 2)) := by ring
  omega
end hydra_growth_complexity_bounds
open hydra_growth_complexity_bounds

theorem le_approximation_framework_2 (d n : ℕ) : e_two_arg_function d n ≤ sub_fin_succ 9 (2 ^ (d + 14) * (n + 2)) :=
  le_trans (at_height_7 d n) (tower_function_monotone_in_second_arg 9 ((Nat.add_le_add_left (by decide) _).trans (plus_bound d n)))

theorem le_approximation_framework_3 (n : ℕ) : kernel_sub n ≤ sub_fin_succ 10 (2 ^ 15 * (n + 2)) := by
  have h3 : equiv_structure 8 (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J 1 n) 2 3 := tower_bound_of_single_exp (by rw [pow_add]; have := Nat.two_pow_pos (s_eq_lam witt_approximation_core.Q_times_opaque_zero_le_J 1 n); omega)
  exact le_trans ((h3.pow_step (at_height_7 1 n)).mono (c' := 302) (by decide)) (tower_function_monotone_in_second_arg 10 (plus_bound 1 n))

theorem conditional_approximation_framework_2 (h : ∀ d n : ℕ, extended_graph_type d (1 / (n + 1)) (e_two_arg_function d n)) : generalized_growth_bound_prop := fun d n F _ _ hF x h0 h1 =>
  (h d n F hF x h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_approximation_framework_2 d n)) (zero_le_one.trans (unit_lower_bound F))))

theorem conditional_approximation_framework_3 (h : ∀ n : ℕ, abc_inequality (1 / (n + 1)) (kernel_sub n)) : growth_bound_prop_diophantine_approximation_height_bounds := fun n a b c ha hb hab e =>
  (h n a b c ha hb hab e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_approximation_framework_3 n)) (by positivity))

end bounded_height_framework.E
