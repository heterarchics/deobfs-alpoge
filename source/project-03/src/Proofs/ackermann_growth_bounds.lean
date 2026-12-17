import Proofs.fast_growing_iterate_bounds
import Proofs.roth_height_bound_3

namespace bounded_height_framework.ackermann_triple_growth_bounds
open diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_roth_theorem

theorem iterate_ack_bound_algebraic_independence_bounding (m n b : ℕ) : (ack m)^[n] b ≤ ack (m + 1) (n + b) := by
  induction n with
  | zero => simpa using (lt_ack_right _ _).le
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.add_right_comm, ack_succ_succ]
    exact ack_mono_right m ih

theorem ack_lower_bound_exp {m : ℕ} (hm : 3 ≤ m) (x : ℕ) : 8 * 2 ^ x ≤ ack m x + 3 := by
  have h := ack_mono_left x hm
  have h₀ : 0 < 2 ^ x := Nat.two_pow_pos x
  simp only [ack_three, pow_add] at h
  omega

theorem iterate_bound_for_dominated_function {G : ℕ → ℕ} {m : ℕ} (hm : 4 ≤ m) (hG : ∀ b, G b ≤ (ack m)^[5] b) (b : ℕ) :
    iterated_99_composition G b ≤ (ack (m + 1))^[5] b := by
  have iter : ∀ n, G^[n] b ≤ ack (m + 1) (5 * n + b) := fun n => by
    refine le_trans (((ack_mono_right m).iterate 5).le_iterate_of_le hG n b) ?_
    rw [← Function.iterate_mul]
    exact iterate_ack_bound_algebraic_independence_bounding m _ b
  have mono := ack_mono_right (m + 1)
  have h₁ : b + 6 ≤ ack (m + 1) b := by have := add_add_one_le_ack (m + 1) b; omega
  have h₂ : 5 * 99 + b ≤ ack (m + 1) (ack (m + 1) b) := by
    have h₃ := ack_lower_bound_exp (m := m + 1) (by omega) (b + 6)
    have h₄ : b < 2 ^ b := Nat.lt_two_pow_self
    have h₅ := mono h₁
    rw [pow_add] at h₃
    omega
  have h₆ := (iter 99).trans (mono h₂)
  have h₇ : b ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) b)) :=
    le_trans (by omega) (lt_ack_right (m + 1) (ack (m + 1) (ack (m + 1) b))).le
  refine (iter _).trans (mono ?_)
  change _ ≤ ack (m + 1) (ack (m + 1) (ack (m + 1) (ack (m + 1) b)))
  generalize ack (m + 1) (ack (m + 1) (ack (m + 1) b)) = M at h₆ h₇ ⊢
  have h₈ := ack_lower_bound_exp (m := m + 1) (by omega) M
  have h₉ : M < 2 ^ M := Nat.lt_two_pow_self
  omega

theorem iterate_iterate_ack_bound {G : ℕ → ℕ} (hG : ∀ b, G b ≤ (ack 4)^[5] b) (i b : ℕ) : iterated_99_composition^[i] G b ≤ (ack (4 + i))^[5] b := by
  induction i generalizing b with
  | zero => exact hG b
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact iterate_bound_for_dominated_function (by omega) ih b

theorem helper_function_bounded_by_ack4 (h y : ℕ) : sub_fin_succ h y ≤ ack 4 (h + y) := by
  refine le_trans ?_ (iterate_ack_bound_algebraic_independence_bounding 3 h y)
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', sub_fin_succ]
    have h₁ := ack_lower_bound_exp le_rfl (sub_fin_succ h y)
    have h₂ := ack_mono_right 3 ih
    have h₃ := Nat.two_pow_pos (sub_fin_succ h y)
    omega

theorem f_h_monotone (h : ℕ) : Monotone (sub_fin_succ h) := fun x y hxy => by
  induction h with
  | zero => exact hxy
  | succ h ih => exact Nat.pow_le_pow_right two_pos ih

theorem iterate_increasing (h x : ℕ) : x ≤ sub_fin_succ h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

theorem cubic_composition {h c : ℕ} (hh : 0 < h) (hc : 4 ≤ c) : good_function_structure_probabilistic_independence_bounds fun g => sub_fin_succ h (c * (g + 1) ^ 3) := by
  obtain ⟨h, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  refine ⟨fun a b hab => f_h_monotone _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3)), fun b => ?_⟩
  have h₁ : (b + 2) * (b + 2) ≤ c * (b + 1) ^ 3 :=
    le_trans (by nlinarith [Nat.zero_le (b ^ 3), Nat.zero_le (b ^ 2)]) (Nat.mul_le_mul_right _ hc)
  calc (b + 2) ^ (b + 2) ≤ (2 ^ (b + 2)) ^ (b + 2) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((b + 2) * (b + 2)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ sub_fin_succ h (c * (b + 1) ^ 3) := Nat.pow_le_pow_right two_pos (h₁.trans (iterate_increasing _ _))

theorem iterate_bound_by_A_ackermann_triple_growth_bounds {A : ℕ → ℕ} (mono : Monotone A) (exp : ∀ x, 8 * 2 ^ x ≤ A x + 3) {h c : ℕ}
    (hA : ∀ y, sub_fin_succ h y ≤ A (h + y)) (hh : h ≤ 5) (hc : c ≤ 2 ^ 27) (g : ℕ) :
    sub_fin_succ h (c * (g + 1) ^ 3) ≤ A^[5] g := by
  have lin : ∀ x, 8 * x + 5 ≤ A x := fun x => by
    have := exp x
    have : x < 2 ^ x := Nat.lt_two_pow_self
    omega
  have h₁ : c * (g + 1) ^ 3 ≤ 2 ^ (27 + (g + 1) * 3) := by
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul hc (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
  have h₂ : 27 + (g + 1) * 3 ≤ A (A g) := by
    have := lin g
    have := lin (A g)
    omega
  have h₃ := Nat.pow_le_pow_right two_pos h₂
  have h₄ := exp (A (A g))
  have h₅ := lin (A (A (A g)))
  have h₆ := Nat.two_pow_pos (A (A g))
  refine (hA _).trans (mono ?_)
  change _ ≤ A (A (A (A g)))
  omega

theorem unnamed_ackermann_triple_growth_bounds : good_function_structure_probabilistic_independence_bounds error_schedule_g := by
  unfold error_schedule_g
  exact cubic_composition (by norm_num) (by norm_num)

theorem bounded_by_iterated_ack4 (g : ℕ) : error_schedule_g g ≤ (ack 4)^[5] g := by
  unfold error_schedule_g
  exact iterate_bound_by_A_ackermann_triple_growth_bounds (ack_mono_right 4) (ack_lower_bound_exp (by norm_num)) (helper_function_bounded_by_ack4 5) le_rfl (by norm_num) g

theorem ackermann_bound_under_iteration {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (small : ∀ b, G b ≤ (ack 4)^[5] b) (k i : ℕ) {m : ℕ} (hm : m = 4 + (k + i) + 1) :
    level_relation k (iterated_99_composition^[i] G) fun g => ack m (g + 5) := by
  subst hm
  refine ⟨h.iterate_f_omega_is_fast_growing i, fun b => ?_⟩
  rw [← Function.iterate_add_apply]
  exact ((iterate_iterate_ack_bound small (k + i) b).trans (iterate_ack_bound_algebraic_independence_bounding _ 5 b)).trans_eq (congrArg (ack _) (Nat.add_comm 5 b))

end bounded_height_framework.ackermann_triple_growth_bounds
