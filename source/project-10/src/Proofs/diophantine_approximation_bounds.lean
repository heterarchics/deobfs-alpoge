module
public import Proofs.diophantine_approximation_2

@[expose] public section

namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem

theorem log_of_int_eq_real_log {x : ℤ} (h : 1 ≤ x) : bounded_height_framework.negation_vector x = Real.log x := by
  have hx : (1 : ℝ) ≤ x := by exact_mod_cast h
  unfold bounded_height_framework.negation_vector
  rw [abs_of_pos (by linarith), max_eq_right hx]

theorem neg_filtered_submodule_main_theorem (x : ℤ) : bounded_height_framework.negation_vector (-x) = bounded_height_framework.negation_vector x := by
  unfold bounded_height_framework.negation_vector
  push_cast
  rw [abs_neg]

theorem p_adic_abs_eq (x : ℤ) : bounded_height_framework.negation_vector |x| = bounded_height_framework.negation_vector x := by
  unfold bounded_height_framework.negation_vector
  push_cast
  rw [abs_abs]

theorem p_adic_val_pow {d : ℤ} (hd : d ≠ 0) (E : ℕ) : bounded_height_framework.negation_vector (d ^ E) = E * bounded_height_framework.negation_vector d := by
  have h1 : (1 : ℝ) ≤ |(d : ℝ)| := by
    have : (1 : ℤ) ≤ |d| := Int.one_le_abs hd
    exact_mod_cast this
  have h2 : (1 : ℝ) ≤ |(d : ℝ)| ^ E := one_le_pow₀ h1
  unfold bounded_height_framework.negation_vector
  push_cast
  rw [abs_pow, max_eq_right h1, max_eq_right h2, Real.log_pow]

theorem approximation_bound_filtered_submodule_main_theorem {m : ℤ} (hm : 1 ≤ m) {X : ℝ} (hX : 0 ≤ X) :
    ∃ n : ℤ, 1 ≤ n ∧ X ≤ bounded_height_framework.negation_vector (1 + n * m) ∧ bounded_height_framework.negation_vector (1 + n * m) ≤ X + bounded_height_framework.negation_vector m + 2 ∧
      bounded_height_framework.negation_vector n ≤ X + 1 := by
  set y := Real.exp X with hy
  have hy1 : 1 ≤ y := by have := Real.add_one_le_exp X; linarith
  have hN1 : y ≤ (⌈y⌉₊ : ℝ) := Nat.le_ceil y
  have hN2 : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
  have he1 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp 1; linarith
  have e2_intertwining : 3 ≤ Real.exp 2 := by have := Real.add_one_le_exp 2; linarith
  have h_abs_m_eq : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_reduction_bound : (1 : ℝ) ≤ (⌈y⌉₊ : ℝ) := le_trans hy1 hN1
  have hNN : 1 ≤ ⌈y⌉₊ := by exact_mod_cast h_reduction_bound
  have nonvanishing_period : (1 : ℤ) ≤ (⌈y⌉₊ : ℤ) := by exact_mod_cast hNN
  have boolean_component_weight : (1 : ℤ) ≤ 1 + (⌈y⌉₊ : ℤ) * m := by nlinarith
  refine ⟨⌈y⌉₊, nonvanishing_period, ?_, ?_, ?_⟩
  · rw [log_of_int_eq_real_log boolean_component_weight]
    push_cast
    calc X = Real.log y := (Real.log_exp X).symm
      _ ≤ Real.log (1 + (⌈y⌉₊ : ℝ) * m) := Real.log_le_log (by linarith) (by nlinarith)
  · rw [log_of_int_eq_real_log boolean_component_weight, log_of_int_eq_real_log hm]
    push_cast
    have ha : 1 + (⌈y⌉₊ : ℝ) * m ≤ (y + 2) * m := by nlinarith
    have hb : (y + 2) * m ≤ y * m * Real.exp 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hy1) (by linarith : (0 : ℝ) ≤ m),
        mul_nonneg (sub_nonneg.2 e2_intertwining) (mul_nonneg (by linarith : (0 : ℝ) ≤ y) (by linarith : (0 : ℝ) ≤ m))]
    have hc : 1 + (⌈y⌉₊ : ℝ) * m ≤ Real.exp (X + Real.log m + 2) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (by linarith)]
      linarith
    calc Real.log (1 + (⌈y⌉₊ : ℝ) * m) ≤ Real.log (Real.exp (X + Real.log m + 2)) :=
          Real.log_le_log (by nlinarith) hc
      _ = X + Real.log m + 2 := Real.log_exp _
  · rw [log_of_int_eq_real_log nonvanishing_period]
    push_cast
    have hc : (⌈y⌉₊ : ℝ) ≤ Real.exp (X + 1) := by
      rw [Real.exp_add]
      nlinarith [mul_nonneg (sub_nonneg.2 he1) (by linarith : (0 : ℝ) ≤ y)]
    calc Real.log (⌈y⌉₊ : ℝ) ≤ Real.log (Real.exp (X + 1)) := Real.log_le_log (by linarith) hc
      _ = X + 1 := Real.log_exp _

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem

theorem bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.diophantine_approximation_existence_instance : bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.diophantine_approximation_existence_filtered_submodule_main_theorem := by
  unfold bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.diophantine_approximation_existence_filtered_submodule_main_theorem
  intro d E X hd hX
  have hM : d ^ E ≠ 0 := pow_ne_zero E hd
  have hm : (1 : ℤ) ≤ |d ^ E| := Int.one_le_abs hM
  obtain ⟨n, hn, h1, h2, h3⟩ := bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.approximation_bound_filtered_submodule_main_theorem hm hX
  rw [bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.p_adic_abs_eq, bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.p_adic_val_pow hd] at h2
  rcases lt_or_gt_of_ne hM with hneg | hpos
  · rw [abs_of_neg hneg] at h1 h2
    refine ⟨-n, ?_, ?_, ?_, ?_⟩
    · nlinarith
    · have : 1 + -n * d ^ E = 1 + n * -d ^ E := by ring
      rw [this]; exact h1
    · have : 1 + -n * d ^ E = 1 + n * -d ^ E := by ring
      rw [this]; exact h2
    · rw [bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem.neg_filtered_submodule_main_theorem]; exact h3
  · rw [abs_of_pos hpos] at h1 h2
    exact ⟨n, by nlinarith, h1, h2, h3⟩
