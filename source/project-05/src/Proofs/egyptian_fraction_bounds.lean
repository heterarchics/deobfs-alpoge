module
public import Proofs.binary_form_height_bound
public import Proofs.valuation_height_properties
public import Proofs.valuation_height_decay

@[expose] public section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Module Polynomial diophantine_approximation_height_bounds

private lemma forty_two_inequality (p q r : ℕ) (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : q * r + p * r + p * q < p * q * r) : 42 * (q * r + p * r + p * q) ≤ 41 * (p * q * r) := by
  rcases Nat.lt_or_ge p 4 with nonneg_eight_m0 | nonneg_eight_m0
  · rcases Nat.lt_or_ge q 7 with coeff_le_scaled | coeff_le_scaled
    · interval_cases p <;> interval_cases q <;> omega
    · interval_cases p <;> nlinarith [Nat.mul_le_mul_right r coeff_le_scaled]
  · nlinarith [Nat.mul_le_mul_right r hpq, Nat.mul_le_mul_right q (hpq.trans hqr),
      Nat.mul_le_mul_right (q * r) nonneg_eight_m0]

private lemma egyptian_fraction_bound_ordered (p q r : ℕ) (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r)
    (h : (1 : ℝ) / p + 1 / q + 1 / r < 1) : (1 : ℝ) / p + 1 / q + 1 / r ≤ 41 / 42 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hp.trans_le hpq
  have hr' : (0 : ℝ) < r := by exact_mod_cast (hp.trans_le hpq).trans_le hqr
  have e : (1 : ℝ) / p + 1 / q + 1 / r =
      ((q * r + p * r + p * q : ℕ) : ℝ) / ((p * q * r : ℕ) : ℝ) := by
    push_cast
    field_simp
  have hP : (0 : ℝ) < ((p * q * r : ℕ) : ℝ) := by push_cast; positivity
  rw [e] at h ⊢
  rw [div_lt_one hP] at h
  have hn : q * r + p * r + p * q < p * q * r := by exact_mod_cast h
  have hb : ((42 * (q * r + p * r + p * q) : ℕ) : ℝ) ≤ ((41 * (p * q * r) : ℕ) : ℝ) := by
    exact_mod_cast forty_two_inequality p q r hp hpq hqr hn
  rw [div_le_iff₀ hP]
  push_cast at hb ⊢
  linarith

private lemma egyptian_fraction_bound_positive (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : (1 : ℝ) / p + 1 / q + 1 / r < 1) : (1 : ℝ) / p + 1 / q + 1 / r ≤ 41 / 42 := by
  rcases le_total p q with h1 | h1 <;> rcases le_total q r with h2 | h2 <;>
    rcases le_total p r with h3 | h3
  all_goals first
    | exact egyptian_fraction_bound_ordered p q r hp (by omega) (by omega) h
    | (have := egyptian_fraction_bound_ordered p r q hp (by omega) (by omega) (by linarith); linarith)
    | (have := egyptian_fraction_bound_ordered q p r hq (by omega) (by omega) (by linarith); linarith)
    | (have := egyptian_fraction_bound_ordered q r p hq (by omega) (by omega) (by linarith); linarith)
    | (have := egyptian_fraction_bound_ordered r p q hr (by omega) (by omega) (by linarith); linarith)
    | (have := egyptian_fraction_bound_ordered r q p hr (by omega) (by omega) (by linarith); linarith)

private lemma valuation_ratio_trichotomy {K : Type} [Field K] (w : Valuation K (WithZero (Multiplicative ℤ))) {a b c x y z : K}
    {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (hwa : w a = 1) (hwb : w b = 1) (hwc : w c = 1) (hxi : w x ≤ 1) (hyi : w y ≤ 1)
    (hzi : w z ≤ 1) (hnc : w x = 1 ∨ w y = 1 ∨ w z = 1)
    (heq : a * x ^ p + b * y ^ q = c * z ^ r) :
    (w (a * x ^ p / (c * z ^ r)) < 1 →
        w (a * x ^ p / (c * z ^ r)) ≤ WithZero.exp (-(p : ℤ))) ∧
      (1 < w (a * x ^ p / (c * z ^ r)) →
        WithZero.exp (r : ℤ) ≤ w (a * x ^ p / (c * z ^ r))) ∧
      (w (a * x ^ p / (c * z ^ r) - 1) < 1 →
        w (a * x ^ p / (c * z ^ r) - 1) ≤ WithZero.exp (-(q : ℤ))) := by
  obtain ⟨m, hm⟩ : ∃ m : ℤ, w x = WithZero.exp m :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff w).2 hx)).symm⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, w y = WithZero.exp n :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff w).2 hy)).symm⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, w z = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff w).2 hz)).symm⟩
  rw [hm, WithZero.exp_le_one_iff] at hxi
  rw [hn, WithZero.exp_le_one_iff] at hyi
  rw [hk, WithZero.exp_le_one_iff] at hzi
  simp only [hm, hn, hk, WithZero.exp_eq_one] at hnc
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hr' : (0 : ℤ) < r := by exact_mod_cast hr
  have tree_eval_degree_bound : w (a * x ^ p) = WithZero.exp ((p : ℤ) * m) := by
    rw [map_mul, map_pow, hwa, hm, one_mul, ← WithZero.exp_nsmul, nsmul_eq_mul]
  have matrix_determinant_diophantine_approximation : w (b * y ^ q) = WithZero.exp ((q : ℤ) * n) := by
    rw [map_mul, map_pow, hwb, hn, one_mul, ← WithZero.exp_nsmul, nsmul_eq_mul]
  have descent_approximation_framework : w (c * z ^ r) = WithZero.exp ((r : ℤ) * k) := by
    rw [map_mul, map_pow, hwc, hk, one_mul, ← WithZero.exp_nsmul, nsmul_eq_mul]
  have cz_pow_ne_zero : c * z ^ r ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hz)
  have hu1 : a * x ^ p / (c * z ^ r) - 1 = -(b * y ^ q) / (c * z ^ r) := by
    field_simp
    linear_combination heq
  have w_val_exp : w (a * x ^ p / (c * z ^ r)) = WithZero.exp ((p : ℤ) * m - r * k) := by
    rw [map_div₀, tree_eval_degree_bound, descent_approximation_framework, ← WithZero.exp_sub]
  have h_val_eq_3 : w (a * x ^ p / (c * z ^ r) - 1) = WithZero.exp ((q : ℤ) * n - r * k) := by
    rw [hu1, map_div₀, Valuation.map_neg, matrix_determinant_diophantine_approximation, descent_approximation_framework, ← WithZero.exp_sub]
  have hxz : ¬ (m < 0 ∧ k < 0) := by
    rintro ⟨h1, h2⟩
    have h3 : w (b * y ^ q) < 1 := by
      rw [show b * y ^ q = c * z ^ r - a * x ^ p by linear_combination heq]
      refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ ?_)
      · rw [descent_approximation_framework, WithZero.exp_lt_one_iff]; nlinarith
      · rw [tree_eval_degree_bound, WithZero.exp_lt_one_iff]; nlinarith
    rw [matrix_determinant_diophantine_approximation, WithZero.exp_lt_one_iff] at h3
    have : n < 0 := by nlinarith
    omega
  have hxy : ¬ (m < 0 ∧ n < 0) := by
    rintro ⟨h1, h2⟩
    have h3 : w (c * z ^ r) < 1 := by
      rw [← heq]
      refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
      · rw [tree_eval_degree_bound, WithZero.exp_lt_one_iff]; nlinarith
      · rw [matrix_determinant_diophantine_approximation, WithZero.exp_lt_one_iff]; nlinarith
    rw [descent_approximation_framework, WithZero.exp_lt_one_iff] at h3
    have : k < 0 := by nlinarith
    omega
  have hyz : ¬ (n < 0 ∧ k < 0) := by
    rintro ⟨h1, h2⟩
    have h3 : w (a * x ^ p) < 1 := by
      rw [show a * x ^ p = c * z ^ r - b * y ^ q by linear_combination heq]
      refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ ?_)
      · rw [descent_approximation_framework, WithZero.exp_lt_one_iff]; nlinarith
      · rw [matrix_determinant_diophantine_approximation, WithZero.exp_lt_one_iff]; nlinarith
    rw [tree_eval_degree_bound, WithZero.exp_lt_one_iff] at h3
    have : m < 0 := by nlinarith
    omega
  have main_conjunction_third_group_holds : m = 0 ∨ k = 0 := by omega
  have hnk : n = 0 ∨ k = 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [w_val_exp, WithZero.exp_lt_one_iff, WithZero.exp_le_exp]
    intro h
    rcases main_conjunction_third_group_holds with rfl | rfl
    · nlinarith
    · have : m ≤ -1 := by nlinarith
      nlinarith
  · rw [w_val_exp, WithZero.one_lt_exp_iff, WithZero.exp_le_exp]
    intro h
    rcases main_conjunction_third_group_holds with rfl | rfl
    · have : k ≤ -1 := by nlinarith
      nlinarith
    · nlinarith
  · rw [h_val_eq_3, WithZero.exp_lt_one_iff, WithZero.exp_le_exp]
    intro h
    rcases hnk with rfl | rfl
    · nlinarith
    · have : n ≤ -1 := by nlinarith
      nlinarith

theorem divisor_bound : valuation_extension_one_fiftieth_implies_three_term_superelliptic_bound := by
  intro d A hA F _ _ hd S a b c x y z p q r ha hb hc hx hy hz hp hq hr hs hxS hyS h_witness_3 hnc heq
  classical
  have cz_pow_ne_zero : c * z ^ r ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hz)
  have hu0 : a * x ^ p / (c * z ^ r) ≠ 0 :=
    div_ne_zero (mul_ne_zero ha (pow_ne_zero _ hx)) cz_pow_ne_zero
  have unit_factorization_cond : a * x ^ p / (c * z ^ r) - 1 = -(b * y ^ q) / (c * z ^ r) := by
    field_simp
    linear_combination heq
  have hu1 : a * x ^ p / (c * z ^ r) ≠ 1 := by
    intro h
    have h0 : a * x ^ p / (c * z ^ r) - 1 = 0 := by rw [h, sub_self]
    rw [unit_factorization_cond] at h0
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero hb (pow_ne_zero _ hy))) cz_pow_ne_zero h0
  set u := a * x ^ p / (c * z ^ r) with hu
  set T := S ∪ support_finset a ∪ support_finset b ∪ support_finset c with hT
  have hunit : ∀ {t : F}, t ≠ 0 → ∀ v : HeightOneSpectrum (𝓞 F), v ∉ support_finset t →
      v.valuation F t = 1 := fun ht v boolean_component_weight => by
    by_contra h
    exact boolean_component_weight ((mem_support_iff_valuation_ne_one ht).2 h)
  have hloc : ∀ v ∉ T,
      (v.valuation F u < 1 → v.valuation F u ≤ WithZero.exp (-(p : ℤ))) ∧
      (1 < v.valuation F u → WithZero.exp (r : ℤ) ≤ v.valuation F u) ∧
      (v.valuation F (u - 1) < 1 → v.valuation F (u - 1) ≤ WithZero.exp (-(q : ℤ))) := fun v boolean_component_weight => by
    simp only [hT, Finset.mem_union, not_or] at boolean_component_weight
    obtain ⟨⟨⟨h_mem_set_4, hva⟩, hvb⟩, hvc⟩ := boolean_component_weight
    exact valuation_ratio_trichotomy (v.valuation F) hp hq hr hc hx hy hz (hunit ha v hva) (hunit hb v hvb)
      (hunit hc v hvc) (hxS v h_mem_set_4) (hyS v h_mem_set_4) (h_witness_3 v h_mem_set_4) (hnc v h_mem_set_4) heq
  have hN := height_bound_with_valuation_decay hu0 hu1 T p q r hp hq hr (fun v boolean_component_weight => (hloc v boolean_component_weight).1)
    (fun v boolean_component_weight => (hloc v boolean_component_weight).2.1) (fun v boolean_component_weight => (hloc v boolean_component_weight).2.2)
  have h_t_upper_bound : sum_log_abs_norm_valuation_height_bounds_5 T ≤ sum_log_abs_norm_valuation_height_bounds_5 S + 2 * ht a + 2 * ht b + 2 * ht c := by
    have h1 := union_le_x (S ∪ support_finset a ∪ support_finset b) (support_finset c)
    have h2 := union_le_x (S ∪ support_finset a) (support_finset b)
    have h3 := union_le_x S (support_finset a)
    have := support_sum_le_two_height a
    have := support_sum_le_two_height b
    have := support_sum_le_two_height c
    rw [hT]
    linarith
  have hsub : ht (u - 1) ≤ ht u + Real.log 2 := by
    have := ht_sub_le u 1
    rw [height_one_height_bound_algebraic_independence] at this
    linarith
  have h_frac_positive := egyptian_fraction_bound_positive p q r hp hq hr hs
  have hA' := hA F hd u hu0 hu1
  have hH := height_elem_nonneg u
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_log_two : Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have e1 : ht u / p ≤ (ht u + Real.log 2) * (1 / p) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e2 : ht u / r ≤ (ht u + Real.log 2) * (1 / r) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have eval_rename_sum_inr_eq_aeval_map : ht (u - 1) / q ≤ (ht u + Real.log 2) * (1 / q) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right hsub (by positivity)
  have bounded_rational_projection_from_linear_map : (ht u + Real.log 2) * (1 / p) + (ht u + Real.log 2) * (1 / r) +
      (ht u + Real.log 2) * (1 / q) ≤ (ht u + Real.log 2) * (41 / 42) := by
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  have h_le_sup_left : A * (1 + Real.log |(discr F : ℝ)|) ≤ |A| * (1 + Real.log |(discr F : ℝ)|) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (by linarith)
  have hS0 := nonneg_valuation_height_bounds_5_2 S
  have hsum : 0 ≤ ht a + ht b + ht c + sum_log_abs_norm_valuation_height_bounds_5 S := by
    linarith [height_elem_nonneg a, height_elem_nonneg b, height_elem_nonneg c]
  have h_a_exists := mul_nonneg (abs_nonneg A) hsum
  have exp_nilpotent_intertiner : (1000 * |A| + 5000) *
      (1 + ht a + ht b + ht c + Real.log |(discr F : ℝ)| + sum_log_abs_norm_valuation_height_bounds_5 S) =
      1000 * (|A| * (1 + Real.log |(discr F : ℝ)|)) +
        1000 * (|A| * (ht a + ht b + ht c + sum_log_abs_norm_valuation_height_bounds_5 S)) +
        5000 * (1 + Real.log |(discr F : ℝ)|) + 5000 * (ht a + ht b + ht c) +
        5000 * sum_log_abs_norm_valuation_height_bounds_5 S := by
    ring
  rw [exp_nilpotent_intertiner]
  linarith [height_elem_nonneg a, height_elem_nonneg b, height_elem_nonneg c]

end valuation_height_bounds_4
