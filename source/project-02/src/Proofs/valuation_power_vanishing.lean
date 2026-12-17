import Proofs.valuation_bound_implication_chain

namespace bounded_height_framework.valuation_bound_main_theorem.valuation_power_nonvanishing

variable {F : Type} [Field F] (O : ValuationSubring F) {T : F}

theorem valuation_nth_power_eq_implies_zero {n : ℕ} (hn : n ≠ 0) {c : O.ValueGroup}
    (hc : ∀ w : F, O.valuation w ^ n ≠ c)
    {p q : F} (h : O.valuation p ^ n = c * O.valuation q ^ n) : p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq
    simp [hn] at h
    exact ⟨h, rfl⟩
  · refine absurd ?_ (hc (p / q))
    have hq' : O.valuation q ^ n ≠ 0 := pow_ne_zero n ((Valuation.ne_zero_iff _).mpr hq)
    apply mul_right_cancel₀ hq'
    have key : (p / q) ^ n * q ^ n = p ^ n := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n hq)]
    have := congrArg O.valuation key
    simp only [map_mul, map_pow] at this
    rw [this, h]

theorem valuation_square_ne_val_T (analytic_approx : O.valuation T < 1)
    (H : ∀ ξ, O.valuation ξ < 1 → O.valuation ξ ^ 2 < O.valuation T) (w : F) :
    O.valuation w ^ 2 ≠ O.valuation T := by
  intro h
  have hw : O.valuation w < 1 := by
    by_contra hw
    have h1 : O.valuation w ^ 2 < 1 := by rw [h]; exact analytic_approx
    exact absurd h1 (not_lt.mpr (one_le_pow₀ (not_lt.mp hw)))
  exact (H w hw).ne h

theorem valuation_cube_ne_val_T (analytic_approx : O.valuation T < 1)
    (H : ∀ ξ, O.valuation ξ < 1 → O.valuation ξ ^ 2 < O.valuation T) (w : F) :
    O.valuation w ^ 3 ≠ O.valuation T := by
  intro h
  have hw : O.valuation w < 1 := by
    by_contra hw
    have h1 : O.valuation w ^ 3 < 1 := by rw [h]; exact analytic_approx
    exact absurd h1 (not_lt.mpr (one_le_pow₀ (not_lt.mp hw)))
  have h2 := H w hw
  rw [← h, show O.valuation w ^ 3 = O.valuation w ^ 2 * O.valuation w from pow_succ _ _] at h2
  exact absurd (mul_le_of_le_one_right' hw.le) (not_le.mpr h2)

theorem valuation_cube_ne_val_T_sq (hT : T ≠ 0) (analytic_approx : O.valuation T < 1)
    (H : ∀ ξ, O.valuation ξ < 1 → O.valuation ξ ^ 2 < O.valuation T) (w : F) :
    O.valuation w ^ 3 ≠ O.valuation T ^ 2 := by
  intro h
  have hw : w ≠ 0 := by
    rintro rfl
    simp at h
    exact pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr hT) h.symm
  apply valuation_cube_ne_val_T O analytic_approx H (T / w)
  have key : (T / w) ^ 3 * w ^ 3 = T * T ^ 2 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero 3 hw)]
    ring
  have := congrArg O.valuation key
  simp only [map_mul, map_pow] at this
  rw [← h] at this
  exact mul_right_cancel₀ (pow_ne_zero 3 ((Valuation.ne_zero_iff _).mpr hw)) this

theorem pairwise_val_eq_implies_all_zero {p q r : F} (hpq : O.valuation p = O.valuation q → p = 0 ∧ q = 0)
    (hqr : O.valuation q = O.valuation r → q = 0 ∧ r = 0)
    (hpr : O.valuation p = O.valuation r → p = 0 ∧ r = 0) (h : p + q + r = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  have hs : O.valuation (p + q) = O.valuation r := by
    rw [show p + q = -r by linear_combination h, Valuation.map_neg]
  have hmax : O.valuation (p + q) = max (O.valuation p) (O.valuation q) := by
    by_cases frame_derivative_formula : O.valuation p = O.valuation q
    · obtain ⟨rfl, rfl⟩ := hpq frame_derivative_formula
      simp
    · exact Valuation.map_add_of_distinct_val _ frame_derivative_formula
  rcases max_choice (O.valuation p) (O.valuation q) with hm | hm
  · obtain ⟨hp, hr⟩ := hpr (by rw [← hm, ← hmax, hs])
    exact ⟨hp, by linear_combination h - hp - hr, hr⟩
  · obtain ⟨hq, hr⟩ := hqr (by rw [← hm, ← hmax, hs])
    exact ⟨by linear_combination h - hq - hr, hq, hr⟩

theorem valuation_sum_squares_max_formula (hsq : ∀ w : F, O.valuation w ^ 2 ≠ O.valuation T) {u v c : F}
    (hc : O.valuation c = 1) (huv : u ≠ 0 ∨ v ≠ 0) :
    O.valuation (u ^ 2 + c * T * v ^ 2) =
      max (O.valuation u ^ 2) (O.valuation T * O.valuation v ^ 2) := by
  have kernel_nonzero : O.valuation (u ^ 2) ≠ O.valuation (c * T * v ^ 2) := by
    simp only [map_mul, map_pow, hc, one_mul]
    intro h
    obtain ⟨hu, frame_derivative_formula⟩ := valuation_nth_power_eq_implies_zero O two_ne_zero hsq h
    exact huv.elim (· hu) (· frame_derivative_formula)
  rw [Valuation.map_add_of_distinct_val _ kernel_nonzero]
  simp only [map_mul, map_pow, hc, one_mul]

end bounded_height_framework.valuation_bound_main_theorem.valuation_power_nonvanishing

namespace bounded_height_framework.valuation_bound_main_theorem

open valuation_power_nonvanishing in
theorem valuation_bound_sextic_main : valuation_bound_property_valuation_bound_main_theorem := by
  intro F _ O t u v x y z reduction_coordinate_height_dichotomy huv hxyz heq analytic_approx
  obtain ⟨T, ht_def⟩ : ∃ T : F, T = t ^ 6 - 1 := ⟨_, rfl⟩
  rw [← ht_def] at analytic_approx ⊢
  by_cases hT : T = 0
  · exact ⟨0, by simp, by simp [hT]⟩
  by_contra hcon
  push Not at hcon
  have h2 : O.valuation 2 ≤ 1 := by
    have := O.valuation.map_add 1 1
    rwa [one_add_one_eq_two, map_one, max_self] at this
  have h3 : O.valuation 3 ≤ 1 := by
    have := O.valuation.map_add 2 1
    rwa [map_one, max_eq_right h2, show (2 : F) + 1 = 3 by norm_num] at this
  have h23 : O.valuation 2 * O.valuation 3 = 1 := by
    rw [← map_mul, show (2 : F) * 3 = 6 by norm_num, reduction_coordinate_height_dichotomy]
  have hV2 : O.valuation 2 = 1 :=
    le_antisymm h2 (h23 ▸ mul_le_of_le_one_right' h3)
  have hV3 : O.valuation 3 = 1 :=
    le_antisymm h3 (h23 ▸ mul_le_of_le_one_left' h2)
  have hsq := valuation_square_ne_val_T O analytic_approx hcon
  have h_poly_ineq := valuation_cube_ne_val_T O analytic_approx hcon
  have h_cube_le := valuation_cube_ne_val_T_sq O hT analytic_approx hcon
  obtain ⟨a, a_norm_sq⟩ : ∃ a, a = max (O.valuation u ^ 2) (O.valuation T * O.valuation v ^ 2) :=
    ⟨_, rfl⟩
  have ha : a ≠ 0 := by
    rcases huv with hu | frame_derivative_formula
    · rw [a_norm_sq]
      exact ((zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr hu))).trans_le
        (le_max_left _ _)).ne'
    · rw [a_norm_sq]
      exact ((zero_lt_iff.mpr (mul_ne_zero ((Valuation.ne_zero_iff _).mpr hT)
        (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr frame_derivative_formula)))).trans_le (le_max_right _ _)).ne'
  have e : denominator_2 t u v x y z = (u ^ 2 + 1 * T * v ^ 2) * x ^ 3 + T * (u ^ 2 + 2 * T * v ^ 2) * y ^ 3 +
      T ^ 2 * (u ^ 2 + 3 * T * v ^ 2) * z ^ 3 := by
    rw [ht_def]
    unfold denominator_2
    ring
  have hP1 : O.valuation ((u ^ 2 + 1 * T * v ^ 2) * x ^ 3) = a * O.valuation x ^ 3 := by
    rw [map_mul, valuation_sum_squares_max_formula O hsq (map_one _) huv, map_pow, ← a_norm_sq]
  have hP2 : O.valuation (T * (u ^ 2 + 2 * T * v ^ 2) * y ^ 3) =
      a * (O.valuation T * O.valuation y ^ 3) := by
    rw [map_mul, map_mul, valuation_sum_squares_max_formula O hsq hV2 huv, map_pow, ← a_norm_sq]
    ac_rfl
  have h_theta : O.valuation (T ^ 2 * (u ^ 2 + 3 * T * v ^ 2) * z ^ 3) =
      a * (O.valuation T * (O.valuation T * O.valuation z ^ 3)) := by
    rw [map_mul, map_mul, valuation_sum_squares_max_formula O hsq hV3 huv, map_pow, map_pow, ← a_norm_sq, sq]
    ac_rfl
  have mem_v : O.valuation T ≠ 0 := (Valuation.ne_zero_iff _).mpr hT
  have hpq : O.valuation ((u ^ 2 + 1 * T * v ^ 2) * x ^ 3) =
      O.valuation (T * (u ^ 2 + 2 * T * v ^ 2) * y ^ 3) →
      (u ^ 2 + 1 * T * v ^ 2) * x ^ 3 = 0 ∧ T * (u ^ 2 + 2 * T * v ^ 2) * y ^ 3 = 0 := by
    intro h
    rw [hP1, hP2] at h
    obtain ⟨hx, hy⟩ := valuation_nth_power_eq_implies_zero O three_ne_zero h_poly_ineq (mul_left_cancel₀ ha h)
    simp [hx, hy]
  have hqr : O.valuation (T * (u ^ 2 + 2 * T * v ^ 2) * y ^ 3) =
      O.valuation (T ^ 2 * (u ^ 2 + 3 * T * v ^ 2) * z ^ 3) →
      T * (u ^ 2 + 2 * T * v ^ 2) * y ^ 3 = 0 ∧ T ^ 2 * (u ^ 2 + 3 * T * v ^ 2) * z ^ 3 = 0 := by
    intro h
    rw [hP2, h_theta] at h
    obtain ⟨hy, hz⟩ :=
      valuation_nth_power_eq_implies_zero O three_ne_zero h_poly_ineq (mul_left_cancel₀ mem_v (mul_left_cancel₀ ha h))
    simp [hy, hz]
  have hpr : O.valuation ((u ^ 2 + 1 * T * v ^ 2) * x ^ 3) =
      O.valuation (T ^ 2 * (u ^ 2 + 3 * T * v ^ 2) * z ^ 3) →
      (u ^ 2 + 1 * T * v ^ 2) * x ^ 3 = 0 ∧ T ^ 2 * (u ^ 2 + 3 * T * v ^ 2) * z ^ 3 = 0 := by
    intro h
    rw [hP1, h_theta] at h
    obtain ⟨hx, hz⟩ := valuation_nth_power_eq_implies_zero O three_ne_zero h_cube_le
      ((mul_left_cancel₀ ha h).trans (by rw [sq, mul_assoc]))
    simp [hx, hz]
  obtain ⟨h1, h2', h_g3_fixed⟩ := pairwise_val_eq_implies_all_zero O hpq hqr hpr (e ▸ heq)
  have hx : x = 0 := by
    have := congrArg O.valuation h1
    rw [hP1, map_zero] at this
    simpa [ha] using this
  have hy : y = 0 := by
    have := congrArg O.valuation h2'
    rw [hP2, map_zero] at this
    simpa [ha, hT] using this
  have hz : z = 0 := by
    have := congrArg O.valuation h_g3_fixed
    rw [h_theta, map_zero] at this
    simpa [ha, hT] using this
  rcases hxyz with h | h | h
  · exact h hx
  · exact h hy
  · exact h hz

end bounded_height_framework.valuation_bound_main_theorem
