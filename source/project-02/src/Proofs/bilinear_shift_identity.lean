import Proofs.height_defect_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame

open Module

namespace lift_to_QD

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]
  (Z : height_data_structure_scheme_height_bounds K W N)

lemma B_smul_left (r : ℚ) (D D' : N) : Z.B (r • D) D' = (r : ℝ) * Z.B D D' := by
  simp [Rat.smul_def]

lemma B_smul_right (r : ℚ) (D D' : N) : Z.B D (r • D') = (r : ℝ) * Z.B D D' := by
  simp [Rat.smul_def]

lemma B_half_shift_identity (morphism_evaluation_at_points : Z.entropy_admissibility) (Q l : Submodule K W) (hQ : finrank K Q = 2) (hl : l ≤ Q)
    (l_ne_one : finrank K l = 1) :
    2 * Z.B (Z.c l - (1 / 2 : ℚ) • Z.c Q) (Z.c l - (1 / 2 : ℚ) • Z.c Q) =
      Z.ch Q - Z.B (Z.c Q) (Z.c Q) / 2 := by
  have h1 := morphism_evaluation_at_points.step ⊥ l bot_le (by simp [rank_in_subset, l_ne_one])
  have h2 := morphism_evaluation_at_points.step l Q hl (by simp [rank_in_subset, l_ne_one, hQ]; norm_num)
  rw [morphism_evaluation_at_points.bot.1, morphism_evaluation_at_points.bot.2, sub_zero, sub_zero] at h1
  have hs := morphism_evaluation_at_points.symm (Z.c l) (Z.c Q)
  simp only [map_sub, LinearMap.sub_apply, B_smul_left, B_smul_right] at h2 ⊢
  push_cast
  linarith

lemma sum_index_identity (Q : Submodule K W) (m : ℕ) (hm : 0 < m) (l : Fin m → Submodule K W) :
    (m : ℚ)⁻¹ • ∑ i, Z.c (l i) - (1 / 2 : ℚ) • Z.c Q =
      ∑ i, (m : ℚ)⁻¹ • (Z.c (l i) - (1 / 2 : ℚ) • Z.c Q) := by
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast hm.ne')]
  simp

end lift_to_QD

theorem lift_to_QD : rank_two_boundedness_prop := by
  intro hI K W N _ _ _ _ _ Z morphism_evaluation_at_points Q a hQ
  obtain ⟨_, _, _, hsum⟩ := hI K W N Z morphism_evaluation_at_points
  have hh : 0 < Z.B Z.H Z.H := morphism_evaluation_at_points.q_cross_term.1
  set h := Z.B Z.H Z.H with h_sum_eq_14
  set T := Z.B Z.H (Z.c ⊤) - Z.B Z.H (Z.c Q) / 2 with hT
  set y := (Z.ch Q - Z.B (Z.c Q) (Z.c Q) / 2) / 2 with hy
  set s := Real.sqrt |h * y| with hs
  set R := 2 * |a| + 2 * max T 0 + s with hR
  clear_value R s y T h
  refine ⟨R ^ 2 / h + |T| + |a| + 1, by positivity, ?_⟩
  intro X hX h_continuous_on_6 m hm l hl E hE h_primcodable_2
  set Y : Fin m → N := fun i => Z.c (l i) - (1 / 2 : ℚ) • Z.c Q with h_y_def_4
  clear_value Y
  have h_le_y_prime : ∀ i, Z.B (Y i) (Y i) = y := fun i => by
    have := lift_to_QD.B_half_shift_identity Z morphism_evaluation_at_points Q (l i) hQ (hl i).1 (hl i).2
    simp only [h_y_def_4, hy]; linarith
  have h_third_component : ∀ i, Z.B Z.H (Y i) ≤ T := fun i => by
    have := morphism_evaluation_at_points.pos (l i)
    simp only [h_y_def_4, hT, map_sub, lift_to_QD.B_smul_right]; push_cast; linarith
  set D : Fin (m + 1) → N := Fin.cons X (fun i => (m : ℚ)⁻¹ • Y i) with hD
  clear_value D
  have h_one_le_pow_5 : E = ∑ j, D j := by
    rw [Fin.sum_univ_succ, hE, add_comm _ X, lift_to_QD.sum_index_identity Z Q m hm l]
    simp [hD, h_y_def_4]
  obtain ⟨t, t_def⟩ : ∃ t : ℝ, t = (((m : ℚ)⁻¹ : ℚ) : ℝ) := ⟨_, rfl⟩
  have height_of_finite_family_nonneg : 0 ≤ t := by rw [t_def]; positivity
  have htm : t * m = 1 := by
    rw [t_def]; push_cast; exact inv_mul_cancel₀ (by exact_mod_cast hm.ne')
  set S := ∑ i, Z.B Z.H (Y i) with h_s_def_3
  clear_value S
  have h_ring_hypothesis : Z.B Z.H E = Z.B Z.H X + t * S := by
    rw [h_one_le_pow_5, map_sum, Fin.sum_univ_succ]
    simp only [hD, Fin.cons_zero, Fin.cons_succ, lift_to_QD.B_smul_right, h_s_def_3, Finset.mul_sum, t_def]
  have nonneg_valuation : 0 ≤ Z.B Z.H E := (morphism_evaluation_at_points.effective_hilbert_nullstellensatz_char_zero_reduction_valuation E h_primcodable_2).2
  have h_analytic_at : |Z.B Z.H X| ≤ |a| := h_continuous_on_6.trans (le_abs_self a)
  have hST : S ≤ m * T := by
    calc S ≤ ∑ _i : Fin m, T := h_s_def_3 ▸ Finset.sum_le_sum fun i _ => h_third_component i
      _ = m * T := by simp
  set b : Fin (m + 1) → ℝ := Fin.cons |a| (fun i => t * (|Z.B Z.H (Y i)| + s)) with hb
  clear_value b
  have pfaffian_as_determinant_of_submatrix : s ^ 2 = |h * y| := hs ▸ Real.sq_sqrt (abs_nonneg _)
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have h_derivative_3 : ∀ j, 0 ≤ b j ∧ q Z (D j) ≤ b j ^ 2 := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [hb, hD, Fin.cons_zero, q]
      refine ⟨abs_nonneg _, ?_⟩
      have : Z.B Z.H X ^ 2 ≤ |a| ^ 2 := by
        rw [← sq_abs (Z.B Z.H X)]; exact pow_le_pow_left₀ (abs_nonneg _) h_analytic_at 2
      nlinarith
    · simp only [hb, hD, Fin.cons_succ, q, lift_to_QD.B_smul_left, lift_to_QD.B_smul_right, h_le_y_prime]
      rw [← t_def]
      refine ⟨by positivity, ?_⟩
      have h1 := neg_abs_le (h * y)
      have h2 : Z.B Z.H (Y i) ^ 2 = |Z.B Z.H (Y i)| ^ 2 := (sq_abs _).symm
      have h3 : 0 ≤ |Z.B Z.H (Y i)| * s := mul_nonneg (abs_nonneg _) hs0
      have h4 : t ^ 2 * (Z.B Z.H (Y i) ^ 2 - h * y) ≤ t ^ 2 * (|Z.B Z.H (Y i)| + s) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg t)
      nlinarith
  have hq := hsum (m + 1) D b h_derivative_3
  rw [← h_one_le_pow_5] at hq
  have h_sum_eq_3 : ∑ j, b j = |a| + t * (∑ i, |Z.B Z.H (Y i)|) + t * m * s := by
    rw [Fin.sum_univ_succ]
    simp [hb, ← Finset.mul_sum, Finset.sum_add_distrib]
    ring
  have habs : ∑ i, |Z.B Z.H (Y i)| ≤ 2 * max T 0 * m - S := by
    calc ∑ i, |Z.B Z.H (Y i)| ≤ ∑ i, (2 * max T 0 - Z.B Z.H (Y i)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := h_third_component i
          rcases abs_cases (Z.B Z.H (Y i)) with ⟨h5, reduction_coordinate_height_dichotomy⟩ | ⟨h5, reduction_coordinate_height_dichotomy⟩
          · rw [h5]; have := le_max_left T 0; linarith
          · rw [h5]; have := le_max_right T 0; linarith
      _ = 2 * max T 0 * m - S := by
          rw [Finset.sum_sub_distrib, h_s_def_3]; simp; ring
  have htS : -|a| ≤ t * S := by
    have := neg_abs_le (Z.B Z.H X)
    have := le_abs_self (Z.B Z.H X)
    linarith
  have corollary_Q : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => (h_derivative_3 j).1
  have h_ceil_bound_3 : ∑ j, b j ≤ R := by
    rw [h_sum_eq_3, htm, one_mul, hR]
    have := mul_le_mul_of_nonneg_left habs height_of_finite_family_nonneg
    have h7 : t * (2 * max T 0 * m - S) = 2 * max T 0 * (t * m) - t * S := by ring
    rw [htm] at h7
    linarith
  have h_q_exists_10 : q Z E ≤ R ^ 2 := hq.trans (pow_le_pow_left₀ corollary_Q h_ceil_bound_3 2)
  have h_idempotent : -(R ^ 2 / h) ≤ Z.B E E := by
    have key : -R ^ 2 ≤ h * Z.B E E := by
      simp only [q] at h_q_exists_10
      nlinarith [sq_nonneg (Z.B Z.H E)]
    rw [← neg_div, div_le_iff₀ hh]
    linarith
  have valuation_compat : 0 ≤ R ^ 2 / h := div_nonneg (sq_nonneg R) hh.le
  have last_component_5 : 0 ≤ |T| + |a| + 1 := by positivity
  refine ⟨by linarith only [h_idempotent, last_component_5], ?_⟩
  have h_ts_le_t : t * S ≤ T := by
    have := mul_le_mul_of_nonneg_left hST height_of_finite_family_nonneg
    have z_sub_x_ne_zero : t * (m * T) = (t * m) * T := by ring
    rw [z_sub_x_ne_zero, htm, one_mul] at this; exact this
  rw [h_ring_hypothesis]
  linarith only [le_abs_self T, h_analytic_at, le_abs_self (Z.B Z.H X), h_ts_le_t, valuation_compat]

end bounded_height_framework.scheme_height_bounds.solution_data_main_conjecture_and_valuation_frame
