module

public import Proofs.torsion_height_diophantine

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open diophantine_approximation_height_bounds Real WeierstrassCurve

private lemma rational_from_coprime_integers {q : ℚ} {a b m n : ℤ} (hab : IsCoprime a b)
    (hm : q * a = m) (hn : q * b = n) : ∃ k : ℤ, q = k := by
  obtain ⟨x, y, h⟩ := hab
  refine ⟨x * m + y * n, ?_⟩
  have h' : (x : ℚ) * a + y * b = 1 := by exact_mod_cast h
  push_cast
  rw [← hm, ← hn]
  linear_combination -q * h'

private lemma coprime_curve_has_minimal_discriminant (W : WeierstrassCurve ℤ)
    (h : IsCoprime W.Δ W.c₄) : minimal_discriminant W := by
  intro C W' hW'
  have hΔ : ((W'.Δ : ℤ) : ℚ) = C.u⁻¹ ^ 12 * (W.Δ : ℚ) := by
    have := congrArg WeierstrassCurve.Δ hW'
    simpa [baseChange, map_Δ, variableChange_Δ] using this
  have hc : ((W'.c₄ ^ 3 : ℤ) : ℚ) = C.u⁻¹ ^ 12 * ((W.c₄ ^ 3 : ℤ) : ℚ) := by
    have := congrArg (fun V : WeierstrassCurve ℚ ↦ V.c₄ ^ 3) hW'
    simp only [baseChange, map_c₄, variableChange_c₄, algebraMap_int_eq, eq_intCast] at this
    push_cast
    rw [this, Units.val_inv_eq_inv_val]
    ring
  obtain ⟨k, hk⟩ := rational_from_coprime_integers (h.pow_right (n := 3)) hΔ.symm hc.symm
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    simp at hk
  have delta_scaled : W'.Δ = k * W.Δ := by
    rw [hk] at hΔ
    exact_mod_cast hΔ
  rw [delta_scaled, abs_mul]
  exact le_mul_of_one_le_left (abs_nonneg _) (Int.one_le_abs transition_matrix_existence)

private lemma coprime_curve_height_equals_disc_abs {W : WeierstrassCurve ℤ} (h : IsCoprime W.Δ W.c₄) :
    curve_radical_bound W = radical_diophantine_approximation_height_bounds W.Δ.natAbs := by
  unfold curve_radical_bound discriminant_radical_bound_valuation_height_bounds_5 radical_diophantine_approximation_height_bounds
  refine Finset.prod_congr rfl fun p hp ↦ ite_eq_right_iff.mpr fun hpc ↦ ?_
  have h_coeff_degree : (p : ℤ) ∣ W.Δ := Int.ofNat_dvd_left.mpr (Nat.dvd_of_mem_primeFactors hp)
  have hu := h.isUnit_of_dvd' h_coeff_degree hpc
  rw [Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast] at hu
  exact ((Nat.prime_of_mem_primeFactors hp).one_lt.ne' hu).elim

private lemma j_invariant_formula_diophantine_approximation_and_torsion (W : WeierstrassCurve ℤ) :
    j_invariant_variant (W.baseChange ℚ) = ((W.c₄ ^ 3 : ℤ) : ℚ) / (W.Δ : ℚ) := by
  simp [j_invariant_variant, baseChange, map_c₄, map_Δ]

private lemma log6_le_3log2 : log 6 ≤ 3 * log 2 := by
  calc log 6 ≤ log (2 ^ 3) := log_le_log (by norm_num) (by norm_num)
    _ = 3 * log 2 := by rw [log_pow]; norm_num

private lemma log_opaque_function_formula {k : ℕ} (hk : 1 ≤ k) :
    log (bound_2_pow_1800_times_k_pow_13 k : ℝ) = 1800 * log 2 + 13 * log k := by
  have transition_matrix_existence : (k : ℝ) ≠ 0 := by positivity
  rw [bound_2_pow_1800_times_k_pow_13, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity)
    (by positivity), log_pow, log_pow, Nat.cast_ofNat]
  norm_num

theorem approximation_implies_fermat_shift_diophantine_approximation_and_torsion_2 : approximation_implies_fermat_shift_diophantine_approximation_and_torsion_3 := by
  intro hP hR k hk hG W p hΔ hcop hN hp h_extra_31
  by_contra h_det_norm_lower_bound
  have base_change_delta_ne : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have degree_bound_eq_2 := hR ℚ (W.baseChange ℚ) p base_change_delta_ne hp (by omega) h_det_norm_lower_bound
  obtain ⟨delta_bound_hypothesis, h_approx_bound_10⟩ := hP (W.c₄ ^ 3) W.Δ hΔ hcop.symm.pow_left
  rw [← j_invariant_formula_diophantine_approximation_and_torsion] at delta_bound_hypothesis h_approx_bound_10
  rw [← coprime_curve_height_equals_disc_abs hcop] at delta_bound_hypothesis
  have h_intro_56 := hG W hΔ (coprime_curve_has_minimal_discriminant W hcop)
  set N := curve_radical_bound W
  set j := j_invariant_variant (W.baseChange ℚ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_pos _).trans_le hN
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hj0 : 0 ≤ ht j := by unfold ht; positivity
  have h_nonneg_2 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (13 : ℝ) ≤ p := by exact_mod_cast h_extra_31
    linarith
  have m_pos_x : (0 : ℝ) < ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) := by
    have : 0 < |W.Δ| := abs_pos.mpr hΔ
    exact_mod_cast this.trans_le (le_max_right _ _)
  have hM : ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) ≤
      6 ^ 12 * (k * (36 * (N : ℝ)) ^ (1 + 1 / 83 : ℝ)) ^ (6 / (1 - 5 * (1 / 83)) : ℝ) := by
    refine le_trans ?_ h_intro_56
    rw [abs_pow]
    exact_mod_cast max_le (le_max_of_le_left (le_max_left _ _))
      (le_max_of_le_right (le_mul_of_one_le_left (abs_nonneg _) (by norm_num)))
  have h_log_nonneg_2 := log_le_log m_pos_x hM
  rw [log_mul (by positivity) (by positivity), log_pow, log_rpow (by positivity),
    log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_mul (by norm_num) (by positivity)] at h_log_nonneg_2
  have h_radical_pos : log (36 : ℝ) = 2 * log 6 := by
    rw [show (36 : ℝ) = 6 ^ 2 by norm_num, log_pow]
    norm_num
  have exp_nilpotent_intertiner : (6 / (1 - 5 * (1 / 83)) : ℝ) = 83 / 13 := by norm_num
  rw [exp_nilpotent_intertiner, h_radical_pos] at h_log_nonneg_2
  have reduction_coordinate_height_dichotomy := log6_le_3log2
  have h_div_le_self : 0 ≤ log (6 : ℝ) := log_nonneg (by norm_num)
  have transition_matrix_existence : 0 ≤ log (k : ℝ) := log_nonneg from_membership
  have h2 := log_two_gt_d9
  have hB : log N ≤ 1800 * log 2 + 13 * log k := by
    simp only [constant_eighty, Nat.cast_ofNat] at degree_bound_eq_2
    linarith [mul_le_mul_of_nonneg_right h_nonneg_2 hj0]
  have hlt : (bound_2_pow_1800_times_k_pow_13 k : ℝ) < N := by exact_mod_cast Nat.lt_of_succ_le hN
  have := log_lt_log (Nat.cast_pos.mpr (by unfold bound_2_pow_1800_times_k_pow_13; positivity)) hlt
  rw [log_opaque_function_formula hk] at this
  exact this.not_ge hB

end valuation_height_bounds_4.diophantine_approximation_and_torsion
