module

public import Proofs.torsion_descent_height

@[expose] public section

namespace valuation_height_bounds_4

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

theorem rational_height_bound_implication_valuation_height_bounds_5_2 : rational_height_bound_implication_valuation_height_bounds_5_3 := by
  intro hP hR hG
  obtain ⟨algebraic_height_bounds_3, hCs⟩ := hR
  obtain ⟨C, hC⟩ := hG (1 / 2) (by norm_num)
  refine ⟨⌈exp (2 * log (max C 1) + 14 * algebraic_height_bounds_3)⌉₊ + 1,
    fun W p hΔ hcop hN hp h_extra_31 ↦ ?_⟩
  by_contra h_det_norm_lower_bound
  have base_change_delta_ne : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have degree_bound_eq_2 := hCs ℚ (W.baseChange ℚ) p base_change_delta_ne hp (by omega) h_det_norm_lower_bound
  obtain ⟨delta_bound_hypothesis, h_approx_bound_10⟩ := hP (W.c₄ ^ 3) W.Δ hΔ hcop.symm.pow_left
  rw [← j_invariant_formula_diophantine_approximation_and_torsion] at delta_bound_hypothesis h_approx_bound_10
  rw [← coprime_curve_height_equals_disc_abs hcop] at delta_bound_hypothesis
  have h_intro_56 := hC W hΔ (coprime_curve_has_minimal_discriminant W hcop)
  set N := curve_radical_bound W
  set j := j_invariant_variant (W.baseChange ℚ)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_pos _).trans_le hN
  have hj0 : 0 ≤ ht j := by unfold ht; positivity
  have h_nonneg_2 : 2 / ((p : ℝ) + 1) ≤ 1 / 7 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (13 : ℝ) ≤ p := by exact_mod_cast h_extra_31
    linarith
  have m_pos_x : (0 : ℝ) < ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) := by
    have : 0 < |W.Δ| := abs_pos.mpr hΔ
    exact_mod_cast this.trans_le (le_max_right _ _)
  have hM : ((max |W.c₄ ^ 3| |W.Δ| : ℤ) : ℝ) ≤ max C 1 * (N : ℝ) ^ (6 + 1 / 2 : ℝ) := by
    refine le_trans ?_ (h_intro_56.trans (by gcongr; exact le_max_left _ _))
    rw [abs_pow]
    exact_mod_cast max_le_max_right _ (le_max_left _ _)
  have h_log_nonneg_2 := log_le_log m_pos_x hM
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity)] at h_log_nonneg_2
  have hB : log N ≤ 2 * log (max C 1) + 14 * algebraic_height_bounds_3 := by
    linarith [mul_le_mul_of_nonneg_right h_nonneg_2 hj0]
  have hlt : exp (2 * log (max C 1) + 14 * algebraic_height_bounds_3) < N := by
    refine (Nat.le_ceil _).trans_lt ?_
    exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hN
  exact (lt_log_iff_exp_lt (by positivity)).mpr hlt |>.not_ge hB

end valuation_height_bounds_4
