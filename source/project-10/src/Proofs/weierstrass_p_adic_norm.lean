module
public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma c4_of_constructed_curve (A B : ℤ) : (weierstrass_curve_from_int A B).c₄ = -48 * A := by
  simp [weierstrass_curve_from_int, c₄, b₂, b₄]
  ring

private lemma c6_of_constructed_curve (A B : ℤ) : (weierstrass_curve_from_int A B).c₆ = -864 * B := by
  simp [weierstrass_curve_from_int, c₆, b₂, b₄, b₆]
  ring

private lemma discriminant_of_standard_form (A B : ℤ) : (weierstrass_curve_from_int A B).Δ = -16 * elliptic_curve_discriminant A B := by
  simp [weierstrass_curve_from_int, elliptic_curve_discriminant, Δ, b₂, b₄, b₆, b₈]
  ring

private lemma p_adic_norm_powers (hp : 5 ≤ p) (a b : ℕ) :
    ‖((2 ^ a * 3 ^ b : ℕ) : ℚ_[p])‖ = 1 := by
  rw [Padic.norm_natCast_eq_one_iff]
  exact .mul_right (.pow_right _ ((Nat.coprime_primes Fact.out Nat.prime_two).2 (by omega)))
    (.pow_right _ ((Nat.coprime_primes Fact.out Nat.prime_three).2 (by omega)))

private lemma norm_lt_one_le_inv_p {x : ℚ_[p]} (hx : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ)⁻¹ := by
  simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one x (-1)).2 (by simpa using hx)

private lemma p_pow_dvd_of_norm_bound {x : ℤ_[p]} {n : ℕ} (hx : ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n) :
    (p : ℤ_[p]) ^ n ∣ x := by
  rwa [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg,
    zpow_natCast, ← inv_pow]

private lemma int_p_pow_dvd_of_norm_bound {k : ℤ} {n : ℕ} (hk : ‖(k : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n) :
    (p : ℤ) ^ n ∣ k := by
  rwa [← Padic.norm_int_le_pow_iff_dvd, zpow_neg, zpow_natCast, ← inv_pow]

private lemma weierstrass_coefficients_existence {A B : ℤ} {W : WeierstrassCurve ℤ_[p]}
    (hW : isomorphic_over_q_p W ((weierstrass_curve_from_int A B).baseChange ℚ_[p])) :
    ∃ u : ℚ_[p], u ≠ 0 ∧ (W.c₄ : ℚ_[p]) = u ^ 4 * (-48 * A) ∧
      (W.c₆ : ℚ_[p]) = u ^ 6 * (-864 * B) ∧ (W.Δ : ℚ_[p]) = u ^ 12 * (-16 * elliptic_curve_discriminant A B) := by
  obtain ⟨C, hC⟩ := hW
  refine ⟨_, (C.u⁻¹).ne_zero, ?_, ?_, ?_⟩
  · have h := congrArg c₄ hC
    rw [variableChange_c₄, baseChange, baseChange, map_c₄, map_c₄, c4_of_constructed_curve] at h
    simpa using h.symm
  · have h := congrArg c₆ hC
    rw [variableChange_c₆, baseChange, baseChange, map_c₆, map_c₆, c6_of_constructed_curve] at h
    simpa using h.symm
  · have h := congrArg Δ hC
    rw [variableChange_Δ, baseChange, baseChange, map_Δ, map_Δ, discriminant_of_standard_form] at h
    simpa using h.symm

private lemma valuation_plus_kappa_eq_delta_valuation (intro_param_2 : valuation_cases_for_kappa) (hp : 5 ≤ p) {A B : ℤ}
    (h_main_bound_2 : not_highly_divisible p A B) (hD : elliptic_curve_discriminant A B ≠ 0) {W : WeierstrassCurve ℤ_[p]}
    {κ : kodaira_type} (hW : isomorphic_over_q_p W ((weierstrass_curve_from_int A B).baseChange ℚ_[p]))
    (hκ : kodaira_type_classification W κ) : correction_exponent_weierstrass_curve_modular_arithmetic p A B + κ.kodaira_type_to_nat = W.Δ.valuation + 1 := by
  obtain ⟨u, hu, hc₄, c6_ne_zero, hΔ⟩ := weierstrass_coefficients_existence hW
  have h_aeval_witt_jacobian : W.Δ ≠ 0 := fun h ↦ by simp [h, hu, hD] at hΔ
  have dual_pair_bound : ‖(48 : ℚ_[p])‖ = 1 := by simpa using p_adic_norm_powers hp 4 1
  have h_norm_eight_sixty_four : ‖(864 : ℚ_[p])‖ = 1 := by simpa using p_adic_norm_powers hp 5 3
  have norm_sixteen : ‖(16 : ℚ_[p])‖ = 1 := by simpa using p_adic_norm_powers hp 4 0
  have c4_norm_eq : ‖(W.c₄ : ℚ_[p])‖ = ‖u‖ ^ 4 * ‖(A : ℚ_[p])‖ := by simp [hc₄, dual_pair_bound]
  have h_norm_c6 : ‖(W.c₆ : ℚ_[p])‖ = ‖u‖ ^ 6 * ‖(B : ℚ_[p])‖ := by simp [c6_ne_zero, h_norm_eight_sixty_four]
  have h_bound_sq : ‖(W.Δ : ℚ_[p])‖ = ‖u‖ ^ 12 * ‖(elliptic_curve_discriminant A B : ℚ_[p])‖ := by simp [hΔ, norm_sixteen]
  obtain ⟨-, h₀, h₁, h₂⟩ := intro_param_2 p hp W κ h_aeval_witt_jacobian hκ
  rcases lt_trichotomy ‖u‖ 1 with hlt | heq | hgt
  · have hu' := norm_lt_one_le_inv_p hlt
    refine absurd ⟨p_pow_dvd_of_norm_bound ?_, p_pow_dvd_of_norm_bound ?_⟩ (intro_param_2 p hp W κ h_aeval_witt_jacobian hκ).1
    · rw [c4_norm_eq]
      exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one A)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' 4)
    · rw [h_bound_sq]
      exact (mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' 12)
  · have h_aeval_eq_eval_2 : (p : ℤ_[p]) ∣ W.Δ ↔ (p : ℤ) ∣ elliptic_curve_discriminant A B := by
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, h_bound_sq, heq, one_pow, one_mul,
        Padic.norm_intCast_lt_one_iff]
    have h_dvd_equiv : (p : ℤ_[p]) ∣ W.c₄ ↔ (p : ℤ) ∣ A := by
      rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_def, c4_norm_eq, heq, one_pow, one_mul,
        Padic.norm_intCast_lt_one_iff]
    have h₅ : ¬ p < 5 := by omega
    simp only [correction_exponent_weierstrass_curve_modular_arithmetic, h₅, ↓reduceIte]
    split_ifs with h_prime_2 lt_max_right
    · exact h₂ (h_aeval_eq_eval_2.2 h_prime_2) (h_dvd_equiv.2 lt_max_right)
    · exact h₁ (h_aeval_eq_eval_2.2 h_prime_2) (mt h_dvd_equiv.1 lt_max_right)
    · exact (zero_add _).trans (h₀ (mt h_aeval_eq_eval_2.1 h_prime_2))
  · have hu' : ‖u⁻¹‖ ≤ (p : ℝ)⁻¹ :=
      norm_lt_one_le_inv_p (by simpa using inv_lt_one_of_one_lt₀ hgt)
    have hbound {x : ℚ_[p]} {y : ℤ} {n : ℕ} (hx : ‖x‖ ≤ 1) (h : ‖x‖ = ‖u‖ ^ n * ‖(y : ℚ_[p])‖) :
        ‖(y : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ n := by
      have : ‖(y : ℚ_[p])‖ = ‖u⁻¹‖ ^ n * ‖x‖ := by
        rw [h, norm_inv, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero _ (norm_ne_zero_iff.2 hu))]
      rw [this]
      exact (mul_le_of_le_one_right (by positivity) hx).trans
        (pow_le_pow_left₀ (norm_nonneg _) hu' n)
    exact (h_main_bound_2 ⟨int_p_pow_dvd_of_norm_bound (hbound (PadicInt.norm_le_one W.c₄) c4_norm_eq),
      int_p_pow_dvd_of_norm_bound (hbound (PadicInt.norm_le_one W.c₆) h_norm_c6)⟩).elim

theorem conductor_implication_chain_holds : conductor_implication_chain_proposition := by
  intro h_intro_var_31 intro_param_2 p hp p_ge_five A B h_main_bound_2 hD
  have : Fact p.Prime := ⟨hp⟩
  have key {W : WeierstrassCurve ℤ_[p]} {κ : kodaira_type} :=
    valuation_plus_kappa_eq_delta_valuation (W := W) (κ := κ) intro_param_2 p_ge_five h_main_bound_2 hD
  have hE : ((weierstrass_curve_from_int A B).baseChange ℚ_[p]).Δ ≠ 0 := by
    rw [baseChange, map_Δ, discriminant_of_standard_form]
    simpa using hD
  obtain ⟨W, κ, hW, hκ⟩ := h_intro_var_31 p _ hE
  have hmem : correction_exponent_weierstrass_curve_modular_arithmetic p A B ∈ conductor_candidate_set ((weierstrass_curve_from_int A B).baseChange ℚ_[p]) :=
    ⟨W, κ, hW, hκ, key hW hκ⟩
  obtain ⟨W', κ', hW', hκ', hf⟩ := Nat.sInf_mem ⟨_, hmem⟩
  simp only [local_conductor_of_pair, hp, ↓reduceDIte]
  exact Nat.add_right_cancel (hf.trans (key hW' hκ').symm)

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
