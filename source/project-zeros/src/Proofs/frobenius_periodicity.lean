module

public import Proofs.spectral_approximation_main

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.frobenius_main_inequality_height_bounds
open additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem frobenius_power_embedding_identity (E : main_structure_spectral_character_approximation L) (k : ℕ) (a : 𝓞 L) :
    E.p.1.ι ((E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ k) • a) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, ih, E.frob, ← pow_mul, ← pow_succ']

theorem frobenius_periodicity_of_powers (E : main_structure_spectral_character_approximation L) {f : ℕ} (hf : E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ f = 1) (hf1 : 1 ≤ f) (a : 𝓞 L)
    {e₁ e₂ : ℕ} (h : (f : ℤ) ∣ (e₂ : ℤ) - e₁) :
    E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ e₁) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ e₂) := by
  have key : ∀ n e : ℕ, E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ (e + f * n)) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ e) := by
    intro n e
    have h1 : (E.p.1.P : ℕ) ^ (e + f * n) = (E.p.1.P : ℕ) ^ (f * n) * (E.p.1.P : ℕ) ^ e := by
      rw [pow_add, mul_comm]
    rw [h1, pow_mul (E.p.1.ι a), ← frobenius_power_embedding_identity, pow_mul E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms, hf, one_pow, one_smul]
  obtain ⟨t, ht⟩ := h
  have h_finrank_nonneg : (0 : ℤ) < f := by exact_mod_cast hf1
  rcases le_total e₁ e₂ with hle | hle
  · have alternative_bound_from_bundle_holds : 0 ≤ t := by nlinarith
    have he : e₂ = e₁ + f *     t.toNat := by
      zify; rw [Int.toNat_of_nonneg alternative_bound_from_bundle_holds]; linarith
    rw [he, key]
  · have alternative_bound_from_bundle_holds : 0 ≤ -t := by nlinarith
    have he : e₁ = e₂ + f * (-t).toNat := by
      zify; rw [Int.toNat_of_nonneg alternative_bound_from_bundle_holds]; linarith
    rw [he, key]

theorem floor_log_exp_unique (E : main_structure_spectral_character_approximation L) {f : ℕ} (hf : E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ f = 1) (τ : L ≃ₐ[ℚ] L) (c j j' : ℕ)
    (hj : j < E.alg_closure_zmod_p_unitary_approximation_setup) (hj' : j' < E.alg_closure_zmod_p_unitary_approximation_setup) (h : ((f * E.m₁ : ℕ) : ℤ) ∣ (j : ℤ) - j' - c * E.m₁) :
    E.galois_action_shift (τ, j) = E.galois_action_shift (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ c * τ, j') := by
  obtain ⟨t, ht⟩ := h
  push_cast at ht
  have hm := E.m_one_ge_one
  have h1 := Nat.div_add_mod (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j) E.m₁
  have h2 := Nat.div_add_mod (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') E.m₁
  have r1 := Nat.mod_lt (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j) (by omega : 0 < E.m₁)
  have r2 := Nat.mod_lt (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') (by omega : 0 < E.m₁)
  have e1 : ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j : ℕ) : ℤ) = (E.alg_closure_zmod_p_unitary_approximation_setup : ℤ) - 1 - j := by omega
  have e2 : ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j' : ℕ) : ℤ) = (E.alg_closure_zmod_p_unitary_approximation_setup : ℤ) - 1 - j' := by omega
  unfold main_structure_spectral_character_approximation.galois_action_shift
  simp only [Prod.mk.injEq]
  generalize (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j) / E.m₁ = k₁ at h1 ⊢
  generalize (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') / E.m₁ = k₂ at h2 ⊢
  generalize (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j) % E.m₁ = s₁ at h1 r1
  generalize (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - j') % E.m₁ = s₂ at h2 r2
  have hA1 : (E.m₁ : ℤ) * k₁ + s₁ = (E.alg_closure_zmod_p_unitary_approximation_setup : ℤ) - 1 - j := by rw [← e1, ← h1]; push_cast; ring
  have hA2 : (E.m₁ : ℤ) * k₂ + s₂ = (E.alg_closure_zmod_p_unitary_approximation_setup : ℤ) - 1 - j' := by rw [← e2, ← h2]; push_cast; ring
  have hs : (s₁ : ℤ) = s₂ := by
    have hd : (E.m₁ : ℤ) ∣ (s₁ : ℤ) - s₂ :=
      ⟨(k₂ : ℤ) - k₁ - c - f * t, by linear_combination hA1 - hA2 - ht⟩
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  have hk : (k₂ : ℤ) - k₁ = c + f * t := by
    have h0 : (E.m₁ : ℤ) * ((k₂ : ℤ) - k₁ - c - f * t) = 0 := by
      linear_combination hA2 - hA1 + ht + hs
    rcases mul_eq_zero.1 h0 with h0 | h0
    · omega
    · linarith
  constructor
  · rw [← mul_assoc]
    congr 1
    have e : ∀ k : ℕ, E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ k = E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ (-(k : ℤ)) := fun k => by rw [zpow_neg, zpow_natCast, inv_pow]
    rw [e, e, ← zpow_natCast E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms c, ← zpow_add, zpow_eq_zpow_iff_modEq]
    refine Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 (orderOf_dvd_of_pow_eq_one hf)) ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-t, by linear_combination (-1 : ℤ) * hk⟩
  · zify
    linear_combination hA1 - hA2 - hs

theorem monotonicity_of_F_sequence (E : main_structure_spectral_character_approximation L) {m r : ℕ} {F : ℕ → quotient_valid_sections L} (hC : E.bounded_increment_path m r F) (σ : L ≃ₐ[ℚ] L)
    (j a b : ℕ) (hab : a ≤ b) (hb : b ≤ r) : F a σ j ≤ F b σ j := by
  classical
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    obtain ⟨τ, i, -, reduce_polynomial_identity_to_S⟩ := hC.2.1 n (by omega)
    refine le_trans (ih (by omega)) ?_
    rw [reduce_polynomial_identity_to_S]
    by_cases hσ : σ = τ
    · subst hσ
      rw [Function.update_self]
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hji]
    · rw [Function.update_of_ne hσ]

end spectral_character_approximation.main_structure_spectral_character_approximation.frobenius_main_inequality_height_bounds

end
