module
public import Proofs.weierstrass_discriminant_arithmetic

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

private lemma congruence_preserves_divisibility {p m n : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ m])
    (hn : n ≤ m) : (p : ℤ) ^ n ∣ a ↔ (p : ℤ) ^ n ∣ b := by
  have hd : (p : ℤ) ^ n ∣ b - a := (pow_dvd_pow _ hn).trans h.dvd
  exact ⟨fun ha => by simpa using dvd_add ha hd, fun hb => by simpa using dvd_sub hb hd⟩

private lemma congruence_preserves_p_divisibility {p m : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ) ^ m]) (hm : 1 ≤ m) :
    (p : ℤ) ∣ a ↔ (p : ℤ) ∣ b := by
  simpa using congruence_preserves_divisibility h hm

private lemma discriminant_congruence_mod_n {m A B A' B' : ℤ} (hA : A ≡ A' [ZMOD m]) (hB : B ≡ B' [ZMOD m]) :
    elliptic_curve_discriminant A B ≡ elliptic_curve_discriminant A' B' [ZMOD m] := by
  unfold elliptic_curve_discriminant
  exact ((hA.pow 3).mul_left 4).add ((hB.pow 2).mul_left 27)

private lemma padic_val_preserved_mod_p_pow {p m : ℕ} [Fact p.Prime] {D D' : ℤ}
    (h : D ≡ D' [ZMOD (p : ℤ) ^ m]) (hD : D ≠ 0) (hm : padicValInt p D < m) :
    D' ≠ 0 ∧ padicValInt p D' = padicValInt p D := by
  have hk := (congruence_preserves_divisibility h hm.le).1 ((padicValInt_dvd_iff _ _).2 (Or.inr le_rfl))
  have from_membership : ¬ (p : ℤ) ^ (padicValInt p D + 1) ∣ D' := by
    rw [← congruence_preserves_divisibility h hm, padicValInt_dvd_iff]
    omega
  have hD' : D' ≠ 0 := by
    rintro rfl
    exact from_membership (dvd_zero _)
  rw [padicValInt_dvd_iff] at hk from_membership
  exact ⟨hD', le_antisymm (by omega) (hk.resolve_left hD')⟩

variable {p m : ℕ} {A B A' B' : ℤ}

private lemma predicate_congruent_mod_pk_weierstrass_curve_modular_arithmetic_2 (hm : 2 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : is_special_prime_weierstrass_curve_modular_arithmetic p A B ↔ is_special_prime_weierstrass_curve_modular_arithmetic p A' B' := by
  unfold is_special_prime_weierstrass_curve_modular_arithmetic
  rw [congruence_preserves_divisibility (discriminant_congruence_mod_n hA hB) hm, congruence_preserves_p_divisibility hA (by omega),
    congruence_preserves_divisibility hB hm]

private lemma predicate_congruent_mod_pk_weierstrass_curve_modular_arithmetic_3 (hm : 6 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : not_highly_divisible p A B ↔ not_highly_divisible p A' B' := by
  unfold not_highly_divisible
  rw [congruence_preserves_divisibility hA (by omega), congruence_preserves_divisibility hB hm]

private lemma function_congruent_mod_pk (hm : 1 ≤ m) (hA : A ≡ A' [ZMOD (p : ℤ) ^ m])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ m]) : correction_exponent_weierstrass_curve_modular_arithmetic p A B = correction_exponent_weierstrass_curve_modular_arithmetic p A' B' := by
  unfold correction_exponent_weierstrass_curve_modular_arithmetic
  simp only [congruence_preserves_p_divisibility (discriminant_congruence_mod_n hA hB) hm, congruence_preserves_p_divisibility hA hm]

private lemma function_bounded_by_two : correction_exponent_weierstrass_curve_modular_arithmetic p A B ≤ 2 := by
  unfold correction_exponent_weierstrass_curve_modular_arithmetic
  split_ifs <;> omega

private lemma combined_conditions_preserved_mod_pk {e : ℕ} [Fact p.Prime] (he : 2 ≤ e)
    (hA : A ≡ A' [ZMOD (p : ℤ) ^ (6 * e)]) (hB : B ≡ B' [ZMOD (p : ℤ) ^ (6 * e)])
    (h : elliptic_curve_discriminant A B ≠ 0 ∧ is_special_prime_weierstrass_curve_modular_arithmetic p A B ∧ not_highly_divisible p A B ∧ adjusted_exponent_weierstrass_curve_modular_arithmetic p A B + 2 = e) :
    elliptic_curve_discriminant A' B' ≠ 0 ∧ is_special_prime_weierstrass_curve_modular_arithmetic p A' B' ∧ not_highly_divisible p A' B' ∧
      adjusted_exponent_weierstrass_curve_modular_arithmetic p A' B' + 2 = e := by
  obtain ⟨hD, hs, hr, hi⟩ := h
  have hT := function_congruent_mod_pk (by omega) hA hB
  have hle : correction_exponent_weierstrass_curve_modular_arithmetic p A B ≤ 2 := function_bounded_by_two
  unfold adjusted_exponent_weierstrass_curve_modular_arithmetic at hi ⊢
  have boolean_component_weight : disc_val_at_p p A B < 6 * e := by omega
  obtain ⟨hD', hv'⟩ := padic_val_preserved_mod_p_pow (discriminant_congruence_mod_n hA hB) hD boolean_component_weight
  have hv'' : disc_val_at_p p A' B' = disc_val_at_p p A B := hv'
  refine ⟨hD', (predicate_congruent_mod_pk_weierstrass_curve_modular_arithmetic_2 (by omega) hA hB).1 hs,
    (predicate_congruent_mod_pk_weierstrass_curve_modular_arithmetic_3 (by omega) hA hB).1 hr, ?_⟩
  rw [hv'', ← hT]
  exact hi

theorem main_result_p_adic_congruence_property : p_adic_congruence_property := by
  intro f hf p hp e A B A' B' hA hB
  have := Fact.mk hp
  obtain he | he := Nat.lt_or_ge e 2
  · refine ⟨?_, fun _ => by simp [local_weight_weierstrass_curve_modular_arithmetic, he]⟩
    interval_cases e
    · simp [local_sign]
    · have hs := predicate_congruent_mod_pk_weierstrass_curve_modular_arithmetic_2 (by norm_num) hA hB
      by_cases h : is_special_prime_weierstrass_curve_modular_arithmetic p A B
      · simp [local_sign, h, hs.1 h]
      · simp [local_sign, h, mt hs.2 h]
  have h0 : e ≠ 0 := by omega
  have h1 : e ≠ 1 := by omega
  have hiff : (elliptic_curve_discriminant A B ≠ 0 ∧ is_special_prime_weierstrass_curve_modular_arithmetic p A B ∧ not_highly_divisible p A B ∧
      adjusted_exponent_weierstrass_curve_modular_arithmetic p A B + 2 = e) ↔ (elliptic_curve_discriminant A' B' ≠ 0 ∧ is_special_prime_weierstrass_curve_modular_arithmetic p A' B' ∧
      not_highly_divisible p A' B' ∧ adjusted_exponent_weierstrass_curve_modular_arithmetic p A' B' + 2 = e) :=
    ⟨combined_conditions_preserved_mod_pk he hA hB, combined_conditions_preserved_mod_pk he hA.symm hB.symm⟩
  have bounded_dep_constant : local_sign p e A B = local_sign p e A' B' := by
    simp only [local_sign, h0, h1, ↓reduceIte]
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hiff.1 h₁) h₂
    · exact absurd (hiff.2 h₂) h₁
    · rfl
  refine ⟨bounded_dep_constant, fun kernel_nonzero => ?_⟩
  have hc : elliptic_curve_discriminant A B ≠ 0 ∧ is_special_prime_weierstrass_curve_modular_arithmetic p A B ∧ not_highly_divisible p A B ∧
      adjusted_exponent_weierstrass_curve_modular_arithmetic p A B + 2 = e := by
    by_contra hc
    exact kernel_nonzero (by simp only [local_sign, h0, h1, ↓reduceIte, hc])
  by_cases p_ge_five : p < 5
  · have h_prime_cases : p = 2 ∨ p = 3 := by
      interval_cases p <;> simp_all (config := {decide := true})
    have hT : correction_exponent_weierstrass_curve_modular_arithmetic p A B = 0 := by simp [correction_exponent_weierstrass_curve_modular_arithmetic, p_ge_five]
    have infimum_related_value : 6 * (disc_val_at_p p A B + 2) = 6 * e := by
      have := hc.2.2.2
      unfold adjusted_exponent_weierstrass_curve_modular_arithmetic at this
      omega
    have hfeq := hf p h_prime_cases A B A' B' hc.1 (infimum_related_value ▸ hA) (infimum_related_value ▸ hB)
    simp only [local_weight_weierstrass_curve_modular_arithmetic, hfeq]
  · simp [local_weight_weierstrass_curve_modular_arithmetic, p_ge_five]

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
