module

public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd WeierstrassCurve

private theorem discriminant_congruence_mod_n {n A B A' B' : ℤ} (hA : A ≡ A' [ZMOD n])
    (hB : B ≡ B' [ZMOD n]) : elliptic_curve_discriminant A B ≡ elliptic_curve_discriminant A' B' [ZMOD n] :=
  ((hA.pow 3).mul_left 4).add ((hB.pow 2).mul_left 27)

private theorem padic_val_preserved_mod_p_pow {p : ℕ} [Fact p.Prime] {a b : ℤ} {M : ℕ} (ha : a ≠ 0)
    (h : a ≡ b [ZMOD (p : ℤ) ^ M]) (hM : padicValInt p a < M) :
    b ≠ 0 ∧ padicValInt p b = padicValInt p a := by
  set k := padicValInt p a
  have hdiff : (p : ℤ) ^ (k + 1) ∣ b - a := (pow_dvd_pow _ hM).trans h.dvd
  have ha' : ¬ (p : ℤ) ^ (k + 1) ∣ a := fun hka => by
    rcases (padicValInt_dvd_iff _ _).1 hka with h0 | hle
    exacts [ha h0, by omega]
  have hb : (p : ℤ) ^ k ∣ b := by
    rw [show b = a + (b - a) by ring]
    exact (padicValInt_dvd a).add ((pow_dvd_pow _ k.le_succ).trans hdiff)
  have hb' : ¬ (p : ℤ) ^ (k + 1) ∣ b := fun diophantine_approximation_property_holds_integral_extension_auto => ha' <| by
    rw [show a = b - (b - a) by ring]
    exact diophantine_approximation_property_holds_integral_extension_auto.sub hdiff
  have corollary_Q : b ≠ 0 := by
    rintro rfl
    exact hb' (dvd_zero _)
  rw [padicValInt_dvd_iff] at hb hb'
  exact ⟨corollary_Q, by omega⟩

private theorem int_valuation_eq_padic_val_int {p : ℕ} [Fact p.Prime] (a : ℤ) :
    (a : ℤ_[p]).valuation = padicValInt p a := by
  have h := Padic.valuation_intCast (p := p) a
  rw [← PadicInt.coe_intCast, PadicInt.valuation_coe] at h
  exact_mod_cast h

private theorem dvd_implies_le_valuation {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0) {n : ℕ}
    (h : (p : ℤ_[p]) ^ n ∣ x) : n ≤ x.valuation :=
  (PadicInt.mem_span_pow_iff_le_valuation x hx n).1 (Ideal.mem_span_singleton.2 h)

private theorem padic_val_sixteen_D_bound {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) {D : ℤ}
    (hD : D ≠ 0) : padicValInt p (16 * D) ≤ padicValInt p D + 4 := by
  rw [padicValInt.mul (by norm_num) hD]
  have h : ¬ (p : ℤ) ^ 5 ∣ 16 := by
    rcases hp with rfl | rfl <;> norm_num
  rw [padicValInt_dvd_iff] at h
  omega

private theorem forty_eight_p4_dvd_divisibility {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3)
    {c : ℤ_[p]} (h : 48 * (p : ℤ_[p]) ^ 4 ∣ c) :
    (p : ℤ_[p]) ^ 7 ∣ c ∨ (p ≠ 2 ∧ (p : ℤ_[p]) ^ 3 ∣ c) := by
  rcases hp with rfl | rfl
  · exact Or.inl ((Dvd.intro 6 (by push_cast; ring)).trans h)
  · exact Or.inr ⟨by norm_num, (Dvd.intro 144 (by push_cast; ring)).trans h⟩

private theorem singular_fiber_subset_under_congruence (hm_applied : approximate_model_existence_weierstrass_curve_modular_arithmetic_3) (h_intro_var_11 : tate_param_preservation_approx)
    (hSB : valuation_bound_conclusion_weierstrass_curve_modular_arithmetic) {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) {A B A' B' : ℤ}
    (hD : elliptic_curve_discriminant A B ≠ 0) (hD' : elliptic_curve_discriminant A' B' ≠ 0)
    (hk : disc_val_at_p p A' B' = disc_val_at_p p A B)
    (hA : A ≡ A' [ZMOD (p : ℤ) ^ (6 * (disc_val_at_p p A B + 2))])
    (hB : B ≡ B' [ZMOD (p : ℤ) ^ (6 * (disc_val_at_p p A B + 2))]) :
    conductor_candidate_set ((weierstrass_curve_from_int A B).baseChange ℚ_[p]) ⊆
      conductor_candidate_set ((weierstrass_curve_from_int A' B').baseChange ℚ_[p]) := by
  rintro f ⟨W, κ, hW, hκ, hf⟩
  obtain ⟨hΔ, hc₄, h_delta_cond⟩ := hm_applied p A B W hD hW
  have pow_k_eq_16 : padicValInt p (16 * elliptic_curve_discriminant A B) ≤ disc_val_at_p p A B + 4 :=
    padic_val_sixteen_D_bound hp hD
  obtain ⟨T, aw_sq_bound, nilpotent_approx_bound, factorial_degree_bound⟩ : ∃ T, 7 ≤ T ∧ (∀ n, κ = .kodaira_type_n_2 n → n + 5 ≤ T) ∧
      (T = 7 ∨ T ≤ disc_val_at_p p A B + 3) := by
    cases κ with
    | kodaira_type_n_2 n =>
      by_cases hn : n ≤ 2
      · exact ⟨7, le_rfl, fun m hm => (by cases hm; omega), Or.inl rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨hdvd, h7, h3⟩ := hSB p W (m + 1) (by omega) hκ.1
      have hle : m + 1 + 6 ≤ W.Δ.valuation := dvd_implies_le_valuation hΔ hdvd
      have boolean_component_weight : W.Δ.valuation ≤ padicValInt p (16 * elliptic_curve_discriminant A B) := by
        by_contra hlt
        rcases forty_eight_p4_dvd_divisibility hp (hc₄ (by omega)) with h | ⟨h2, h⟩
        exacts [h7 h, h3 h2 h]
      exact ⟨m + 1 + 5, by omega, fun j hj => (by cases hj; omega), Or.inr (by omega)⟩
    | _ => exact ⟨7, le_rfl, fun _ h => (by cases h), Or.inl rfl⟩
  obtain ⟨W', hW', h₁, h₂, h₃, h₄, h₆, h_last_component_6⟩ :=
    h_delta_cond A' B' _ T hA hB (by omega) (by omega)
  have hd : (elliptic_curve_discriminant A B : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.2 hD
  have hd' : (elliptic_curve_discriminant A' B' : ℤ_[p]) ≠ 0 := Int.cast_ne_zero.2 hD'
  have delta_ne_zero_4 : W'.Δ ≠ 0 := fun h0 => mul_ne_zero hΔ hd' (by rw [← h_last_component_6, h0, zero_mul])
  have complex_sign_to_zmod2 : W'.Δ.valuation = W.Δ.valuation := by
    have h := congrArg PadicInt.valuation h_last_component_6
    rw [PadicInt.valuation_mul delta_ne_zero_4 hd, PadicInt.valuation_mul hΔ hd', int_valuation_eq_padic_val_int,
      int_valuation_eq_padic_val_int] at h
    have hk' : padicValInt p (elliptic_curve_discriminant A' B') = padicValInt p (elliptic_curve_discriminant A B) := hk
    omega
  exact ⟨W', κ, hW', h_intro_var_11 p W W' κ T aw_sq_bound nilpotent_approx_bound h₁ h₂ h₃ h₄ h₆ delta_ne_zero_4 complex_sign_to_zmod2 hΔ hκ, complex_sign_to_zmod2 ▸ hf⟩

theorem main_implication_chain_3_holds_weierstrass_curve_modular_arithmetic : main_implication_chain_3_weierstrass_curve_modular_arithmetic := by
  intro hm_applied h_intro_var_11 hSB p hp A B A' B' hD hA hB
  have hprime : p.Prime := by
    rcases hp with rfl | rfl <;> norm_num
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨hD', hk⟩ := padic_val_preserved_mod_p_pow hD (discriminant_congruence_mod_n hA hB)
    (show disc_val_at_p p A B < _ by omega)
  simp only [local_conductor_of_pair, hprime, ↓reduceDIte, local_conductor_exponent_weierstrass_curve_modular_arithmetic]
  congr 1
  refine (singular_fiber_subset_under_congruence hm_applied h_intro_var_11 hSB hp hD hD' hk hA hB).antisymm
    (singular_fiber_subset_under_congruence hm_applied h_intro_var_11 hSB hp hD' hD hk.symm ?_ ?_)
  · rw [show disc_val_at_p p A' B' = disc_val_at_p p A B from hk]
    exact hA.symm
  · rw [show disc_val_at_p p A' B' = disc_val_at_p p A B from hk]
    exact hB.symm

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
