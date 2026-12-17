module
public import Proofs.weierstrass_conductor_divisibility
public import Proofs.p_adic_curve_covering

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

private theorem p_pow_dvd_iff_valuation_ge {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0)
    (n : ℕ) : (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← PadicInt.mem_span_pow_iff_le_valuation x hx, Ideal.mem_span_singleton]

private theorem padic_val_two_1728 : padicValNat 2 1728 = 6 := by
  rw [show 1728 = 2 ^ 6 * 27 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

private theorem padic_val_three_1728 : padicValNat 3 1728 = 3 := by
  rw [show 1728 = 3 ^ 3 * 64 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by norm_num)]

theorem prime_two_bound (h₁ : p2_base_cases_9_11_15_valuation_height_bounds_5_2) (h₂ : p2_base_cases_10_16) (h₃ : p2_base_cases_13_17)
    (h₄ : p2_odd_inductive_discriminant_bound) (h₅ : even_n_no_higher_power_divides_discriminant) {κ : kodaira_type}
    (hκ : ∀ n, κ ≠ .kodaira_type_n n) : no_higher_power_divides_discriminant 2 κ (κ.kodaira_type_to_nat + 8) := by
  cases κ with
  | kodaira_type_n n => exact absurd rfl (hκ n)
  | ctor_kodaira_type => exact h₁.1
  | kodaira_type_2 => exact h₂.1
  | ctor_variant => exact h₁.2.1
  | kodaira_type_n_2 n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h₃.1
    · exact (Nat.even_or_odd n).elim (fun h => h₅ n h hn) (h₄ n)
  | kodaira_type_ctor => exact h₁.2.2
  | kodaira_type_intro => exact h₂.2
  | kodaira_type_variant => exact h₃.2

theorem prime_three_bound (h₁ : p3_base_cases_6_7_8) (h₂ : p3_base_cases_12_13_14) (h₃ : p3_inductive_discriminant_bound)
    {κ : kodaira_type} (hκ : ∀ n, κ ≠ .kodaira_type_n n) :
    no_higher_power_divides_discriminant 3 κ (κ.kodaira_type_to_nat + 5) := by
  cases κ with
  | kodaira_type_n n => exact absurd rfl (hκ n)
  | ctor_kodaira_type => exact h₁.1
  | kodaira_type_2 => exact h₁.2.1
  | ctor_variant => exact h₁.2.2
  | kodaira_type_n_2 n => exact h₃ n
  | kodaira_type_ctor => exact h₂.1
  | kodaira_type_intro => exact h₂.2.1
  | kodaira_type_variant => exact h₂.2.2

theorem valuation_bound_for_non_special_kodaira_type (h_intro_var_21 : weierstrass_curve_conductor_divisibility) (h_main_4 : valuation_cases_for_kappa)
    (aux_combined : ∀ κ : kodaira_type, (∀ n, κ ≠ .kodaira_type_n n) → no_higher_power_divides_discriminant 2 κ (κ.kodaira_type_to_nat + 8))
    (not_pow_divides : ∀ κ : kodaira_type, (∀ n, κ ≠ .kodaira_type_n n) →
      no_higher_power_divides_discriminant 3 κ (κ.kodaira_type_to_nat + 5)) : valuation_bound_for_non_special_kappa_valuation_height_bounds_5_2 := by
  intro p hp W κ hΔ hW hκ
  obtain ⟨hc, hd⟩ := h_intro_var_21 p W κ hW hκ
  refine ⟨hc, (p_pow_dvd_iff_valuation_ge hΔ _).1 hd, ?_⟩
  by_cases h2 : p = 2
  · subst h2
    have h := mt (p_pow_dvd_iff_valuation_ge hΔ _).2 (aux_combined κ hκ W hW)
    rw [padic_val_two_1728]
    omega
  by_cases h3 : p = 3
  · subst h3
    have h := mt (p_pow_dvd_iff_valuation_ge hΔ _).2 (not_pow_divides κ hκ W hW)
    rw [padic_val_three_1728]
    omega
  have h5 : 5 ≤ p := hp.out.five_le_of_ne_two_of_ne_three h2 h3
  have h := (h_main_4 p h5 W κ hΔ hW).2.2.2 ((dvd_pow_self _ (Nat.succ_ne_zero _)).trans hd) hc
  omega

theorem existence_of_m_for_curve (h₁ : reduction_type_to_conductor_small) (h₂ : reduction_type_to_conductor_small_rev) (h₃ : specific_reduction_implies_conductor_3)
    (h₄ : odd_reduction_implies_conductor_3) (h₅ : even_reduction_implies_conductor_3) {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve ℤ_[p]} {κ : kodaira_type} (ho : divisibility_conditions W 1 1 1 1 1)
    (hW : kodaira_type_classification W κ) (hκ : ∀ n, κ ≠ .kodaira_type_n n) :
    ∃ m, bounded_cover_exists W m ∧ m + 1 ≤ min 4 κ.kodaira_type_to_nat := by
  cases κ with
  | kodaira_type_n n => exact absurd rfl (hκ n)
  | ctor_kodaira_type => exact ⟨0, (h₁ p W ho).1 hW, by decide⟩
  | kodaira_type_2 => exact ⟨1, (h₁ p W ho).2.1 hW, by decide⟩
  | ctor_variant => exact ⟨2, (h₁ p W ho).2.2 hW, by decide⟩
  | kodaira_type_n_2 n =>
    refine ⟨3, ?_, le_min le_rfl (by simp [kodaira_type.kodaira_type_to_nat])⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h₃ p W hW
    · exact (Nat.even_or_odd n).elim (fun h => h₅ p W n h hn hW) fun h => h₄ p W n h hW
  | kodaira_type_ctor => exact ⟨2, (h₂ p W).1 hW, by decide⟩
  | kodaira_type_intro => exact ⟨1, (h₂ p W).2.1 hW, by decide⟩
  | kodaira_type_variant => exact ⟨0, (h₂ p W).2.2 hW, by decide⟩

theorem main_implication_non_special_case (h_degree_bound_11 : reduction_to_special_form) (valuation_bounds_3 : points_in_tate_subgroup_via_norm_condition → conductor_bound_from_conditions)
    (h₁ : reduction_type_to_conductor_small) (h₂ : reduction_type_to_conductor_small_rev) (h₃ : specific_reduction_implies_conductor_3) (h₄ : odd_reduction_implies_conductor_3)
    (h₅ : even_reduction_implies_conductor_3) : main_implication_non_special := by
  intro h_5 h_eval_formulas p _ W κ _ hW hκ
  obtain ⟨C, ho, hC⟩ := h_degree_bound_11 p W κ hW hκ
  obtain ⟨m, hm, hle⟩ := existence_of_m_for_curve h₁ h₂ h₃ h₄ h₅ ho hC hκ
  have h := valuation_bounds_3 h_eval_formulas p (C • W) m ho hm
  rw [h_5 p W C] at h
  exact ⟨h.1, h.2.trans hle⟩

theorem corollary_special_case_conclusion (h_bounded : conductor_one_when_nonsingular) (bilinear_axioms : minimal_model_reduction)
    (h_param_5 : local_height_addition_formula → conductor_b8_valuation_bound) : main_implication_special := by
  intro h_5 h_intro_33 p _ W n ⟨hn, hn', hc⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [h_bounded p W (by simpa using hn')]
    simp
  have hΔ : W.Δ ≠ 0 := fun h => hn' (h ▸ dvd_zero _)
  obtain ⟨C, hC, hA⟩ := bilinear_axioms p W hΔ ((dvd_pow_self _ hpos.ne').trans hn)
    (hc.resolve_left hpos.ne')
  have h := h_param_5 h_intro_33 p (C • W) hC
  rw [h_5 p W C] at h
  have boolean_component_weight : ¬ n + 1 ≤ (C • W).b₈.valuation := fun boolean_component_weight =>
    hn' (((p_pow_dvd_iff_valuation_ge hC.2.2.2.2 _).2 boolean_component_weight).trans hA.dvd)
  exact ⟨h.1, h.2.trans (le_max_of_le_left (by omega))⟩

end valuation_height_bounds_4
