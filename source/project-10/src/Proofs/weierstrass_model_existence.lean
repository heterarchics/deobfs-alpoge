module

public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma relation_reflexive_weierstrass_curve_modular_arithmetic (W : WeierstrassCurve ℤ_[p]) : weierstrass_variable_change_equivalence W W :=
  ⟨0, 0, 0, by rw [← VariableChange.one_def, one_smul]⟩

private lemma relation_transitive_weierstrass_curve_modular_arithmetic {W W' W'' : WeierstrassCurve ℤ_[p]} (h : weierstrass_variable_change_equivalence W W')
    (h' : weierstrass_variable_change_equivalence W' W'') : weierstrass_variable_change_equivalence W W'' := by
  obtain ⟨r, s, t, rfl⟩ := h
  obtain ⟨r', s', t', rfl⟩ := h'
  refine ⟨r' + r, s' + s, t' + r' * s + t, ?_⟩
  rw [← mul_smul]
  congr 1
  ext <;> simp [VariableChange.mul_def]

private lemma relation_preserves_discriminant {W W' : WeierstrassCurve ℤ_[p]}
    (h : weierstrass_variable_change_equivalence W W') : W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private lemma p_pow_dvd_iff_valuation_ge {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma exists_next_reduction_step (reduce_polynomial_identity_to_S : valuation_induction_step) (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : valuation_bound_conclusion_weierstrass_curve_modular_arithmetic) (d : ℕ) :
    ∀ (n : ℕ) (W : WeierstrassCurve ℤ_[p]), 1 ≤ n → type_n_condition W n → W.Δ ≠ 0 →
      W.Δ.valuation < n + d →
      ∃ (W' : WeierstrassCurve ℤ_[p]) (k : ℕ), weierstrass_variable_change_equivalence W W' ∧
        kodaira_type_classification W' (.kodaira_type_n_2 (k + 1)) := by
  induction d with
  | zero =>
    intro n W hn hW hΔ boolean_component_weight
    have := (p_pow_dvd_iff_valuation_ge hΔ _).1 (homogeneous_poly_eval_bound_galois_valuation_analytic_structure p W n hn hW).1
    omega
  | succ d ih =>
    intro n W hn hW hΔ boolean_component_weight
    by_cases ht : nondivisibility_condition_n W n
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      exact ⟨W, k, relation_reflexive_weierstrass_curve_modular_arithmetic W, hW, ht⟩
    · obtain ⟨W', hW', h_reduce_2⟩ := reduce_polynomial_identity_to_S p W n hn hW ht
      have delta_ne_zero_4 := relation_preserves_discriminant hW'
      obtain ⟨W'', k, h_witness_cover, hk⟩ :=
        ih (n + 1) W' (by omega) h_reduce_2 (by rwa [delta_ne_zero_4]) (by rw [delta_ne_zero_4]; omega)
      exact ⟨W'', k, relation_transitive_weierstrass_curve_modular_arithmetic hW' h_witness_cover, hk⟩

theorem weierstrass_model_existence_from_implication_chain : main_implication_chain_1_weierstrass_curve_modular_arithmetic := by
  intro hcusp h_factorization_3 bounded_integral_power_and_root reduce_polynomial_identity_to_S homogeneous_poly_eval_bound_galois_valuation_analytic_structure p _ W hΔ
  have group_convolution_form : ∀ W' : WeierstrassCurve ℤ_[p], weierstrass_variable_change_equivalence W W' → ∀ κ, kodaira_type_classification W' κ →
      ∃ W'' : WeierstrassCurve ℤ_[p], weierstrass_variable_change_equivalence W W'' ∧
        ((∃ κ, kodaira_type_classification W'' κ) ∨ divisibility_conditions W'' 1 2 3 4 6) :=
    fun W' h κ hκ => ⟨W', h, Or.inl ⟨κ, hκ⟩⟩
  by_cases h_nonzero_conductor : (p : ℤ_[p]) ∣ W.Δ ∧ (p : ℤ_[p]) ∣ W.c₄
  swap
  · refine group_convolution_form W (relation_reflexive_weierstrass_curve_modular_arithmetic W) (.kodaira_type_n W.Δ.valuation)
      ⟨(p_pow_dvd_iff_valuation_ge hΔ _).2 le_rfl, by rw [p_pow_dvd_iff_valuation_ge hΔ]; omega, ?_⟩
    by_contra! h
    exact h_nonzero_conductor ⟨by simpa using (p_pow_dvd_iff_valuation_ge hΔ 1).2 (by omega), h.2⟩
  obtain ⟨W₁, h₁, hc⟩ := hcusp p W h_nonzero_conductor.1 h_nonzero_conductor.2
  by_cases h₆ : (p : ℤ_[p]) ^ 2 ∣ W₁.a₆
  swap
  · exact group_convolution_form W₁ h₁ .ctor_kodaira_type ⟨hc, h₆⟩
  by_cases h₈ : (p : ℤ_[p]) ^ 3 ∣ W₁.b₈
  swap
  · exact group_convolution_form W₁ h₁ .kodaira_type_2 ⟨hc, h₆, h₈⟩
  by_cases coefficients_integral : (p : ℤ_[p]) ^ 3 ∣ W₁.b₆
  swap
  · exact group_convolution_form W₁ h₁ .ctor_variant ⟨hc, h₆, h₈, coefficients_integral⟩
  obtain ⟨W₂, h₂, ho₂⟩ := h_factorization_3 p W₁ hc h₆ h₈ coefficients_integral
  replace h₂ := relation_transitive_weierstrass_curve_modular_arithmetic h₁ h₂
  by_cases hd : (p : ℤ_[p]) ^ 7 ∣ weierstrass_discriminant_expr W₂
  swap
  · exact group_convolution_form W₂ h₂ (.kodaira_type_n_2 0) ⟨ho₂, hd⟩
  obtain ⟨W₃, h₃, h_bounded_integral⟩ := (bounded_integral_power_and_root p W₂).1 ho₂ hd
  replace h₃ := relation_transitive_weierstrass_curve_modular_arithmetic h₂ h₃
  have h_discriminant_bound_3 : W₃.Δ = W.Δ := relation_preserves_discriminant h₃
  by_cases ha₂ : (p : ℤ_[p]) ^ 2 ∣ W₃.a₂
  swap
  · obtain ⟨w3, k, h₄, hk⟩ := exists_next_reduction_step reduce_polynomial_identity_to_S homogeneous_poly_eval_bound_galois_valuation_analytic_structure W.Δ.valuation 1 W₃ le_rfl
      ⟨h_bounded_integral, ha₂⟩ (by rwa [h_discriminant_bound_3]) (by rw [h_discriminant_bound_3]; omega)
    exact group_convolution_form w3 (relation_transitive_weierstrass_curve_modular_arithmetic h₃ h₄) _ hk
  have divisibility_cond : divisibility_conditions W₃ 1 2 2 3 4 := ⟨h_bounded_integral.1, ha₂, h_bounded_integral.2.2⟩
  by_cases hb : (p : ℤ_[p]) ^ 5 ∣ W₃.b₆
  swap
  · exact group_convolution_form W₃ h₃ .kodaira_type_ctor ⟨divisibility_cond, hb⟩
  obtain ⟨w3, h₄, h_integral_power_root⟩ := (bounded_integral_power_and_root p W₃).2 divisibility_cond hb
  replace h₄ := relation_transitive_weierstrass_curve_modular_arithmetic h₃ h₄
  by_cases h_a4_zero : (p : ℤ_[p]) ^ 4 ∣ w3.a₄
  swap
  · exact group_convolution_form w3 h₄ .kodaira_type_intro ⟨h_integral_power_root, h_a4_zero⟩
  have h_divisibility_4 : divisibility_conditions w3 1 2 3 4 5 :=
    ⟨h_integral_power_root.1, h_integral_power_root.2.1, h_integral_power_root.2.2.1, h_a4_zero, h_integral_power_root.2.2.2.2⟩
  by_cases a6_ne_zero_2 : (p : ℤ_[p]) ^ 6 ∣ w3.a₆
  swap
  · exact group_convolution_form w3 h₄ .kodaira_type_variant ⟨h_divisibility_4, a6_ne_zero_2⟩
  exact ⟨w3, h₄, Or.inr ⟨h_integral_power_root.1, h_integral_power_root.2.1, h_integral_power_root.2.2.1, h_a4_zero, a6_ne_zero_2⟩⟩

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
