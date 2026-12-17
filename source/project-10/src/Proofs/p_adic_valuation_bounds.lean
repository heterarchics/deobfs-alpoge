module
public import Proofs.weierstrass_conductor_divisibility

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma p_adic_int_dvd_iff_int_dvd {k : ℤ} : (p : ℤ_[p]) ∣ (k : ℤ_[p]) ↔ (p : ℤ) ∣ k := by
  rw [← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd]

private lemma valuation_exact_power_dvd {x : ℤ_[p]} {n : ℕ} (hn : (p : ℤ_[p]) ^ n ∣ x)
    (hn' : ¬ (p : ℤ_[p]) ^ (n + 1) ∣ x) : x.valuation = n := by
  have hx : x ≠ 0 := by
    rintro rfl
    exact hn' (dvd_zero _)
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx] at hn hn'
  omega

private lemma valuation_ge_one_implies_dvd {x : ℤ_[p]} (hx : x ≠ 0) (h : 1 ≤ x.valuation) :
    (p : ℤ_[p]) ∣ x := by
  rw [← pow_one (p : ℤ_[p]), ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx]
  exact h

private lemma variable_change_preserves_base_change (W : WeierstrassCurve ℤ) (C : VariableChange ℤ_[p]) :
    isomorphic_over_q_p (C • W.baseChange ℤ_[p]) ((W.baseChange ℚ).baseChange ℚ_[p]) := by
  refine ⟨C.map (algebraMap ℤ_[p] ℚ_[p]), ?_⟩
  have h : (W.baseChange ℚ).baseChange ℚ_[p] =
      (W.baseChange ℤ_[p]).map (algebraMap ℤ_[p] ℚ_[p]) := by
    simp only [baseChange, map_map]
    congr 1
  rw [h, map_variableChange]
  rfl

theorem reduction_bounds_main_theorem : cusp_formula_implies_reduction_bounds := by
  intro cusp_formula_hyp height_with_unity_prepended hAdd W p _ hΔ exists_orthogonal_nilpotent_element f hf
  obtain ⟨C, κ, hu, hκ⟩ := height_with_unity_prepended W p hΔ exists_orthogonal_nilpotent_element
  have delta_ne_zero_4 : (C • W.baseChange ℤ_[p]).Δ = W.Δ := by
    simp [variableChange_Δ, hu, baseChange, map_Δ]
  have h_c4_ne_zero : (C • W.baseChange ℤ_[p]).c₄ = W.c₄ := by
    simp [variableChange_c₄, hu, baseChange, map_c₄]
  have hE : ((W.baseChange ℚ).baseChange ℚ_[p]).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have h_base_change_result := cusp_formula_hyp p _ hE _ κ (variable_change_preserves_base_change W C) hκ
  rw [← hf] at h_base_change_result
  have h_aeval_eq_eval_2 : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).Δ ↔ (p : ℤ) ∣ W.Δ := by
    rw [delta_ne_zero_4, p_adic_int_dvd_iff_int_dvd]
  have h_dvd_equiv : (p : ℤ_[p]) ∣ (C • W.baseChange ℤ_[p]).c₄ ↔ (p : ℤ) ∣ W.c₄ := by
    rw [h_c4_ne_zero, p_adic_int_dvd_iff_int_dvd]
  by_cases hI : ∃ n, κ = .kodaira_type_n n
  · obtain ⟨n, rfl⟩ := hI
    obtain ⟨h₁, h₂, h₃⟩ := hκ
    have boolean_component_weight := valuation_exact_power_dvd h₁ h₂
    simp only [kodaira_type.kodaira_type_to_nat] at h_base_change_result
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h_coeff_degree : ¬ (p : ℤ) ∣ W.Δ := fun h ↦ h₂ (by simpa using h_aeval_eq_eval_2.2 h)
      exact ⟨fun _ ↦ by omega, fun h ↦ absurd h h_coeff_degree, fun h ↦ absurd h h_coeff_degree⟩
    · have h_coeff_degree : (p : ℤ) ∣ W.Δ := h_aeval_eq_eval_2.1 ((dvd_pow_self _ hn.ne').trans h₁)
      have hpc : ¬ (p : ℤ) ∣ W.c₄ := fun h ↦ h₃.resolve_left hn.ne' (h_dvd_equiv.2 h)
      exact ⟨fun h ↦ absurd h_coeff_degree h, fun _ _ ↦ by omega, fun _ h ↦ absurd h hpc⟩
  · push Not at hI
    have delta_scaled : (C • W.baseChange ℤ_[p]).Δ ≠ 0 := by
      rw [delta_ne_zero_4]
      exact_mod_cast hΔ
    obtain ⟨hc, hlo, hhi⟩ := hAdd p _ κ delta_scaled hκ hI
    have h_coeff_degree : (p : ℤ) ∣ W.Δ := h_aeval_eq_eval_2.1 (valuation_ge_one_implies_dvd delta_scaled (by omega))
    exact ⟨fun h ↦ absurd h_coeff_degree h, fun _ h ↦ absurd (h_dvd_equiv.1 hc) h, fun _ _ ↦ by omega⟩

end valuation_height_bounds_4
