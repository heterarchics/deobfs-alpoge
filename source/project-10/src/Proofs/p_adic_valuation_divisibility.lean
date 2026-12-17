module
public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

variable {p : ℕ} [Fact p.Prime]

private lemma p_pow_dvd_iff_valuation_ge {x : ℤ_[p]} (hx : x ≠ 0) (n : ℕ) :
    (p : ℤ_[p]) ^ n ∣ x ↔ n ≤ x.valuation := by
  rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation x hx]

private lemma p_dvd_iff_valuation_positive {x : ℤ_[p]} (hx : x ≠ 0) :
    (p : ℤ_[p]) ∣ x ↔ 1 ≤ x.valuation := by
  rw [← p_pow_dvd_iff_valuation_ge hx, pow_one]

theorem main_theorem_11 : main_valuation_implication := by
  intro hAdd eval_fiber_at_infinity h_param_9 p _ hp W κ hΔ hW
  have hdvd := p_pow_dvd_iff_valuation_ge hΔ
  have h_dvd_trans_2 := p_dvd_iff_valuation_positive hΔ
  match κ, hW with
  | .kodaira_type_n n, ⟨hn, hn', hc⟩ =>
    have boolean_component_weight : W.Δ.valuation = n := by
      rw [hdvd] at hn hn'
      omega
    refine ⟨fun ⟨h4, h12⟩ => ?_, fun h => ?_, fun h _ => ?_, fun h hc₄ => ?_⟩
    · rcases hc with rfl | hc
      · rw [hdvd] at h12
        omega
      · exact hc (dvd_trans (dvd_pow_self _ (by norm_num)) h4)
    · rw [h_dvd_trans_2] at h
      simp only [kodaira_type.kodaira_type_to_nat]
      omega
    · rw [h_dvd_trans_2] at h
      simp only [kodaira_type.kodaira_type_to_nat]
      omega
    · rw [h_dvd_trans_2] at h
      rcases hc with rfl | hc
      · omega
      · exact absurd hc₄ hc
  | .kodaira_type_n_2 (n + 1), ⟨witness_exists_2, h_all_nonneg_computable⟩ =>
    obtain ⟨hc₄, boolean_component_weight⟩ := eval_fiber_at_infinity p hp W (n + 1) (by omega) hΔ witness_exists_2 h_all_nonneg_computable
    have h3 := (h_param_9 p W (n + 1) (by omega) witness_exists_2).2.2 (by omega)
    refine ⟨fun ⟨h4, _⟩ => h3 (dvd_trans (pow_dvd_pow _ (by norm_num)) h4), fun h => ?_,
      fun _ h => absurd hc₄ h, fun _ _ => ?_⟩
    · rw [h_dvd_trans_2] at h
      omega
    · simp only [kodaira_type.kodaira_type_to_nat]
      omega
  | .kodaira_type_n_2 0, hW => ?_
  | .ctor_kodaira_type, hW => ?_
  | .kodaira_type_2, hW => ?_
  | .ctor_variant, hW => ?_
  | .kodaira_type_ctor, hW => ?_
  | .kodaira_type_intro, hW => ?_
  | .kodaira_type_variant, hW => ?_
  all_goals
    obtain ⟨hc₄, boolean_component_weight⟩ := hAdd p hp W _ (by simp) (by simp) hΔ hW
    simp only [kodaira_type.kodaira_type_to_nat] at boolean_component_weight ⊢
    refine ⟨fun ⟨_, h12⟩ => ?_, fun h => ?_, fun _ h => absurd hc₄ h, fun _ _ => by omega⟩
    · rw [hdvd] at h12
      omega
    · rw [h_dvd_trans_2] at h
      omega

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
