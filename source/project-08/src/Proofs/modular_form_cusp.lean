module
public import Proofs.cyclotomic_modular_valuation

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open diophantine_approximation_height_bounds valuation_height_bounds_4 NumberField Real Module UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

namespace modular_form_cusp_condition

private def power_of_two_definition (m : ℕ) : ℕ := 2 ^ m

private lemma two_pow_m_ge_twenty (m : ℕ) (h : 5 ≤ m) : 20 ≤ power_of_two_definition m :=
  (by norm_num : 20 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma security_bound_ge_twenty : 20 ≤ security_parameter_bound := two_pow_m_ge_twenty (2 ^ 160) (by norm_num)

private lemma group_sum_smul_left {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    sum_over_group_elements ρ S (fun y => c * φ y) x = c * sum_over_group_elements ρ S φ x := by
  simp only [sum_over_group_elements, weil_tensor_action, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma group_sum_smul_right {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    sum_over_group_elements ρ S (fun y => φ y * c) x = sum_over_group_elements ρ S φ x * c := by
  simp only [sum_over_group_elements, weil_tensor_action, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end modular_form_cusp_condition

open modular_form_cusp_condition in
theorem modular_form_cusp_main_result : modular_form_cusp_condition := by
  intro h_weight_le_submodule h_intro_var_39 h_intro_var2 h_intro_var_35 hypothesis_f h_intro_22 h_intro_44 h_intro_var_8 h_extra_46 hMod hInt twisted_period_equiv h_extra_45
    F _ _ W p n s k _ κ ρ H ι τ μ f ζ hΔ h_height_error_eq hType hκ hρ hμ hf hζ h_extra_40 kernel_nonzero
  have h_pow_le_pow_7 : 20 ≤ p := security_bound_ge_twenty.trans h_height_error_eq
  obtain ⟨L, _, _, _, alg_map_to_complex, z, hcyc, h_step, hz⟩ := h_weight_le_submodule F p ρ H ι f ζ hρ hζ h_extra_40
  have h_sum_elim_eq : (fun y => ι (f y)) = fun y => μ ^ k * eta_power_theta_series κ s τ y := funext hf
  have hypothesis_name : is_cyclotomic_modular_condition W p s k κ ρ (Finset.univ.filter (· ∈ H)) z := by
    refine ⟨alg_map_to_complex, τ, μ, ?_, fun x => ?_⟩
    · rw [h_step, h_step]
      exact hμ
    · rw [hz x, h_sum_elim_eq, group_sum_smul_left]
  obtain ⟨x, hx⟩ : ∃ x, sum_over_group_elements ρ (Finset.univ.filter (· ∈ H)) (theta_series_mod_p κ τ) x ≠ 0 := by
    by_contra h
    push Not at h
    exact kernel_nonzero (funext h)
  have hzx : z x ≠ 0 := by
    intro h0
    have h1 := hz x
    rw [h0, map_zero, h_sum_elim_eq, group_sum_smul_left] at h1
    have h2 : sum_over_group_elements ρ (Finset.univ.filter (· ∈ H)) (eta_power_theta_series κ s τ) x =
        sum_over_group_elements ρ (Finset.univ.filter (· ∈ H)) (theta_series_mod_p κ τ) x * ModularForm.eta τ ^ s :=
      group_sum_smul_right ρ _ _ _ x
    rw [h2] at h1
    exact mul_ne_zero (pow_ne_zero _ hμ.1) (mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)))
      h1.symm
  have evaluate_at_onepoint := h_intro_var2 hInt (h_intro_var_39 hMod (hypothesis_f hMod))
  have limit_of_frobenius_twists := h_intro_var_35 hMod twisted_period_equiv h_extra_45 (hypothesis_f hMod) h_intro_22 h_intro_44 h_intro_var_8 h_extra_46
  exact ⟨L, inferInstance, inferInstance, inferInstance, z x, hcyc, hzx,
    fun w => evaluate_at_onepoint F W p n s k κ ρ _ L z hΔ h_pow_le_pow_7 hType hκ hρ hcyc hypothesis_name w x,
    fun σ => limit_of_frobenius_twists F W p n s k κ ρ _ L z hΔ h_height_error_eq hType hκ hρ hypothesis_name σ x⟩

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
