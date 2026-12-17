module
public import Proofs.germ_derivations_valuation
import Proofs.germ_monotonicity
import Proofs.field_element_properties
import Proofs.derivation_vanishing
import Proofs.germ_transcendence_implication
import Proofs.option_equiv_coefficients
import Proofs.monomial_complement_elim
import Proofs.deoption_derivative_perturbation
import Proofs.derivation_chain_rule
import Proofs.roth_theorem_polynomial_conditions
import Proofs.size_log_monotonicity
import Proofs.coefficient_size_bounds

@[expose] public section

namespace bounded_height_framework_2.V.height_bound_roth_theorem

theorem germ_closure_properties_height_bound_roth_theorem_3 : chain_to_height_bound_roth_theorem_3 := by
  intro h_intro_38 h_intro_63 F _ _ 𝒢 a X L
  have exp_nilpotent_intertiner := another_implication_step_holds h_intro_38
  have coefficients_realizable_as_mvpolynomials := main_implication_step_theorem h_intro_63
  refine ⟨fun X' L' f h₁ h₂ h₃ hf ↦ germ_monotonicity_holds F 𝒢 X L X' L' f h₁ h₂ h₃ hf,
    fun hX ↦ germ_generators_assembly F 𝒢 X L hX, exp_nilpotent_intertiner F 𝒢,
    fun ι _ y P h₁ h₂ h₃ h₄ h₅ h₆ ↦ coefficients_realizable_as_mvpolynomials F 𝒢 a X L ι y P h₁ h₂ h₃ h₄ h₅ h₆, ?_,
    fun f v h₁ h₂ h₃ ↦ main_theorem_placeholder_height_bound_roth_theorem germ_monotonicity_holds germ_generators_assembly exp_nilpotent_intertiner coefficients_realizable_as_mvpolynomials optionEquivLeft_module
      germ_inverse_preserves_predicate germ_perturbation_existence_main_result derivation_chain_rule_instance_height_bound_roth_theorem F 𝒢 a X L f v h₁ h₂ h₃, ?_⟩
  · intro f hR hf
    have hX : 1 ≤ X := le_trans (by norm_num) hR.2.2.1
    have kernel_nonzero := optionEquivLeft_module F 𝒢 a X L f hR hf
    exact ⟨kernel_nonzero, germ_inverse_preserves_predicate F 𝒢 X L f hX hf kernel_nonzero⟩
  · intro L' J hD
    refine ⟨(bound_propagation_under_substitution_height_bound_roth_theorem_2 F 𝒢 a X L L' J hD).1, fun a₁ L₁ L₁' h₁ h₂ h₃ ↦
      ⟨fun h₄ ↦ (bound_propagation_under_substitution_height_bound_roth_theorem_2 F 𝒢 a X L L' J hD).2 a₁ L₁ L₁' h₁ h₂ h₃ h₄,
        fun k hk ↦ (vanishing_from_bound_condition_main F 𝒢 a X L L' J hD a₁ L₁ k h₁ h₂).1 hk,
        fun k hk ↦ (vanishing_from_bound_condition_main F 𝒢 a X L L' J hD a₁ L₁ k h₁ h₂).2 hk⟩⟩

end bounded_height_framework_2.V.height_bound_roth_theorem
