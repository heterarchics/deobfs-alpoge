import Proofs.degree_finrank_bounds
import Proofs.transcendence_basis_valuation
set_option autoImplicit false
namespace transcendence_main_conjectures.dvr_valuation_independence.S
open Set IntermediateField
theorem algebraic_closing_transfer_result (monomial_weight : derivation_approximation_framework.valuation_subring_existence_derivation_approximation_framework) (valuation_extension_property_instance : derivation_approximation_framework.valuation_extension_property_derivation_approximation_framework) (reduction_map_adjoin_preserved : derivation_approximation_framework.height_multiplicative_transcendence_main_conjectures) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (linear_form_in_pi_rho : derivation_approximation_framework.valuation_ring_extension_property_derivation_approximation_framework) : transcendence_main_conjectures.S.algebraic_closing_transfer := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ fg fr π ρ σ _ _ _ β i p η w w' top le n independent_2 le_add_dup _ gt
  have : IsScalarTower k (adjoin F (range w')) L := .of_algebraMap_eq fun _ => rfl
  exact abs_approximability monomial_weight valuation_extension_property_instance reduction_map_adjoin_preserved sub linear_form_in_pi_rho fg fr top (fun P e => RingHom.mem_ker.1 (le (RingHom.mem_ker.2 e))) (derivation_approximation_framework.valuation_transcendence_adjoin_properties.gen w')
    (fun O u m h o => mk_word u m β (fun l => h (i (some o) l)) (fun l => h (i none l)) n) independent_2 (fun q => le_add_dup (q.map' (f := (adjoin F (range w')).val) Subtype.val_injective)) gt
end transcendence_main_conjectures.dvr_valuation_independence.S
