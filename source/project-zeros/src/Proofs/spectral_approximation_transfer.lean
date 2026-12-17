module

public import Proofs.spectral_approximation_property
public import Proofs.fiber_decomposition_bound
public import Proofs.galois_module_lifting
public import Proofs.field_structure_property

@[expose] public section

noncomputable section

namespace spectral_character_approximation

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem field_property_transfer_spectral_character_approximation (hw : additive_combinatorics_sieve.Field.field_galois_approximation.unbounded_heights_exist L) (hq : main_sieve_bound_statement)
    (hD : Nonempty (analytic_input_data (additive_combinatorics_sieve.arith_frob_density L))) : group_action_approximation_property (additive_combinatorics_sieve.arith_frob_density L) :=
  field_extension_property_spectral_character_approximation L hw hq
    (fiber_decomposition_bound_under_field_hypotheses L (galois_number_field_instance L) matroid_extension.property_holds_approximation_and_galois_module_lifting (field_structure_implies_property (additive_combinatorics_sieve.galois_sum_multiplicative L) hD))

end spectral_character_approximation
