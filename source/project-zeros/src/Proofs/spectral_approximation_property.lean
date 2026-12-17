module

public import Proofs.spectral_character_approximation_2
public import Proofs.field_ext_integral_property
public import Proofs.galois_field_instances

@[expose] public section

noncomputable section

namespace spectral_character_approximation

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem field_extension_property_spectral_character_approximation (hw : additive_combinatorics_sieve.Field.field_galois_approximation.unbounded_heights_exist L) (hq : main_sieve_bound_statement) (hl : fiber_decomposition_bound_statement L) :
    group_action_approximation_property (additive_combinatorics_sieve.arith_frob_density L) :=
  field_extension_integral_element_property L hw (galois_number_field_instance L) (holds_spectral_character_approximation_3 L hq (galois_number_field_instance L)) hl

end spectral_character_approximation
