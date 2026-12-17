import Proofs.galois_lfunction_transcendence
import Proofs.spectral_character_approx_3
import Proofs.hecke_character_transfer

namespace spectral_character_approximation.Classical

theorem dedekind_zeta_rh_from_generalized_rh (h_poly_identity : additive_combinatorics_sieve.generalized_rh_at_half) : dedekind_zeta_rh :=
  corollary_from_main_hypotheses invariant_function_structure.weighted_family.target_structure_instance_1 h_poly_identity

theorem artin_conjecture_from_generalized_rh (h_poly_identity : additive_combinatorics_sieve.generalized_rh_at_half) : artin_l_function_conjecture_full_spectral_character_approximation :=
  main_result_composite_spectral_character_approximation holds_spectral_character_approximation_2 invariant_function_structure.weighted_family.target_structure_instance_2 invariant_function_structure.weighted_family.target_structure_instance_1 invariant_function_structure.weighted_family.target_structure_instance_3 h_poly_identity

theorem galois_L_function_property_from_generalized_rh (h_poly_identity : additive_combinatorics_sieve.generalized_rh_at_half)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (analytic_input_data (additive_combinatorics_sieve.arith_frob_density L)) → group_action_approximation_property (additive_combinatorics_sieve.arith_frob_density L)) :
    galois_rep_L_function_property_spectral_character_approximation :=
  main_result_spectral_character_approximation_3 holds_spectral_character_approximation_2 invariant_function_structure.weighted_family.target_structure_instance_2 invariant_function_structure.weighted_family.target_structure_instance_1 invariant_function_structure.weighted_family.target_structure_instance_3 h_poly_identity hQ

theorem simplified_artin_conjecture_from_generalized_rh (h_poly_identity : additive_combinatorics_sieve.generalized_rh_at_half)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (analytic_input_data (additive_combinatorics_sieve.arith_frob_density L)) → group_action_approximation_property (additive_combinatorics_sieve.arith_frob_density L)) :
    artin_l_function_conjecture_simplified :=
  main_result_spectral_character_approximation_2 holds_spectral_character_approximation_2 invariant_function_structure.weighted_family.target_structure_instance_2 invariant_function_structure.weighted_family.target_structure_instance_1 invariant_function_structure.weighted_family.target_structure_instance_3 h_poly_identity hQ

theorem irreducible_galois_L_function_from_generalized_rh (h_poly_identity : additive_combinatorics_sieve.generalized_rh_at_half)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (analytic_input_data (additive_combinatorics_sieve.arith_frob_density L)) → group_action_approximation_property (additive_combinatorics_sieve.arith_frob_density L)) :
    irreducible_galois_rep_L_function_property :=
  main_result_spectral_character_approximation_4 holds_spectral_character_approximation_2 invariant_function_structure.weighted_family.target_structure_instance_2 invariant_function_structure.weighted_family.target_structure_instance_1 invariant_function_structure.weighted_family.target_structure_instance_3 h_poly_identity hQ

end spectral_character_approximation.Classical
