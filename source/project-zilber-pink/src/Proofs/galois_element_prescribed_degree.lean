module
public import Proofs.witt_vector_rat_approx
public import Proofs.galois_lattice_correspondence
public import Proofs.galois_extension_existence
public import Proofs.prime_ideal_local_factors
public import Proofs.equivariant_iso_commute

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NumberField
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

theorem galois_field_element_existence_with_prescribed_degree (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : matroid_structure_entropy_decomposition_determinant_3) (deg : entropy_structure A)
    (f_prime_additive : deg.good_curve_structure 2000) (exact : sup_preservation_prop A) (frob : frobenius_compatible A) (input : galois_lattice_correspondence_property) :
    ∃ h : masking_structure L, h.A = A ∧ HEq h.deg deg := by
  classical
  obtain ⟨E, hA, total_coeff_degree⟩ := Ext.grothendieck_group_surj_of L A deg f_prime_additive exact frob input
  refine ⟨{ toExt := E
            fromBlocks_2 := E.ext_local_ring_construction
            res := E.ext_module_construction
            truncation_pointwise_compatibility := ?_
            universal_parametrization_main := fun p => (E.ext_prime_ideal_witness p).a
            equivariance_under_rank_preserving_action := ?_
            equivariant_iso_map_commute := ?_
            avg_sup_additive := ?_
            quadratic_form_expansion_commutator_idempotent_and_matrix_bounds := fun P s hs {_ _} _ _ t S => E.sum_local_factors_bound P s hs t S }, hA, total_coeff_degree⟩
  · intro p κ _ _ S
    exact E.sub_congruence_independent_of_decidable_eq p.1.ι _ _ S
  · intro p g κ _ S
    exact E.map_commutes_with_group_action_field_ext_galois_submodule p (E.ext_prime_ideal_witness p).reduction_data (E.ext_prime_ideal_witness p).ε (E.ext_prime_ideal_witness p).hε (E.ext_prime_ideal_witness p).epsilon_minus_one_mem (E.ext_prime_ideal_witness p).hε0
      (E.ext_prime_ideal_witness p).hu (E.ext_prime_ideal_witness p).hu' (E.ext_prime_ideal_witness p).hcard (E.ext_prime_ideal_witness p).a (E.ext_prime_ideal_witness p).ha g S
  · intro p g κ κ' _ _ t S hS
    exact field_reduction_structure.equivariant_iso_map_commute (E.ext_prime_ideal_witness p).reduction_data (E.A.universal_parametrization_main p.1.P) (E.ext_prime_ideal_witness p).a (E.ext_prime_ideal_witness p).ha g t S hS
  · intro p U hU U' hU'
    exact E.map_preserves_sup_field_ext_galois_submodule p (E.ext_prime_ideal_witness p).reduction_data (E.ext_prime_ideal_witness p).ε (E.ext_prime_ideal_witness p).hε (E.ext_prime_ideal_witness p).epsilon_minus_one_mem (E.ext_prime_ideal_witness p).hε0
      (E.ext_prime_ideal_witness p).hu (E.ext_prime_ideal_witness p).hu' (E.ext_prime_ideal_witness p).hcard U U' hU hU'

end additive_combinatorics_sieve.Field
