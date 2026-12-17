module
public import Proofs.galois_lattice_correspondence
public import Proofs.basis_matrix_lift_properties

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace lattice_homomorphism_structure
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : matroid_structure_entropy_decomposition_determinant_3} (proj_omega_action : lattice_homomorphism_structure L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* algebraic_closure_zmod P)

theorem restriction_commutes_with_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (S : proj_omega_action.W.M.Sub κ) :
    proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι ((proj_omega_action.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι S) := by
  simp only [lattice_homomorphism_structure.reduce_submodule_mod_p_field_valuation_galois]
  rw [proj_omega_action.equiv_invariant_under_linear_map, A.commutes_with_action_lattice_configuration_box_element, ((A.res P).act.hom g).graded_component_homomorphism_compat]

end lattice_homomorphism_structure

end additive_combinatorics_sieve.Field
