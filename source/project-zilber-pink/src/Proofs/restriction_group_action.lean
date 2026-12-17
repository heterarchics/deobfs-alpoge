module
public import Proofs.galois_lattice_correspondence
public import Proofs.basis_matrix_lift_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace filter_extension_data
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : matroid_structure_entropy_decomposition_determinant_3} (proj_omega_action : filter_extension_data L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* algebraic_closure_zmod P)

theorem restriction_commutes_with_group_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (S : proj_omega_action.W.M.Sub κ) :
    proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι ((proj_omega_action.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι S) := by
  simp only [filter_extension_data.reduce_submodule_mod_p_field_valuation_galois]
  rw [proj_omega_action.equiv_invariant_under_linear_map, A.commutes_with_action_lattice_configuration_box_element, ((A.res P).act.hom g).eval_map_commutes_group_action_estimates]

end filter_extension_data

end additive_combinatorics_sieve.Field
