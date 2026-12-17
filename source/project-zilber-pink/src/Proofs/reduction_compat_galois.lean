module
public import Proofs.restriction_group_action
public import Proofs.submodule_span_reduction
public import Proofs.lattice_basis_change
public import Proofs.submodule_index_map_distrib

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

theorem reduction_compat_properties (hb : ∀ j, b j = (ω j : L)) (P : Nat.Primes) (ι : 𝓞 L →+* algebraic_closure_zmod P) :
    (∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] [DecidableEq κ] (S : proj_omega_action.W.M.Sub κ),
      proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι ((proj_omega_action.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι S)) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : proj_omega_action.W.M.Sub κ)
      (S' : proj_omega_action.W.M.Sub κ'), proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι (S.sum_submodule S') = (proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι S).sum_submodule (proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι S')) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
      (S : proj_omega_action.W.M.Sub κ), (proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι S).map (t.map ι) ≤ proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι (S.map (toF t))) ∧
    ∀ U : A.M.Sub Unit, proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι (proj_omega_action.ext Unit U) = A.red P U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g κ _ _ S
    exact proj_omega_action.restriction_commutes_with_group_action ω ι g S
  · intro κ κ' _ _ _ _ S S'
    exact proj_omega_action.sum_distrib ω ι hb S S'
  · intro κ κ' _ _ _ _ t S
    exact proj_omega_action.red_map_le_of_sub_le ω ι hb t S
  · intro U
    exact proj_omega_action.ext_reduction_compatibility ω ι U

end filter_extension_data

end additive_combinatorics_sieve.Field
