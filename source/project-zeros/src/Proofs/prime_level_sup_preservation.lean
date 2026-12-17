module

public import Proofs.entropy_decomposition
import Proofs.step_function_valuation_join

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant

theorem normalization_structure.prime_level_sup_preservation (Z : normalization_structure) : ∃ A : matroid_structure_entropy_decomposition_determinant_3, ∀ ℓ : Nat.Primes, ∀ U ∈ A.step_family, ∀ U' ∈ A.step_family,
    A.stab_preserved_under ℓ (U ⊔ U') = A.stab_preserved_under ℓ U ⊔ A.stab_preserved_under ℓ U' := by
  have D : ∀ ℓ : Nat.Primes, Z.modular_action_structure ℓ := fun ℓ => (Z.nonempty_for_prime ℓ.2).some
  have r : ∀ P : Nat.Primes, reduction_map_structure Z.instance_construction_modular_action_jacobian (D P).T_structure_bundle (algebraic_closure_zmod P) :=
    fun P => ((D P).nonempty_embedding_exists P).some
  refine ⟨{
    toadmissible_structure_entropy_decomposition_determinant := Z.instance_construction_modular_action_jacobian
    prod := Z.prod
    dense := fun ι _ S => (Z.gen ι).ge (Set.mem_univ S)
    pl := fun ℓ => (D ℓ).T_structure_bundle.pair_equiv_fin_mul Z.rep.mass
    ball_univ := fun _ => rfl
    cross_rel := fun ℓ => (D ℓ).val_is_valuation ℓ.2
    stab_preserved_under := fun ℓ => (D ℓ).T_structure_bundle.stab_preserved_under
    uniform_avg_eq := fun _ _ => rfl
    approx_dual_basis := fun ℓ => (D ℓ).T_structure_bundle.pure
    sub_module_cond := fun ℓ => (D ℓ).T_structure_bundle.sum_submodule
    image_intersection := fun ℓ => (D ℓ).T_structure_bundle.comap
    homomorphism_commutes_with_map := fun ℓ => (D ℓ).T_structure_bundle.map
    universal_parametrization_main := fun ℓ => (D ℓ).act
    param_eq_average := fun ℓ g _ _ S => (D ℓ).action_commutes_with_submodule_map ℓ.2 g S
    unit_sub_matrix := Z.lattice_point_counting_bound_entropy_decomposition_determinant D
    res := fun P => (r P).res
    red := fun P => (r P).red
    preserves_lattice_configuration_box_element := fun P => (r P).preserves_lattice_configuration_box_element
    projection_commutes_with_F_embedding := fun P => (r P).projection_commutes_with_F_embedding
    commutes_with_action_lattice_configuration_box_element := fun P => (r P).commutes_with_action_lattice_configuration_box_element
    image_respects_direct_sum_inclusion := fun P => (r P).image_respects_direct_sum_inclusion
    image_map_matrix_compatibility := fun P => (r P).image_map_matrix_compatibility }, ?_⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact normalization_structure.modular_action_structure.D_step_join_distributes ℓ.2 (D ℓ) hx hx' a a'

end entropy_decomposition_determinant
