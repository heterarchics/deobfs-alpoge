module
public import Proofs.relative_measure_valuation

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

structure lattice_embedding_structure (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : matroid_structure_entropy_decomposition_determinant_3) where
  M : finite_strict_complete_distance.{0} L
  mass : M.top_val = 1
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  log_cubed_map : ∀ {κ : Type} [Fintype κ] (S : M.Sub κ), finite_strict_complete_distance.is_pow_of_succ (e κ S) = Fintype.card D * finite_strict_complete_distance.is_pow_of_succ S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : M.Sub κ),
    e κ' (S.map t) = (e κ S).map (basis_matrix_lift b t)
  filter_extension : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : M.Sub κ'),
    e κ (S.preimage_2 t) = (e κ' S).preimage_2 (basis_matrix_lift b t)
  e_map_scalar_matrix_le : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : M.Sub κ), descent_target_property b A (e κ S)
  filter_ext_surj : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), descent_target_property b A S → ∃ S', e κ S' = S

theorem lattice_embedding_structure.omega_S_nonempty (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : matroid_structure_entropy_decomposition_determinant_3) : Nonempty (lattice_embedding_structure L b A) := by
  exact ⟨⟨function_space_module.mk_valuation_strict b A, function_space_module.valuation_of_top_is_one,
    fun κ _ => function_space_module.bounded_lattice_hom_from_sub κ, fun _ _ => function_space_module.lift_is_injective_function_space_module,
    fun S => function_space_module.weight_scales_by_card_D S, fun t S => function_space_module.support_map_matrix t S,
    fun t S => function_space_module.support_comap_matrix t S, fun S => function_space_module.support_satisfies_condition S,
    fun S h => ⟨function_space_module.mk_sub_from_condition S h, function_space_module.support_mk_inv S h⟩⟩⟩

end additive_combinatorics_sieve.Field
