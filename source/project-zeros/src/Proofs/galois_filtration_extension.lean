module
public import Proofs.matroid_field_bridge
public import Proofs.mollifier_step_functions

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

def descent_target_property {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] (b : Module.Basis D ℚ L) (A : matroid_structure_entropy_decomposition_determinant_3)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) : Prop :=
  ∀ a : L, S.map (basis_matrix_lift b (a • (1 : Matrix κ κ L))) ≤ S

abbrev place_type_measure_minkowski_constructions (L : Type) [Field L] [NumberField L] : Type := {p : Pair (𝓞 L) // good_function_structure_probabilistic_independence_bounds L p.P}

structure Ext (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] where
  D : Type
  [linear_combination_derivatives_root_height_bounds_3 : Fintype D]
  [lifted_derivation : DecidableEq D]
  ω : Module.Basis D ℤ (𝓞 L)
  b : Module.Basis D ℚ L
  b_eq : ∀ j, b j = (ω j : L)
  A : matroid_structure_entropy_decomposition_determinant_3
  deg : entropy_structure A
  f_prime_additive : deg.good_curve_structure 2000
  exact : sup_preservation_prop A
  frob : frobenius_compatible A
  W : admissible_structure_entropy_decomposition_determinant L
  dense : ∀ (κ : Type) [Fintype κ] (S : W.M.Sub κ), ∀ ε > 0, ∃ S', W.sub_module_closure_inductive S' ∧ valued_lattice.D1_lt_d S S' < ε
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (W.M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  log_cubed_map : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), finite_strict_complete_distance.is_pow_of_succ (e κ S) = Fintype.card D * finite_strict_complete_distance.is_pow_of_succ S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (basis_matrix_lift b t)
  filter_extension : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.preimage_2 t) = (e κ' S).preimage_2 (basis_matrix_lift b t)
  filter_ext_surj : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), descent_target_property b A S → ∃ S', e κ S' = S
  equiv_invariant_under_linear_map : ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  poly_eq_of_sum_type : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : D => U
  step_agree : ∀ (x : path_x pair_index_type_entropy_decomposition_determinant) (a : ℝ), x.is_admissible_path_admissible_path_inner_product → (W.F x).step a = ext Unit ((A.F x).step a)
  e_of_wide_module_is_full : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), W.sub_module_closure_inductive S → A.sub_module_closure_inductive (e κ S)
  ext_of_full_module_is_wide_full : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.sub_module_closure_inductive U → W.sub_module_closure_inductive (ext κ U)
  gal_action_on_points : (L ≃ₐ[ℚ] L) → ∀ (κ : Type) [Fintype κ], W.M.Sub κ → W.M.Sub κ
  ext_automorphism_action : ∀ (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    e κ (gal_action_on_points σ κ S) = (e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ)
  scalar : ∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
    A.prime_local_relation_measure ℓ (basis_matrix_lift ω (a • (1 : Matrix κ κ (𝓞 L)))) (e κ S) =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (finite_strict_complete_distance.is_pow_of_succ S)
  commutes_with_action_lattice_configuration_box_element : ∀ (P : Nat.Primes), good_function_structure_probabilistic_independence_bounds L P → ∀ (ι : 𝓞 L →+* algebraic_closure_zmod P) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : W.M.Sub κ), (A.red P (e κ ((W.act.hom g).app κ S))).map (basis_ring_hom_matrix ω ι κ) =
      ((A.res P).act.hom g).app κ ((A.red P (e κ S)).map (basis_ring_hom_matrix ω ι κ))
  image_respects_direct_sum_inclusion : ∀ (P : Nat.Primes), good_function_structure_probabilistic_independence_bounds L P → ∀ (ι : 𝓞 L →+* algebraic_closure_zmod P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (S : W.M.Sub κ) (S' : W.M.Sub κ'),
    (A.red P (e (κ ⊕ κ') (S.sum_submodule S'))).map (basis_ring_hom_matrix ω ι (κ ⊕ κ')) =
      ((A.red P (e κ S)).map (basis_ring_hom_matrix ω ι κ)).sum_submodule ((A.red P (e κ' S')).map (basis_ring_hom_matrix ω ι κ'))
  image_map_matrix_compatibility : ∀ (P : Nat.Primes), good_function_structure_probabilistic_independence_bounds L P → ∀ (ι : 𝓞 L →+* algebraic_closure_zmod P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
    ((A.red P (e κ S)).map (basis_ring_hom_matrix ω ι κ)).map (t.map ι) ≤ (A.red P (e κ' (S.map (toF t)))).map (basis_ring_hom_matrix ω ι κ')
  red_ext_eq : ∀ (P : Nat.Primes), good_function_structure_probabilistic_independence_bounds L P → ∀ (ι : 𝓞 L →+* algebraic_closure_zmod P) (U : A.M.Sub Unit),
    (A.red P (e Unit (ext Unit U))).map (basis_ring_hom_matrix ω ι Unit) = A.red P U

attribute [instance] Ext.linear_combination_derivatives_root_height_bounds_3 Ext.lifted_derivation

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def normalized_degree {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : ℝ := h.deg.deg (h.e κ S) / Fintype.card h.D

def finite_step_range_condition (y : h.W.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, h.W.sub_module_closure_inductive (y.step a)

def normalized_log_norm_field_ext_galois_submodule (p : place_type_measure_minkowski_constructions L) : ℝ := Real.log (p.1.P : ℕ) / Fintype.card h.D

end Ext

structure masking_structure (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends Ext L where
  block_diagonal_matrix_house_bound_infrastructure : ∀ p : place_type_measure_minkowski_constructions L, field_bridge_data L (𝓞 L) W.M p.1.P p.1.ker_2
  res : ∀ p : place_type_measure_minkowski_constructions L, reduction_data_field_valuation_galois (block_diagonal_matrix_house_bound_infrastructure p) p.1.ι (A.res p.1.P).M
  truncation_pointwise_compatibility : ∀ (p : place_type_measure_minkowski_constructions L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    (res p).red S = (A.red p.1.P (e κ S)).map (basis_ring_hom_matrix ω p.1.ι κ)
  universal_parametrization_main : ∀ p : place_type_measure_minkowski_constructions L, (block_diagonal_matrix_house_bound_infrastructure p).T.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)
  action_commutes_with_submodule_map : ∀ (p : place_type_measure_minkowski_constructions L) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    (universal_parametrization_main p).app g ((block_diagonal_matrix_house_bound_infrastructure p).stab_preserved_under S) = (block_diagonal_matrix_house_bound_infrastructure p).stab_preserved_under ((W.act.hom g).app κ S)
  equivariant_iso_map_commute : ∀ (p : place_type_measure_minkowski_constructions L) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)),
    ∀ S ∈ (block_diagonal_matrix_house_bound_infrastructure p).T.C κ, (universal_parametrization_main p).app g ((block_diagonal_matrix_house_bound_infrastructure p).entropy_dual_of t S) = (block_diagonal_matrix_house_bound_infrastructure p).entropy_dual_of t ((universal_parametrization_main p).app g S)
  avg_sup_additive : ∀ (p : place_type_measure_minkowski_constructions L), ∀ U ∈ W.step_family, ∀ U' ∈ W.step_family, (block_diagonal_matrix_house_bound_infrastructure p).stab_preserved_under (U ⊔ U') = (block_diagonal_matrix_house_bound_infrastructure p).stab_preserved_under U ⊔ (block_diagonal_matrix_house_bound_infrastructure p).stab_preserved_under U'
  quadratic_form_expansion_commutator_idempotent_and_matrix_bounds : ∀ (P : Nat.Primes) (s : Finset (place_type_measure_minkowski_constructions L)), (∀ p ∈ s, p.1.P = P) →
    ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
      ∑ p ∈ s, (block_diagonal_matrix_house_bound_infrastructure p).delta_i t S ≤ A.prime_local_relation_measure P (basis_matrix_lift ω t) (e κ S)

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

def pair_equiv_fin_mul (p : place_type_measure_minkowski_constructions L) : theory_with_continuous_lub (h.W.M.Sub Unit) := (h.block_diagonal_matrix_house_bound_infrastructure p).pair_equiv_fin_mul

def field_map (p : place_type_measure_minkowski_constructions L) (y : h.W.M.F) : (h.A.res p.1.P).M.F := (h.res p).field_map y

end masking_structure

end additive_combinatorics_sieve.Field
