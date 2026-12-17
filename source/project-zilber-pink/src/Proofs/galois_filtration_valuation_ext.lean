module
public import Proofs.matroid_field_bridge
public import Proofs.sieve_truncated_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

def filter_structure_shift_lift_convexity {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] (b : Module.Basis D ℚ L) (A : matroid_structure_entropy_decomposition_determinant_3)
    {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)) : Prop :=
  ∀ a : L, S.map (at_4 b (a • (1 : Matrix κ κ L))) ≤ S

abbrev transcendental_witness (L : Type) [Field L] [NumberField L] : Type := {p : Pair (𝓞 L) // good_function_structure_probabilistic_independence_bounds L p.P}

structure Ext (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] where
  D : Type
  [weighted_derivative_combination : Fintype D]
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
  log_cubed_map : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), finite_strict_complete_distance.theta_log_map (e κ S) = Fintype.card D * finite_strict_complete_distance.theta_log_map S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (at_4 b t)
  filter_extension : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.preimage_2 t) = (e κ' S).preimage_2 (at_4 b t)
  filter_ext_surj : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), filter_structure_shift_lift_convexity b A S → ∃ S', e κ S' = S
  equiv_invariant_under_linear_map : ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  poly_eq_of_sum_type : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : D => U
  step_agree : ∀ (x : path_x pair_index_type_entropy_decomposition_determinant) (a : ℝ), x.exact_normal_structure → (W.F x).step a = ext Unit ((A.F x).step a)
  free_implies_ext_free : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), W.sub_module_closure_inductive S → A.sub_module_closure_inductive (e κ S)
  ext_free_implies_free : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.sub_module_closure_inductive U → W.sub_module_closure_inductive (ext κ U)
  p_adic_main_theorem : (L ≃ₐ[ℚ] L) → ∀ (κ : Type) [Fintype κ], W.M.Sub κ → W.M.Sub κ
  ext_automorphism_action : ∀ (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    e κ (p_adic_main_theorem σ κ S) = (e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ galois_action_matrix_field_valuation_galois b σ)
  scalar : ∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
    A.local_relation_at_prime ℓ (at_4 ω (a • (1 : Matrix κ κ (𝓞 L)))) (e κ S) =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (finite_strict_complete_distance.theta_log_map S)
  commutes_with_action_lattice_configuration_box_element : ∀ (P : Nat.Primes), good_function_structure_probabilistic_independence_bounds L P → ∀ (ι : 𝓞 L →+* algebraic_closure_zmod P) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : W.M.Sub κ), (A.red P (e κ ((W.act.hom g).app κ S))).map (basis_ring_hom_matrix ω ι κ) =
      ((A.res P).act.hom g).app κ ((A.red P (e κ S)).map (basis_ring_hom_matrix ω ι κ))
  dual_map_preserves_submodule_join : ∀ (P : Nat.Primes), good_function_structure_probabilistic_independence_bounds L P → ∀ (ι : 𝓞 L →+* algebraic_closure_zmod P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (S : W.M.Sub κ) (S' : W.M.Sub κ'),
    (A.red P (e (κ ⊕ κ') (S.sum_submodule S'))).map (basis_ring_hom_matrix ω ι (κ ⊕ κ')) =
      ((A.red P (e κ S)).map (basis_ring_hom_matrix ω ι κ)).sum_submodule ((A.red P (e κ' S')).map (basis_ring_hom_matrix ω ι κ'))
  image_map_matrix_compatibility : ∀ (P : Nat.Primes), good_function_structure_probabilistic_independence_bounds L P → ∀ (ι : 𝓞 L →+* algebraic_closure_zmod P) {κ κ' : Type} [Fintype κ] [Fintype κ']
    [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
    ((A.red P (e κ S)).map (basis_ring_hom_matrix ω ι κ)).map (t.map ι) ≤ (A.red P (e κ' (S.map (toF t)))).map (basis_ring_hom_matrix ω ι κ')
  red_ext_eq : ∀ (P : Nat.Primes), good_function_structure_probabilistic_independence_bounds L P → ∀ (ι : 𝓞 L →+* algebraic_closure_zmod P) (U : A.M.Sub Unit),
    (A.red P (e Unit (ext Unit U))).map (basis_ring_hom_matrix ω ι Unit) = A.red P U

attribute [instance] Ext.weighted_derivative_combination Ext.lifted_derivation

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def normalized_degree {κ : Type} [Fintype κ] (S : h.W.M.Sub κ) : ℝ := h.deg.deg (h.e κ S) / Fintype.card h.D

def finite_step_range_condition (y : h.W.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, h.W.sub_module_closure_inductive (y.step a)

def normalized_log_norm_field_ext_galois_submodule (p : transcendental_witness L) : ℝ := Real.log (p.1.P : ℕ) / Fintype.card h.D

end Ext

structure masking_structure (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends Ext L where
  fromBlocks_2 : ∀ p : transcendental_witness L, field_bridge_data L (𝓞 L) W.M p.1.P p.1.ker_2
  res : ∀ p : transcendental_witness L, reduction_data_field_valuation_galois (fromBlocks_2 p) p.1.ι (A.res p.1.P).M
  truncation_pointwise_compatibility : ∀ (p : transcendental_witness L) {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ),
    (res p).red S = (A.red p.1.P (e κ S)).map (basis_ring_hom_matrix ω p.1.ι κ)
  universal_parametrization_main : ∀ p : transcendental_witness L, (fromBlocks_2 p).T.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant)
  equivariance_under_rank_preserving_action : ∀ (p : transcendental_witness L) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    (universal_parametrization_main p).app g ((fromBlocks_2 p).conjugate_tau S) = (fromBlocks_2 p).conjugate_tau ((W.act.hom g).app κ S)
  equivariant_iso_map_commute : ∀ (p : transcendental_witness L) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)),
    ∀ S ∈ (fromBlocks_2 p).T.C κ, (universal_parametrization_main p).app g ((fromBlocks_2 p).graph_is_open t S) = (fromBlocks_2 p).graph_is_open t ((universal_parametrization_main p).app g S)
  avg_sup_additive : ∀ (p : transcendental_witness L), ∀ U ∈ W.step_family, ∀ U' ∈ W.step_family, (fromBlocks_2 p).conjugate_tau (U ⊔ U') = (fromBlocks_2 p).conjugate_tau U ⊔ (fromBlocks_2 p).conjugate_tau U'
  quadratic_form_expansion_commutator_idempotent_and_matrix_bounds : ∀ (P : Nat.Primes) (s : Finset (transcendental_witness L)), (∀ p ∈ s, p.1.P = P) →
    ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : W.M.Sub κ),
      ∑ p ∈ s, (fromBlocks_2 p).delta_i t S ≤ A.local_relation_at_prime P (at_4 ω t) (e κ S)

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

def valuation_subring_from_prime_ideal_valuation_galois_descent (p : transcendental_witness L) : theory_with_continuous_lub (h.W.M.Sub Unit) := (h.fromBlocks_2 p).valuation_subring_from_prime_ideal_valuation_galois_descent

def field_map (p : transcendental_witness L) (y : h.W.M.F) : (h.A.res p.1.P).M.F := (h.res p).field_map y

end masking_structure

end additive_combinatorics_sieve.Field
