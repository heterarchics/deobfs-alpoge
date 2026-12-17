module
public import Proofs.witt_vector_rat_approx

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

structure filter_extension_data (L : Type) [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) (A : matroid_structure_entropy_decomposition_determinant_3) where
  W : admissible_structure_entropy_decomposition_determinant L
  e : ∀ (κ : Type) [Fintype κ], BoundedLatticeHom (W.M.Sub κ) (A.M.Sub (κ × D))
  e_inj : ∀ (κ : Type) [Fintype κ], Function.Injective (e κ)
  log_cubed_map : ∀ {κ : Type} [Fintype κ] (S : W.M.Sub κ), finite_strict_complete_distance.theta_log_map (e κ S) = Fintype.card D * finite_strict_complete_distance.theta_log_map S
  e_map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ),
    e κ' (S.map t) = (e κ S).map (at_4 b t)
  filter_extension : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ L) (S : W.M.Sub κ'),
    e κ (S.preimage_2 t) = (e κ' S).preimage_2 (at_4 b t)
  e_map_scalar_matrix_le : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : W.M.Sub κ), filter_structure_shift_lift_convexity b A (e κ S)
  filter_ext_surj : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (S : A.M.Sub (κ × D)), filter_structure_shift_lift_convexity b A S → ∃ S', e κ S' = S
  equiv_invariant_under_linear_map : ∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] (S : W.M.Sub κ),
    e κ ((W.act.hom g).app κ S) = (A.act.hom g).app (κ × D) (e κ S)
  ext : ∀ (κ : Type) [Fintype κ], A.M.Sub κ →o W.M.Sub κ
  poly_eq_of_sum_type : ∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), e κ (ext κ U) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : D => U
  step_agree : ∀ (x : path_x pair_index_type_entropy_decomposition_determinant) (a : ℝ), x.exact_normal_structure → (W.F x).step a = ext Unit ((A.F x).step a)

def filter_extension_data.reduce_submodule_mod_p_field_valuation_galois {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : matroid_structure_entropy_decomposition_determinant_3} (proj_omega_action : filter_extension_data L b A) (ω : Module.Basis D ℤ (𝓞 L)) {P : Nat.Primes}
    (ι : 𝓞 L →+* algebraic_closure_zmod P) {κ : Type} [Fintype κ] [DecidableEq κ] (S : proj_omega_action.W.M.Sub κ) : (A.res P).M.Sub κ :=
  (A.red P (proj_omega_action.e κ S)).map (basis_ring_hom_matrix ω ι κ)

def galois_lattice_correspondence_property : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : matroid_structure_entropy_decomposition_determinant_3)
    (ω : Module.Basis (Fin (Module.finrank ℚ L)) ℤ (𝓞 L)),
    ∃ b : Module.Basis (Fin (Module.finrank ℚ L)) ℚ L, (∀ j, b j = (ω j : L)) ∧ ∃ proj_omega_action : filter_extension_data L b A,
      (∀ {κ : Type} [Fintype κ] (S : proj_omega_action.W.M.Sub κ), proj_omega_action.W.sub_module_closure_inductive S → A.sub_module_closure_inductive (proj_omega_action.e κ S)) ∧
      (∀ {κ : Type} [Fintype κ] (U : A.M.Sub κ), A.sub_module_closure_inductive U → proj_omega_action.W.sub_module_closure_inductive (proj_omega_action.ext κ U)) ∧
      (∀ {κ : Type} [Fintype κ] (S : proj_omega_action.W.M.Sub κ), ∀ ε > 0, ∃ S', proj_omega_action.W.sub_module_closure_inductive S' ∧ valued_lattice.D1_lt_d S S' < ε) ∧
      (∀ (ℓ : Nat.Primes) {κ : Type} [Fintype κ] [DecidableEq κ] (S : proj_omega_action.W.M.Sub κ) (a : 𝓞 L), a ≠ 0 →
        A.local_relation_at_prime ℓ (at_4 ω (a • (1 : Matrix κ κ (𝓞 L)))) (proj_omega_action.e κ S) =
          (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (finite_strict_complete_distance.theta_log_map S)) ∧
      ∀ (P : Nat.Primes), good_function_structure_probabilistic_independence_bounds L P → ∀ ι : 𝓞 L →+* algebraic_closure_zmod P,
        (∀ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {κ : Type} [Fintype κ] [DecidableEq κ] (S : proj_omega_action.W.M.Sub κ),
          proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι ((proj_omega_action.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι S)) ∧
        (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : proj_omega_action.W.M.Sub κ)
          (S' : proj_omega_action.W.M.Sub κ'), proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι (S.sum_submodule S') = (proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι S).sum_submodule (proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι S')) ∧
        (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
          (S : proj_omega_action.W.M.Sub κ), (proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι S).map (t.map ι) ≤ proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι (S.map (toF t))) ∧
        ∀ U : A.M.Sub Unit, proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι (proj_omega_action.ext Unit U) = A.red P U

end additive_combinatorics_sieve.Field
