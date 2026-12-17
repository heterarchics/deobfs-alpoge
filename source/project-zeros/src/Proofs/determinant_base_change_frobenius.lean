module

public import Proofs.entropy_decomposition
public import Proofs.frobenius_base_change_identity
import Proofs.step_function_valuation_join
import Proofs.lattice_isometry_transfer
import Proofs.submodule_transfer_map

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

section section_name
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem base_change_matrix_map {ι κ : Type} (t : Matrix κ ι ℤ) : (matrix_map_int_to_ring K t).map (algebraMap K K') = matrix_map_int_to_ring K' t := by
  ext k i
  simp

namespace finite_strict_complete_distance.BaseChange
variable {M : finite_strict_complete_distance.{0} K} {N : finite_strict_complete_distance.{0} K'} (B : finite_strict_complete_distance.BaseChange M N) {ι : Type} [Fintype ι]

private def valuation_at_height_one (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

private theorem submodule_base_change_rel_preserved (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [rel_eq_ofReal_rel, valued_lattice.rel, val_unfold, ← InfHomClass.map_inf, B.log_cubed_bound_app]
end finite_strict_complete_distance.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem admissible_structure_entropy_decomposition_determinant.base_change_action_compatibility (A : admissible_structure_entropy_decomposition_determinant K) {N : finite_strict_complete_distance.{0} K'} (B : finite_strict_complete_distance.BaseChange A.M N)
    {b : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.transfer_structure_data N (B.valuation_at_height_one Unit) b where
  is_pow_of_succ := B.log_cubed_bound_app Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.log_cubed_bound_app Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id


end section_name

theorem reduction_map_structure.frobenius_preserves_determinant_mod_p (P : Nat.Primes) [Fact P.1.Prime] {A : admissible_structure_entropy_decomposition_determinant ℚ} {T : ring_like_structure_on_relation} {b : sub_module_morphism_entropy_decomposition_determinant A.M T}
    (r : reduction_map_structure A b (ZMod P.1)) : ∃ r' : reduction_map_structure A b (algebraic_closure_zmod P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ (algebraic_closure_zmod P)) (S : A.M.Sub κ),
      finite_strict_complete_distance.is_pow_of_succ (M := r'.res.M) ((r'.red S).map (t.map (· ^ P.1))) = finite_strict_complete_distance.is_pow_of_succ (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.base_change_exists_entropy_decomposition_determinant_3 (K' := algebraic_closure_zmod P)
  obtain ⟨a, ha⟩ := B.pi_group_action_lift ⟨r.res.act, r.res.log_bound_invariant⟩
  refine ⟨{ res := (r.res.base_change_action_compatibility B fun g => ha g Unit).phi_lattice_hom_def
            red := (B.valuation_at_height_one _).comp r.red
            preserves_lattice_configuration_box_element := fun S => (B.log_cubed_bound_app _ _).trans (r.preserves_lattice_configuration_box_element S)
            projection_commutes_with_F_embedding := fun x c hx => congrArg (B.app Unit) (r.projection_commutes_with_F_embedding x c hx)
            commutes_with_action_lattice_configuration_box_element := fun g ι _ S => (congrArg (B.app ι) (r.commutes_with_action_lattice_configuration_box_element g ι S)).trans (ha g ι _).symm
            image_respects_direct_sum_inclusion := fun S S' => (congrArg (B.app _) (r.image_respects_direct_sum_inclusion S S')).trans (B.hom_map_quotient_map _ _)
            image_map_matrix_compatibility := fun t S => ?_ }, fun t S => B.frobenius_base_change_matrix_identity P t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.image_map_matrix_compatibility t S
  have e := B.graded_component_homomorphism_compat (matrix_map_int_to_ring (ZMod P.1) t) (r.red S)
  rw [base_change_matrix_map] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.submodule_base_change_rel_preserved _ _).trans_le rel)⟩

theorem normalization_structure.exists_admissible_family_preserving_determinant (Z : normalization_structure) : ∃ A : matroid_structure_entropy_decomposition_determinant_3,
    (∀ ℓ : Nat.Primes, ∀ U ∈ A.step_family, ∀ U' ∈ A.step_family, A.stab_preserved_under ℓ (U ⊔ U') = A.stab_preserved_under ℓ U ⊔ A.stab_preserved_under ℓ U') ∧
    ∀ (P : Nat.Primes) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (algebraic_closure_zmod P)) (S : A.M.Sub κ),
      finite_strict_complete_distance.is_pow_of_succ ((A.red P S).map (t.map (· ^ (P : ℕ)))) = finite_strict_complete_distance.is_pow_of_succ ((A.red P S).map t) := by
  have D : ∀ ℓ : Nat.Primes, Z.modular_action_structure ℓ := fun ℓ => (Z.nonempty_for_prime ℓ.2).some
  have ex : ∀ P : Nat.Primes, ∃ r' : reduction_map_structure Z.instance_construction_modular_action_jacobian (D P).T_structure_bundle (algebraic_closure_zmod P), ∀ {κ κ' : Type} [Fintype κ] [Fintype κ']
      (t : Matrix κ' κ (algebraic_closure_zmod P)) (S : Z.instance_construction_modular_action_jacobian.M.Sub κ),
      finite_strict_complete_distance.is_pow_of_succ (M := r'.res.M) ((r'.red S).map (t.map (· ^ P.1))) = finite_strict_complete_distance.is_pow_of_succ (M := r'.res.M) ((r'.red S).map t) :=
    fun P => haveI : Fact P.1.Prime := ⟨P.2⟩; reduction_map_structure.frobenius_preserves_determinant_mod_p P (D P).nonempty_equivariant_homomorphism.some
  choose r hr using ex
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
    image_map_matrix_compatibility := fun P => (r P).image_map_matrix_compatibility }, ?_, fun P _ _ _ _ t S => hr P t S⟩
  rintro ℓ U ⟨x, a, hx, rfl⟩ U' ⟨x', a', hx', rfl⟩
  exact normalization_structure.modular_action_structure.D_step_join_distributes ℓ.2 (D ℓ) hx hx' a a'

end entropy_decomposition_determinant
