import Proofs.scalar_tower_restrict
import Proofs.base_change_heights
import Proofs.rational_submodule_weight

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant

theorem left_mul_matrix_field_equiv {K F n : Type} [Field K] [Field F] [Algebra K F] [Fintype n] [DecidableEq n]
    (b : Module.Basis n K F) (φ : F ≃ₐ[K] F) (x : F) :
    Algebra.leftMulMatrix (b.map φ.toLinearEquiv) (φ x) = Algebra.leftMulMatrix b x := by
  ext i j
  simp [Algebra.leftMulMatrix_eq_repr_mul, ← map_mul]

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def base_change_sub_order_hom {M : finite_strict_complete_distance.{0} K} {N : finite_strict_complete_distance.{0} K'} (B : finite_strict_complete_distance.BaseChange M N) (ι : Type) [Fintype ι] :
    M.Sub ι →o N.Sub ι :=
  ⟨B.app ι, OrderHomClass.mono _⟩

theorem base_change_preserves_relation {M : finite_strict_complete_distance.{0} K} {N : finite_strict_complete_distance.{0} K'} (B : finite_strict_complete_distance.BaseChange M N) {ι : Type} [Fintype ι]
    (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [finite_strict_complete_distance.rel_eq_ofReal_rel, valued_lattice.rel, finite_strict_complete_distance.val_unfold, ← InfHomClass.map_inf, B.log_cubed_bound_app]

variable [Algebra.IsAlgebraic K K']

theorem base_change_action_lift (A : admissible_structure_entropy_decomposition_determinant K) {N : finite_strict_complete_distance.{0} K'} (B : finite_strict_complete_distance.BaseChange A.M N)
    {b : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.transfer_structure_data N (base_change_sub_order_hom B Unit) b where
  theta_log_map := B.log_cubed_bound_app Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.log_cubed_bound_app Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem base_change_frobenius_power_identity [Fintype K] {M : finite_strict_complete_distance.{0} K} {N : finite_strict_complete_distance.{0} K'} (B : finite_strict_complete_distance.BaseChange M N)
    {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : M.Sub ι) :
    finite_strict_complete_distance.theta_log_map (M := N) ((B.app ι S).map (t.map fun x => x ^ Fintype.card K)) = finite_strict_complete_distance.theta_log_map (M := N) ((B.app ι S).map t) := by
  obtain ⟨F, _, s, -, rfl⟩ := galois_correspondence_rank.exists_finite_dim_extension_matrix_lift t (⊥ : IntermediateField K K')
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic K F
  let b := Module.finBasis K F
  have hs : (s.map F.val).map (fun x => x ^ Fintype.card K) = (s.map φ).map F.val := by
    ext k i
    simp [φ, FiniteField.coe_frobeniusAlgEquivOfAlgebraic]
  rw [hs]
  refine mul_left_cancel₀ (galois_correspondence_rank.card_D_pos b).ne' ?_
  rw [B.reg F (b.map φ.toLinearEquiv) (s.map φ) S, B.reg F b s S]
  congr 2
  ext k i
  simp only [Matrix.of_apply, Matrix.map_apply]
  rw [left_mul_matrix_field_equiv]

theorem exists_extension_frobenius_invariance [Fintype K] {A : admissible_structure_entropy_decomposition_determinant ℚ} {T : ring_like_structure_on_relation} {b : sub_module_morphism_entropy_decomposition_determinant A.M T} (r : reduction_map_structure A b K) :
    ∃ r' : reduction_map_structure A b K', ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K') (S : A.M.Sub ι),
      finite_strict_complete_distance.theta_log_map (M := r'.res.M) ((r'.red S).map (t.map fun x => x ^ Fintype.card K)) =
        finite_strict_complete_distance.theta_log_map (M := r'.res.M) ((r'.red S).map t) := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.base_change_exists_entropy_decomposition_determinant_3 (K' := K')
  obtain ⟨a, ha⟩ := B.pi_group_action_lift ⟨r.res.act, r.res.log_bound_invariant⟩
  refine ⟨{ res := (base_change_action_lift r.res B fun g => ha g Unit).main_application_U
            red := (base_change_sub_order_hom B _).comp r.red
            preserves_lattice_configuration_box_element := fun S => (B.log_cubed_bound_app _ _).trans (r.preserves_lattice_configuration_box_element S)
            projection_commutes_with_F_embedding := fun x c hx => congrArg (B.app Unit) (r.projection_commutes_with_F_embedding x c hx)
            commutes_with_action_lattice_configuration_box_element := fun g ι _ S => (congrArg (B.app ι) (r.commutes_with_action_lattice_configuration_box_element g ι S)).trans (ha g ι _).symm
            dual_map_preserves_submodule_join := fun S S' => (congrArg (B.app _) (r.dual_map_preserves_submodule_join S S')).trans (B.hom_map_quotient_map _ _)
            image_map_matrix_compatibility := fun t S => ?_ }, fun t S => base_change_frobenius_power_identity B t (r.red S)⟩
  obtain ⟨le, rel⟩ := r.image_map_matrix_compatibility t S
  have e := B.eval_map_commutes_group_action_estimates (matrix_map_int_to_ring K t) (r.red S)
  rw [map_algebraMap_eq_algebraic_number_theory_minkowski_3] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((base_change_preserves_relation B _ _).trans_le rel)⟩

end bounded_height_framework.algebraic_number_theory_minkowski
