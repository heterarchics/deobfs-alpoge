module
public import Proofs.reduction_map_structure
import Proofs.matroid_lift_structure
import Proofs.lattice_isometry_transfer
import Proofs.submodule_relation_props

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space

namespace sub_module_morphism_entropy_decomposition_determinant
variable {M : finite_strict_complete_distance.{0} ℚ} {T : ring_like_structure_on_relation} (b : sub_module_morphism_entropy_decomposition_determinant M T) {K : Type} [Field K] (r : T.reduction_data_field_valuation_galois K)
  {ι κ : Type} [Fintype ι] [Fintype κ]

private def residual_map : M.Sub ι →o r.M.Sub ι := r.ρ.comp b.stab_preserved_under

private theorem above_mem_C (S : M.Sub ι) : b.stab_preserved_under S ∈ T.C ι := (b.pure S).1.1
private theorem above_le_top_pow (S : M.Sub ι) : b.stab_preserved_under S ≤ T.o.pow ι := (b.pure S).1.2.1
private theorem transfer_map_preserves_rank (S : M.Sub ι) : finite_strict_complete_distance.is_pow_of_succ (b.residual_map r S) = finite_strict_complete_distance.is_pow_of_succ S :=
  (r.log_cubed_bound_5 _ (b.above_mem_C S) (b.above_le_top_pow S)).trans (b.pure S).2

private theorem image_respects_direct_sum_inclusion (S : M.Sub ι) (S' : M.Sub κ) :
    b.residual_map r (S.sum_submodule S' : M.Sub (ι ⊕ κ)) = (b.residual_map r S).sum_submodule (b.residual_map r S') := by
  show r.ρ (b.stab_preserved_under _) = (r.ρ (b.stab_preserved_under S)).sum_submodule (r.ρ (b.stab_preserved_under S'))
  rw [b.sum_submodule, r.convexity_condition _ (b.above_mem_C S) (b.above_le_top_pow S) _ (b.above_mem_C S') (b.above_le_top_pow S')]

private theorem image_map_matrix_compatibility (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (b.residual_map r S).map (matrix_map_int_to_ring K t) ≤ b.residual_map r (S.map (matrix_map_int_to_ring ℚ t)) ∧
    r.M.rel (b.residual_map r (S.map (matrix_map_int_to_ring ℚ t))) ((b.residual_map r S).map (matrix_map_int_to_ring K t)) ≤
      T.rel (b.stab_preserved_under (S.map (matrix_map_int_to_ring ℚ t))) ((b.stab_preserved_under S).map t) := by
  show (r.ρ (b.stab_preserved_under S)).map _ ≤ r.ρ (b.stab_preserved_under _) ∧ r.M.rel (r.ρ (b.stab_preserved_under _)) ((r.ρ (b.stab_preserved_under S)).map _) ≤ _
  rw [← r.term_sgtgbc t _ (b.above_mem_C S) (b.above_le_top_pow S)]
  refine ⟨r.ρ.monotone (b.map t S), ?_⟩
  rw [r.relation_preserved_under_lift (b.above_mem_C _) (b.above_le_top_pow _) (T.map_preserves t _ (b.above_mem_C S)) ((b.map t S).trans (b.above_le_top_pow _))]
  exact distance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties _ _ le_sup_left

private theorem meet_preserved_under_image {S S' : M.Sub ι} (h : b.stab_preserved_under (S ⊔ S') = b.stab_preserved_under S ⊔ b.stab_preserved_under S') :
    finite_strict_complete_distance.is_pow_of_succ (b.residual_map r S ⊓ b.residual_map r S') = finite_strict_complete_distance.is_pow_of_succ (S ⊓ S') := by
  have e : b.residual_map r S ⊔ b.residual_map r S' = b.residual_map r (S ⊔ S') := by
    show r.ρ _ ⊔ r.ρ _ = r.ρ (b.stab_preserved_under _)
    rw [h, r.h_pow_le_condition _ (b.above_mem_C S) (b.above_le_top_pow S) _ (b.above_mem_C S') (b.above_le_top_pow S')]
  have h1 := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation (b.residual_map r S) (b.residual_map r S')
  have h2 := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation S S'
  rw [e, b.transfer_map_preserves_rank r, b.transfer_map_preserves_rank r, b.transfer_map_preserves_rank r] at h1
  linarith

private theorem sup_of_submodules_equals_generated (v : Matrix ι κ ℤ) (U : κ → M.Sub Unit) :
    finite_strict_complete_distance.is_pow_of_succ (M := r.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_4.Sub.Sub_scaled (fun j => matrix_map_int_to_ring K v j i) (b.residual_map r (U i))) =
      T.rank_in_subset (matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v fun i => b.stab_preserved_under (U i)) := by
  have hV : ∀ i, b.stab_preserved_under (U i) ∈ T.C Unit ∧ b.stab_preserved_under (U i) ≤ T.o.pow Unit := fun i => ⟨b.above_mem_C _, b.above_le_top_pow _⟩
  have hs : matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image v (fun i => b.stab_preserved_under (U i)) ≤ T.o.pow ι :=
    Finset.sup_le fun i _ => (b.map (Matrix.of fun j _ => v j i) (U i)).trans (b.above_le_top_pow _)
  rw [← r.log_cubed_bound_5 _ (T.matrix_sub_mem_closed v fun i => (hV i).1) hs, r.rho_commutes_with_matrix_combination v hV, matroid_structure_entropy_decomposition_determinant_4.Sub.matrix_image,
    Finset.sup_univ_eq_iSup]
  rfl

end sub_module_morphism_entropy_decomposition_determinant

namespace normalization_structure.modular_action_structure
variable {Z : normalization_structure} {P : ℕ} [hP : Fact P.Prime] (D : Z.modular_action_structure P) (r : D.R.T.reduction_data_field_valuation_galois (ZMod P))

private theorem equivariant_homomorphism_construction {a : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) r.M}
    (ha : ∀ g S, (a.hom g).app Unit (D.T_structure_bundle.residual_map r S) = D.T_structure_bundle.residual_map r ((Z.instance_construction_modular_action_jacobian.act.hom g).app Unit S)) :
    Z.instance_construction_modular_action_jacobian.transfer_structure_data r.M (D.T_structure_bundle.residual_map r) a where
  is_pow_of_succ := D.T_structure_bundle.transfer_map_preserves_rank r
  top := by
    show r.ρ (D.T_structure_bundle.stab_preserved_under (⊤ : Z.M.Sub Unit)) = ⊤
    rw [D.T_structure_bundle.top_equals_T_o Z.instance_construction_modular_action_jacobian.mass, r.rho_of_top_is_top]
  act := ha
  pair x x' hx hx' c c' := by
    rw [finite_strict_complete_distance.val_unfold, finite_strict_complete_distance.val_unfold]
    exact D.T_structure_bundle.meet_preserved_under_image r (D.D_step_join_distributes Fact.out hx hx' c c')
  power cp ρ' κ' _ _ v x a' h := by
    obtain ⟨w, rfl⟩ : ∃ w : Matrix _ _ ℤ, matrix_map_int_to_ring (ZMod P) w = v :=
      ⟨Matrix.of fun i j => (v i j).cast, by ext i j; simp [matrix_map_int_to_ring]⟩
    have e1 : ∀ i, D.T_structure_bundle.stab_preserved_under ((Z.F (cp.pow (x i))).step (a' i)) = D.R.upper_set _ _ :=
      fun i => D.uniform_avg_eq_upper _ _ (cp.pow_ofFn_support (h i)).1
    have e2 : ∀ i, D.T_structure_bundle.stab_preserved_under ((Z.F (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a' i)) = D.R.upper_set _ _ :=
      fun i => D.uniform_avg_eq_upper _ _ (cp.pow_ofFn_support (h i)).2
    have ceiling_quotient_formula := D.T_structure_bundle.sup_of_submodules_equals_generated r w fun i => (Z.F (cp.pow (x i))).step (a' i)
    have degree_formula_local_embedding_approximation := D.T_structure_bundle.sup_of_submodules_equals_generated r w fun i => (Z.F (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a' i)
    simp only [e1, e2] at ceiling_quotient_formula degree_formula_local_embedding_approximation
    exact ceiling_quotient_formula.trans ((D.D_RT_matrix_substitution Fact.out cp w x a' h).trans degree_formula_local_embedding_approximation.symm)

theorem nonempty_equivariant_homomorphism : Nonempty (reduction_map_structure Z.instance_construction_modular_action_jacobian D.T_structure_bundle (ZMod P)) := by
  obtain ⟨r⟩ := D.R.T.nonempty_lift_over_zmod P (D.val_is_valuation Fact.out)
  obtain ⟨a, hlg, ha⟩ := r.pi_group_action_lift ZMod.intCast_surjective D.act
  have hact : ∀ g ι [Fintype ι] (S : Z.M.Sub ι),
      (a.hom g).app ι (D.T_structure_bundle.residual_map r S) = D.T_structure_bundle.residual_map r ((Z.instance_construction_modular_action_jacobian.act.hom g).app ι S) :=
    fun g ι _ S => (ha g ι _ (D.T_structure_bundle.above_mem_C S) (D.T_structure_bundle.above_le_top_pow S)).trans
      (congrArg r.ρ (D.action_commutes_with_submodule_map Fact.out g S))
  have hc := D.equivariant_homomorphism_construction r (a := ⟨a, hlg⟩) (hact · Unit)
  exact ⟨⟨hc.phi_lattice_hom_def, D.T_structure_bundle.residual_map r, D.T_structure_bundle.transfer_map_preserves_rank r, fun _ _ _ => rfl, fun g ι _ S => (hact g ι S).symm,
    D.T_structure_bundle.image_respects_direct_sum_inclusion r, D.T_structure_bundle.image_map_matrix_compatibility r⟩⟩
end normalization_structure.modular_action_structure

end entropy_decomposition_determinant
