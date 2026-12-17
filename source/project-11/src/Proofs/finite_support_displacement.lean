import Proofs.group_action_approx_independence
import Proofs.admissible_group_action
import Proofs.matroid_closure_system_2
import Proofs.disjoint_renaming_invariance
import Proofs.orthogonal_pair_projection
import Proofs.index_agreement_congruence

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.group_action_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space

section admissible_structure_entropy_decomposition_determinant
variable {K : Type} [Field K]

private def finite_support_condition (A : admissible_structure_entropy_decomposition_determinant K) (I : Finset pair_index_type_entropy_decomposition_determinant) {ι : Type} [Fintype ι]
    (S : A.M.Sub ι) : Prop :=
  matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I) ι S

private theorem finite_support_condition.mono {A : admissible_structure_entropy_decomposition_determinant K} {I J : Finset pair_index_type_entropy_decomposition_determinant} {ι : Type} [Fintype ι]
    {S : A.M.Sub ι} (h : finite_support_condition A I S) (le : I ⊆ J) : finite_support_condition A J S :=
  matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.mono (𝒰 := step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F I) (𝒱 := step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.support_monotone_admissible_path_inner_product le, e⟩) h

private theorem sub_module_closure_inductive.filtered_implies_finite_support {A : admissible_structure_entropy_decomposition_determinant K} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.sub_module_closure_inductive S) : ∃ I, finite_support_condition A I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, finite_support_condition A I S) →
      (∃ I, finite_support_condition A I T) → ∃ I, finite_support_condition A I S ∧ finite_support_condition A I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a

private theorem exists_move_preserving_distance (A : admissible_structure_entropy_decomposition_determinant K) (prod : product_multiplicativity_entropy_decomposition_determinant path_x.is_admissible_path_admissible_path_inner_product A.F) {y : A.M.F}
    (fin : (Set.range y.step).Finite) (feasible_set_def : ∀ a, A.sub_module_closure_inductive (y.step a)) (mean : y.step_mean = 0)
    (N : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (I I' : Finset pair_index_type_entropy_decomposition_determinant), N ⊆ I ∧ Disjoint I I' ∧ (setoid_ker_on_subset I).move g.1 = setoid_ker_on_subset I' ∧
      dist y (A.map_scalar_mult g y) ^ 2 = 2 * norm_from_origin y ^ 2 := by
  choose! J left_kernel_of_one_minus_eps using fun (S : A.M.Sub Unit) (hS : A.sub_module_closure_inductive S) => sub_module_closure_inductive.filtered_implies_finite_support hS
  set I := fin.toFinset.biUnion J ∪ N
  obtain ⟨I', g, hd, -, h_setoid_ker, character_orthogonality_2⟩ := renaming_invariance_probability.exists_disjoint_renaming_extension I
  have on : ∀ a, finite_support_condition A I (y.step a) := fun a =>
    (left_kernel_of_one_minus_eps _ (feasible_set_def a)).mono ((Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩)).trans
      Finset.subset_union_left)
  have h_valid_index : ∀ a, finite_support_condition A I' ((A.map_scalar_mult g y).step a) := fun a =>
    (A.act.hom g).product_eval (𝒰 := step_function_set path_x.is_admissible_path_admissible_path_inner_product A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move h_setoid_ker character_orthogonality_2, e ▸ A.action_step_commute g x b hx⟩) (on a)
  have zero : ∀ I a, finite_support_condition A I ((0 : A.M.F).step a) := fun I a => by
    rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
    split_ifs
    exacts [matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.top _, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot _]
  have tail_span := finite_strict_complete_distance.Indep.indep_distance_pythagorean (prod.indep_pair_indep hd) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) A.mass
    on (zero _) (zero _) h_valid_index (mean.trans step_function_structure_entropy_decomposition_determinant.mass_zero.symm)
  rw [infop_zero_right, midpoint_zero_left, dist_comm 0, ← normed_smul_metric_space.norm_from_origin, ← normed_smul_metric_space.norm_from_origin, ← inner_self_eq_norm_sq_normed_cone_structure_2 (A.map_scalar_mult g y), A.action_preserves_distance_admissible_group_action,
    inner_self_eq_norm_sq_normed_cone_structure_2] at tail_span
  exact ⟨g, I, I', Finset.subset_union_right, hd, h_setoid_ker, tail_span.trans (two_mul _).symm⟩

end admissible_structure_entropy_decomposition_determinant

private theorem rename_preserves_depends_on {Γ : Type} {g : exists_renaming_subgroup} {I I' N : Finset pair_index_type_entropy_decomposition_determinant} (hN : N ⊆ I)
    (mv : (setoid_ker_on_subset I).move g.1 = setoid_ker_on_subset I') (E : product_finite_type → Γ) (hE : DependsOn E (N : Set pair_index_type_entropy_decomposition_determinant)) :
    DependsOn (loc_rename g E) (I' : Set pair_index_type_entropy_decomposition_determinant) := by
  intro ω ω' e
  have h : (setoid_ker_on_subset I') ω ω' := nonzero_eval_subtype.agrees_on_finset_iff.2 fun n hn => e n hn
  rw [← mv] at h
  exact hE fun n hn => nonzero_eval_subtype.agrees_on_finset_iff.1 (nonzero_eval_subtype.move_iff_symm.1 h) n (hN hn)

theorem displacement_existence_prop_main : displacement_existence_prop := by
  intro A y hy N
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.mass
  have fin : (Set.range y.shift_by_neg_mean.step).Finite :=
    hy.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - -y.step_mean, rfl⟩)
  obtain ⟨g, I, I', hN, hd, mv, tail_span⟩ := exists_move_preserving_distance A.toadmissible_structure_entropy_decomposition_determinant A.prod fin
    (fun a => hy.2 (a - -y.step_mean)) (step_function_structure_entropy_decomposition_determinant.vanishes_orthogonal_pair_lattice_steps hm y) N
  refine ⟨g, I', hd.mono_left hN, ?_, rename_preserves_depends_on hN mv⟩
  have commutes_with_move : (A.map_scalar_mult g y).shift_by_neg_mean = A.map_scalar_mult g y.shift_by_neg_mean := by
    change (A.map_scalar_mult g y).bounded_shift (-(A.map_scalar_mult g y).step_mean) = A.map_scalar_mult g (y.bounded_shift (-y.step_mean))
    rw [A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action, A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_translation]
  change dist y (A.map_scalar_mult g y) ^ 2 = 2 * norm_from_origin y.shift_by_neg_mean ^ 2
  rw [step_function_structure_entropy_decomposition_determinant.dist_sq_projection_decomposition hm, commutes_with_move, A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action, sub_self, zero_pow two_ne_zero,
    add_zero]
  exact tail_span

end multivariate_polynomial_homogeneous.group_action_approximation
