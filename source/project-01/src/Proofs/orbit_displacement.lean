import Proofs.orbit_symmetry_extension
import Proofs.admissible_group_action
import Proofs.matroid_closure_system_2
import Proofs.disjoint_renaming_invariance
import Proofs.orthogonal_pair_projection
import Proofs.index_agreement_congruence

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.E.ultraproduct_transfer_framework.approximation_transfer_3.bounded_valuation_family
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space bounded_height_framework_2.E.homogeneous_eval_membership_relation bounded_height_framework_2.E.ultraproduct_transfer_framework

section Copy
variable {K : Type} [Field K]

def def_admissible_group_action (A : admissible_structure_entropy_decomposition_determinant K) (I : Finset pair_index_type_entropy_decomposition_determinant) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive (step_function_set path_2.exact_normal_structure A.F I) ι S

theorem def_admissible_group_action.mono {A : admissible_structure_entropy_decomposition_determinant K} {I J : Finset pair_index_type_entropy_decomposition_determinant} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : def_admissible_group_action A I S) (le : I ⊆ J) : def_admissible_group_action A J S :=
  matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.mono (𝒰 := step_function_set path_2.exact_normal_structure A.F I) (𝒱 := step_function_set path_2.exact_normal_structure A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.support_monotone_admissible_path_inner_product le, e⟩) h

theorem eventually_of_truncation {A : admissible_structure_entropy_decomposition_determinant K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) :
    ∃ I, def_admissible_group_action A I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, def_admissible_group_action A I S) → (∃ I, def_admissible_group_action A I T) →
      ∃ I, def_admissible_group_action A I S ∧ def_admissible_group_action A I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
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

theorem exists_move_decomposition_bound (A : admissible_structure_entropy_decomposition_determinant K) (prod : product_multiplicativity_entropy_decomposition_determinant path_2.exact_normal_structure A.F) {y : A.M.F}
    (fin : (Set.range y.step).Finite) (feasible_set_def : ∀ a, A.sub_module_closure_inductive (y.step a)) (mean : y.step_mean = 0) (N : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (g : entropy_decomposition_determinant.exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (I I' : Finset pair_index_type_entropy_decomposition_determinant), N ⊆ I ∧ Disjoint I I' ∧ (submodule_family_from_aux I).move g.1 = submodule_family_from_aux I' ∧
      dist y (A.sigma_fst_is_type_fn g y) ^ 2 = 2 * normed_smul_metric_space.hermitian_norm y ^ 2 := by
  choose! J left_kernel_of_one_minus_eps using fun (S : A.M.Sub Unit) (hS : A.sub_module_closure_inductive S) => eventually_of_truncation hS
  obtain ⟨I', g, hd, -, h_setoid_ker, character_orthogonality_2⟩ := renaming_invariance_probability.exists_disjoint_renaming_extension (fin.toFinset.biUnion J ∪ N)
  have on : ∀ a, def_admissible_group_action A (fin.toFinset.biUnion J ∪ N) (y.step a) := fun a =>
    (left_kernel_of_one_minus_eps _ (feasible_set_def a)).mono ((Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩)).trans
      Finset.subset_union_left)
  have h_valid_index : ∀ a, def_admissible_group_action A I' ((A.sigma_fst_is_type_fn g y).step a) := fun a =>
    (A.act.hom g).product_eval (𝒰 := step_function_set path_2.exact_normal_structure A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move h_setoid_ker character_orthogonality_2, e ▸ A.action_step_commute g x b hx⟩) (on a)
  have zero : ∀ I a, def_admissible_group_action A I ((0 : A.M.F).step a) := fun I a => by
    rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
    split_ifs
    exacts [matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.top _, matroid_structure_entropy_decomposition_determinant_2.sub_module_closure_inductive.bot _]
  have tail_span := finite_strict_complete_distance.Indep.indep_distance_pythagorean (prod.indep_pair_indep hd) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) (matroid_structure_entropy_decomposition_determinant_2.closure_system_from_set _) A.mass on (zero _)
    (zero _) h_valid_index (mean.trans step_function_structure_entropy_decomposition_determinant.mass_zero.symm)
  rw [infop_zero_right, midpoint_zero_left, dist_comm 0, ← normed_smul_metric_space.hermitian_norm, ← normed_smul_metric_space.hermitian_norm, ← dist_self_eq_norm_sq (A.sigma_fst_is_type_fn g y), A.action_preserves_distance_admissible_group_action, dist_self_eq_norm_sq] at tail_span
  exact ⟨g, _, I', Finset.subset_union_right, hd, h_setoid_ker, tail_span.trans (two_mul _).symm⟩

end Copy

theorem rename_preserves_depends_on {Γ : Type} {g : exists_renaming_subgroup} {I I' N : Finset pair_index_type_entropy_decomposition_determinant} (hN : N ⊆ I)
    (mv : (submodule_family_from_aux I).move g.1 = submodule_family_from_aux I') (E : product_finite_type → Γ) (hE : DependsOn E (N : Set pair_index_type_entropy_decomposition_determinant)) :
    DependsOn (loc_rename g E) (I' : Set pair_index_type_entropy_decomposition_determinant) := by
  intro ω ω' e
  have h1 : (submodule_family_from_aux I') ω ω' := theta_non_degenerate.agrees_on_finset_iff.2 fun n hn => e n hn
  rw [← mv] at h1
  have h2 := theta_non_degenerate.agrees_on_finset_iff.1 (theta_non_degenerate.move_iff_symm.1 h1)
  exact hE fun n hn => h2 n (hN hn)

theorem orbit_displacement_existence_unconditional : orbit_displacement_existence_axioms_hypotheses_approximation_properties_2 := by
  intro A y hy N
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.mass
  have iterate_set_finite : (Set.range y.shift_by_neg_mean.step).Finite :=
    hy.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - -y.step_mean, rfl⟩)
  have words' : ∀ a, A.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (y.shift_by_neg_mean.step a) := fun a => hy.2 (a - -y.step_mean)
  obtain ⟨g, I, I', hN, hd, mv, tail_span⟩ :=
    exists_move_decomposition_bound A.toadmissible_structure_entropy_decomposition_determinant A.prod iterate_set_finite words' (step_function_structure_entropy_decomposition_determinant.vanishes_orthogonal_pair_lattice_steps hm y) N
  refine ⟨g, I', hd.mono_left hN, ?_, fun E hE => rename_preserves_depends_on hN mv E hE⟩
  have commutes_with_move : (A.sigma_fst_is_type_fn g y).shift_by_neg_mean = A.sigma_fst_is_type_fn g y.shift_by_neg_mean := by
    show (A.sigma_fst_is_type_fn g y).is_unit_translation (-(A.sigma_fst_is_type_fn g y).step_mean) = A.sigma_fst_is_type_fn g (y.is_unit_translation (-y.step_mean))
    rw [A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action, A.toadmissible_structure_entropy_decomposition_determinant.action_commutes_with_translation]
  show dist y (A.sigma_fst_is_type_fn g y) ^ 2 = 2 * hermitian_norm y.shift_by_neg_mean ^ 2
  rw [step_function_structure_entropy_decomposition_determinant.dist_sq_projection_decomposition hm, commutes_with_move, A.toadmissible_structure_entropy_decomposition_determinant.action_preserves_admissible_group_action, sub_self, zero_pow two_ne_zero, add_zero]
  exact tail_span

theorem prop_a_implies_b_implies_e : axioms_and_hypotheses_imply_orbit_displacement_existence := fun _ _ => orbit_displacement_existence_unconditional

end bounded_height_framework_2.E.ultraproduct_transfer_framework.approximation_transfer_3.bounded_valuation_family
