import Proofs.orbit_symmetry_extension
import Proofs.admissible_group_action
import Proofs.matroid_sublattice_closure
import Proofs.probability_rename_factorization
import Proofs.projection_orth_decomp
import Proofs.agreement_on_index_sets

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.ultraproduct_transfer_framework.polynomial_function_family.support_function_maximizer_membership
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space katet_metric_space bounded_height_framework.E.structure_lt_m bounded_height_framework.E.ultraproduct_transfer_framework

section Copy
variable {K : Type} [Field K]

def finset_cover (A : admissible_structure_entropy_decomposition_determinant K) (I : Finset pair_index_type_entropy_decomposition_determinant) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive (step_function_set path_x.exact_normal_structure A.F I) ι S

theorem finset_cover.mono {A : admissible_structure_entropy_decomposition_determinant K} {I J : Finset pair_index_type_entropy_decomposition_determinant} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : finset_cover A I S) (le : I ⊆ J) : finset_cover A J S :=
  matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.mono (𝒰 := step_function_set path_x.exact_normal_structure A.F I) (𝒱 := step_function_set path_x.exact_normal_structure A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.support_mono_union le, e⟩) h

theorem exists_indexed_submodule_cover {A : admissible_structure_entropy_decomposition_determinant K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.sub_module_closure_inductive S) :
    ∃ I, finset_cover A I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, finset_cover A I S) → (∃ I, finset_cover A I T) →
      ∃ I, finset_cover A I S ∧ finset_cover A I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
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

theorem exists_move_decomposition_bound (A : admissible_structure_entropy_decomposition_determinant K) (prod : product_multiplicativity_entropy_decomposition_determinant path_x.exact_normal_structure A.F) {y : A.M.F}
    (fin : (Set.range y.step).Finite) (feasible_set_def : ∀ a, A.sub_module_closure_inductive (y.step a)) (mean : y.step_mean = 0) (N : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (g : entropy_decomposition_determinant.exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (I I' : Finset pair_index_type_entropy_decomposition_determinant), N ⊆ I ∧ Disjoint I I' ∧ (submodule_family_from_aux I).move g.1 = submodule_family_from_aux I' ∧
      dist y (A.map_submodule_by_linear g y) ^ 2 = 2 * normed_smul_metric_space.p_adic_norm_formula y ^ 2 := by
  choose! J left_kernel_of_one_minus_eps using fun (S : A.M.Sub Unit) (hS : A.sub_module_closure_inductive S) => exists_indexed_submodule_cover hS
  obtain ⟨I', g, hd, -, h_setoid_ker, character_orthogonality_2⟩ := renaming_invariance_probability.disjoint_rename_move (fin.toFinset.biUnion J ∪ N)
  have on : ∀ a, finset_cover A (fin.toFinset.biUnion J ∪ N) (y.step a) := fun a =>
    (left_kernel_of_one_minus_eps _ (feasible_set_def a)).mono ((Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩)).trans
      Finset.subset_union_left)
  have h_valid_index : ∀ a, finset_cover A I' ((A.map_submodule_by_linear g y).step a) := fun a =>
    (A.act.hom g).product_eval (𝒰 := step_function_set path_x.exact_normal_structure A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move h_setoid_ker character_orthogonality_2, e ▸ A.transfer_map_on_scaled_filtration g x b hx⟩) (on a)
  have zero : ∀ I a, finset_cover A I ((0 : A.M.F).step a) := fun I a => by
    rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
    split_ifs
    exacts [matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.top _, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.bot _]
  have tail_span := finite_strict_complete_distance.Indep.indep_dist_pythagorean (prod.indep_2 hd) (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _) (matroid_structure_entropy_decomposition_determinant_4.sublattice_image_under_map _) A.mass on (zero _)
    (zero _) h_valid_index (mean.trans step_function_structure_entropy_decomposition_determinant.F_map_mean_zero.symm)
  rw [op_zero_right, midpoint_zero_left, dist_comm 0, ← normed_smul_metric_space.p_adic_norm_formula, ← normed_smul_metric_space.p_adic_norm_formula, ← norm_sq_eq_sq_norm (A.map_submodule_by_linear g y), A.invariant_under_group_action_admissible_group_action_3, norm_sq_eq_sq_norm] at tail_span
  exact ⟨g, _, I', Finset.subset_union_right, hd, h_setoid_ker, tail_span.trans (two_mul _).symm⟩

end Copy

theorem depends_on_preserved_under_move {Γ : Type} {g : exists_renaming_subgroup} {I I' N : Finset pair_index_type_entropy_decomposition_determinant} (hN : N ⊆ I)
    (mv : (submodule_family_from_aux I).move g.1 = submodule_family_from_aux I') (E : saturation_set → Γ) (hE : DependsOn E (N : Set pair_index_type_entropy_decomposition_determinant)) :
    DependsOn (loc_action g E) (I' : Set pair_index_type_entropy_decomposition_determinant) := by
  intro ω ω' e
  have h1 : (submodule_family_from_aux I') ω ω' := nonzero_eval_subtype.agree_on_set_iff.2 fun n hn => e n hn
  rw [← mv] at h1
  have h2 := nonzero_eval_subtype.agree_on_set_iff.1 (nonzero_eval_subtype.move_iff_symm.1 h1)
  exact hE fun n hn => h2 n (hN hn)

theorem orbit_displacement_existence_unconditional : orbit_displacement_existence_axioms_hypotheses_approximation_properties_2 := by
  intro A y hy N
  have hm : entropy_decomposition_determinant.lift_sum_formula (A.M.Sub Unit) = 1 := A.mass
  have iterate_set_finite : (Set.range y.is_rat_of.step).Finite :=
    hy.1.subset (by rintro _ ⟨a, rfl⟩; exact ⟨a - -y.step_mean, rfl⟩)
  have words' : ∀ a, A.toadmissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive (y.is_rat_of.step a) := fun a => hy.2 (a - -y.step_mean)
  obtain ⟨g, I, I', hN, hd, mv, tail_span⟩ :=
    exists_move_decomposition_bound A.toadmissible_structure_entropy_decomposition_determinant A.prod iterate_set_finite words' (step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm y) N
  refine ⟨g, I', hd.mono_left hN, ?_, fun E hE => depends_on_preserved_under_move hN mv E hE⟩
  have commutes_with_action_energy_approximation_bounds : (A.map_submodule_by_linear g y).is_rat_of = A.map_submodule_by_linear g y.is_rat_of := by
    show (A.map_submodule_by_linear g y).translate_step (-(A.map_submodule_by_linear g y).step_mean) = A.map_submodule_by_linear g (y.translate_step (-y.step_mean))
    rw [A.toadmissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2, A.toadmissible_structure_entropy_decomposition_determinant.commutes_with_group_action]
  show dist y (A.map_submodule_by_linear g y) ^ 2 = 2 * p_adic_norm_formula y.is_rat_of ^ 2
  rw [step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps hm, commutes_with_action_energy_approximation_bounds, A.toadmissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2, sub_self, zero_pow two_ne_zero, add_zero]
  exact tail_span

theorem prop_a_implies_b_implies_e : axioms_and_hypotheses_imply_orbit_displacement_existence := fun _ _ => orbit_displacement_existence_unconditional

end bounded_height_framework.E.ultraproduct_transfer_framework.polynomial_function_family.support_function_maximizer_membership
