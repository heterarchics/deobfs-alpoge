module

public import Proofs.zmod_tuple_bijections
public import Proofs.approximate_fixed_point
public import Proofs.equidistribution_independence
public import Proofs.coordinate_projection_lattice
public import Proofs.approximation_independence
public import Proofs.independent_rename_partition
public import Proofs.renaming_dependent_functions
public import Proofs.independent_family_props
public import Proofs.admissible_density_projection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.finset_distance_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

private theorem dist_bound_for_finset {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]
    {ι : Γ → G} (hι : Function.Injective ι) {θ : ℝ≥0} {y : approximation_data_field_sieve_construction w Γ} {δ : ℝ}
    (h : Le (fun (A : G) (x : Γ) => A + ι x) (approximation_data_field_sieve_construction.scaled_cycle θ) y δ) {I : Finset pair_index_type_entropy_decomposition_determinant} (E : product_finite_type → Γ)
    (hE : uniform_random_variable E) (aux_hypothesis_2 : (partition_block.identity_basis I).Is E) :
    dist (y.Y E ⊞₂ θ • indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant I)
      (preserves_truncation E (y.Y E ⊞₂ θ • indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant I)) ≤ 4 * δ := by
  obtain ⟨A, J, hIJ, hA, a_prod_dvd_j⟩ := exists_power_r_divisors G I
  have depends_on_set_2 : DependsOn E (I : Set pair_index_type_entropy_decomposition_determinant) := independent_family_measure.is_implies_depends_on_independent_family_measure_3 aux_hypothesis_2
  have depends_on_set_3 : DependsOn A (J : Set pair_index_type_entropy_decomposition_determinant) := independent_family_measure.is_implies_depends_on_independent_family_measure_3 a_prod_dvd_j
  have subalgebra_le_e : uniform_random_variable (shifted_pair E A) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hE, hA, indep_of_disjoint_index_sets depends_on_set_2 depends_on_set_3 hIJ⟩
  let f : Γ × G → Γ × G := fun p => (p.1, p.2 + ι p.1)
  have hf : Function.Bijective f := by
    refine ⟨fun p q hpq => ?_, fun q => ⟨(q.1, q.2 - ι q.1), by simp [f]⟩⟩
    simp only [f, Prod.mk.injEq] at hpq
    obtain ⟨h1, h2⟩ := hpq
    rw [h1] at h2
    exact Prod.ext h1 (add_right_cancel h2)
  have h_proper_analytic_action_7 : uniform_random_variable (f ∘ shifted_pair E A) := modular_pair_constructions.bijective_map_preserves_independent subalgebra_le_e hf
  have not_indep_x : DependsOn (shifted_pair E A) ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
    intro x x' hxx
    have h1 : E x = E x' := depends_on_set_2 fun i hi => hxx i (by simp [hi])
    have h2 : A x = A x' := depends_on_set_3 fun i hi => hxx i (by simp [hi])
    simp [shifted_pair, h1, h2]
  have h_depends_on_nonzero : DependsOn (f ∘ shifted_pair E A) ((I ∪ J : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) := by
    intro x x' hxx
    simp only [Function.comp_apply]
    rw [not_indep_x hxx]
  obtain ⟨ς, h_mono_5, h_conjugacy⟩ := conj not_indep_x h_depends_on_nonzero (independent_family_measure.independent_implies_2 subalgebra_le_e h_proper_analytic_action_7)
  have h_reindexed_eq_4 : loc_action ς E = E := by
    funext ω
    exact congrArg Prod.fst (congrFun h_conjugacy ω)
  have h_reindex_eq_3 : loc_action ς A = fun ω => A ω + ι (E ω) := by
    funext ω
    exact congrArg Prod.snd (congrFun h_conjugacy ω)
  have h_le_sup_left : uniform_random_variable (fun o => (A o, E o)) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hA, hE, indep_of_disjoint_index_sets depends_on_set_3 depends_on_set_2 hIJ.symm⟩
  have h_measure_bound_4 := h.2 A E h_le_sup_left
  have boolean_component_weight : ς • ((approximation_data_field_sieve_construction.scaled_cycle θ).Y A ⊞₂ y.Y E) =
      (approximation_data_field_sieve_construction.scaled_cycle θ).Y (fun o => A o + ι (E o)) ⊞₂ y.Y E := by
    rw [smul_add_distributive, (approximation_data_field_sieve_construction.scaled_cycle θ).eqv ς A hA, y.eqv ς E hE, h_reindexed_eq_4, h_reindex_eq_3]
  have hdist : dist (ς • ((approximation_data_field_sieve_construction.scaled_cycle θ).Y A ⊞₂ y.Y E)) ((approximation_data_field_sieve_construction.scaled_cycle θ).Y A ⊞₂ y.Y E) ≤ δ := by
    rw [boolean_component_weight, dist_comm]
    exact h_measure_bound_4
  have h_is_pull_family : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (y.Y E) := stabilizer_of_coloring.indep_implies_determined (y.fix E hE) depends_on_set_2
  have stabilizer_fixed_point_4 : stabilizer_of_coloring A (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A) := by
    have := (approximation_data_field_sieve_construction.scaled_cycle (w := w) (Γ := G) 1).fix A hA
    simpa [approximation_data_field_sieve_construction.scaled_cycle] using this
  have is_pull_family_2 : (partition_block.identity_basis (I ∪ J)).is_pull_family (y.Y E) := by
    show renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ J) ((1 : equiv_relabeling_as_monodromy_matrix)⁻¹ • y.Y E)
    rw [inv_one, one_smul]
    exact h_is_pull_family.mono Finset.subset_union_left
  have is_pull_family_4 : (partition_block.identity_basis (I ∪ J)).is_pull_family (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A) := by
    show renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ J) ((1 : equiv_relabeling_as_monodromy_matrix)⁻¹ • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A)
    rw [inv_one, one_smul]
    exact (stabilizer_of_coloring.indep_implies_determined stabilizer_fixed_point_4 depends_on_set_3).mono Finset.subset_union_right
  have hneg : indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant I = kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant A ⊞₂ indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant (I ∪ J) :=
    modular_pair_constructions.span_relation_cone_pairing_decomposition.I_decomposition ⟨hA, a_prod_dvd_j⟩ hIJ
  have hu0 : y.Y E ⊞₂ θ • indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant I =
      ((approximation_data_field_sieve_construction.scaled_cycle θ).Y A ⊞₂ y.Y E) ⊞₂ θ • indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant (I ∪ J) := by
    have key := modular_pair_constructions.measurable_scalar_distrib is_pull_family_2 is_pull_family_4 θ
    simp only [partition_block.tag_negate, partition_block.identity_basis, one_smul] at key
    rw [hneg, key, op_commutativity (y.Y E)]
    rfl
  have homogeneous_component_preserved_under_move : dist (ς • (y.Y E ⊞₂ θ • indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant I)) (y.Y E ⊞₂ θ • indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant I) ≤ δ := by
    rw [hu0, smul_add_distributive, smul_comm ς θ, coordinate_projection_support.renaming_fixes_coordinate_projection_support h_mono_5]
    calc _ ≤ dist (ς • ((approximation_data_field_sieve_construction.scaled_cycle θ).Y A ⊞₂ y.Y E)) ((approximation_data_field_sieve_construction.scaled_cycle θ).Y A ⊞₂ y.Y E) +
          dist (θ • indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant (I ∪ J)) (θ • indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant (I ∪ J)) := op_lipschitz _ _ _ _
      _ ≤ δ := by rw [dist_self, add_zero]; exact hdist
  have w_mem : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (y.Y E ⊞₂ θ • indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant I) :=
    (indexed_fixed_set_nonempty_closed I).1.box _ h_is_pull_family _ ((indexed_fixed_set_nonempty_closed I).1.smul θ _ (coordinate_projection_support.indexed_family_in_target_set I))
  exact matrix_word_data.conditional_approximation_4delta hIJ aux_hypothesis_2 hA depends_on_set_3 hι h_mono_5 h_reindexed_eq_4 h_reindex_eq_3 w_mem homogeneous_component_preserved_under_move

theorem exists_bounding_finset {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ G : Type} [Fintype Γ] [AddCommGroup G] [Fintype G]
    {ι : Γ → G} (hι : Function.Injective ι) {θ : ℝ≥0} {y : approximation_data_field_sieve_construction w Γ} {δ : ℝ}
    (h : Le (fun (A : G) (x : Γ) => A + ι x) (approximation_data_field_sieve_construction.scaled_cycle θ) y δ) (X : product_finite_type → Γ) (hX : uniform_random_variable X) :
    ∃ B : partition_block, B.Is X ∧
      dist (y.Y X ⊞₂ θ • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant) (preserves_truncation X (y.Y X ⊞₂ θ • B.tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant)) ≤ 4 * δ := by
  have : Nonempty Γ := ⟨X (fun _ => 0)⟩
  obtain ⟨B₀, hB₀⟩ := convex_finset_sum_and_digit_independence.exists_basis_x hX
  obtain ⟨E, I, -, hE, aux_hypothesis_2⟩ := exists_power_r_divisors Γ (∅ : Finset pair_index_type_entropy_decomposition_determinant)
  obtain ⟨g, h_g_le_x, -⟩ := independent_family_measure.exists_move_preserving_invariant hB₀ aux_hypothesis_2 hX hE
  subst h_g_le_x
  refine ⟨partition_block.move g (partition_block.identity_basis I), independent_family_measure.is_preserved_under_move aux_hypothesis_2 g, ?_⟩
  have hneg : (partition_block.move g (partition_block.identity_basis I)).tag_negate w.A.toadmissible_structure_entropy_decomposition_determinant = g • indexed_module_construction w.A.toadmissible_structure_entropy_decomposition_determinant I := by
    simp [partition_block.tag_negate, partition_block.move, partition_block.identity_basis]
  rw [hneg, ← y.eqv g E hE, ← smul_comm g θ, ← smul_add_distributive, ← barycenter_equivariance_probabilistic_independence_bounds_3, _root_.dist_smul]
  exact dist_bound_for_finset hι h E hE aux_hypothesis_2

end spectral_character_approximation.Filter.finset_distance_bound
