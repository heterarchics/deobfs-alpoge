module

public import Proofs.entropy_step_convolution
public import Proofs.convex_cone_partial_sums
public import Proofs.dense_module_construction
public import Proofs.independent_uniform_measure
public import Proofs.submodule_coloring_predicate
public import Proofs.normed_cone_structure
public import Proofs.probabilistic_independence_bounds_4
public import Proofs.bounded_orbit_measure_convexity
public import Proofs.swap_symmetric_centroid
public import Proofs.renaming_dependent_functions
public import Proofs.admissible_density_projection
public import Proofs.stochastic_independence
public import Proofs.renaming_agreement_properties
public import Proofs.coordinate_dependence_reindex
public import Proofs.kernel_equivariance_local

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space probabilistic_independence_bounds

theorem two_sequences_coincide {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (u : ℕ → X) :
    ∀ N, probabilistic_independence_bounds.average_in_convex_set u N = normed_smul_metric_space.average_in_convex_set u N
  | 0 => rfl
  | N + 1 => by rw [probabilistic_independence_bounds.average_in_convex_set, normed_smul_metric_space.average_in_convex_set, two_sequences_coincide u N]

theorem pairing_vanishes_on_disjoint_supports {A : matroid_structure_entropy_decomposition_determinant_3} {I I' : Finset pair_index_type_entropy_decomposition_determinant} {y : A.M.F} {x : path_x pair_index_type_entropy_decomposition_determinant}
    (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) (hx : x.is_valid_path I') (hxp : x.is_admissible_path_admissible_path_inner_product) (hd : Disjoint I I') : inner_product_form y (A.F x) = 0 := by
  rw [inner_symm_normed_cone_structure]
  exact inner_disjoint_support_zero (W := A.toadmissible_structure_entropy_decomposition_determinant) hd.symm (implies_probabilistic_independence_bounds_5 hxp) (w_function_preserved_under_condition hx) hy

theorem residual_pairing_nonpositive {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes) {I I' : Finset pair_index_type_entropy_decomposition_determinant} {y : A.M.F} {x : path_x pair_index_type_entropy_decomposition_determinant}
    (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) (hx : x.is_valid_path I') (hxp : x.is_admissible_path_admissible_path_inner_product) (hd : Disjoint I I') :
    inner_product_form ((A.res P).F x) (A.field_map P y) ≤ 0 := by
  obtain ⟨σ, J, hc, -⟩ := flat_measure_construction hd ∅
  have hfix : ∀ i, σ i • A.field_map P y = A.field_map P y := by
    intro i
    rw [← projection_commutes_with_smul_probabilistic_independence_bounds_3]
    congr 1
    refine hy (σ i) (I' ∪ J i) (related_by_perm_on_finset.renaming (hc.H_property i)).1 ?_
    refine Finset.disjoint_union_right.2 ⟨hd, ?_⟩
    exact (Finset.disjoint_of_subset_right Finset.subset_union_left (hc.entropy_dual_neg i)).symm
  have hip : ∀ i, inner_product_form (σ i • (A.res P).F x) (A.field_map P y) = inner_product_form ((A.res P).F x) (A.field_map P y) := by
    intro i
    conv_lhs => rw [← hfix i]
    simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_3]
  have hc' : disjoint_partition_structure ∅ I' σ J :=
    { disjoint_i_i1 := Finset.disjoint_empty_left _
      H_property := hc.H_property
      entropy_dual_neg := fun k => by
        rw [Finset.empty_union]
        exact Finset.disjoint_of_subset_right Finset.subset_union_right (hc.entropy_dual_neg k)
      disjoint_spans_preserved := hc.disjoint_spans_preserved }
  refine nonpositive_from_sublinear_growth (D := norm_from_origin ((A.res P).F x) * norm_from_origin (A.field_map P y)) fun N hN => ?_
  have hsum := sum_dist_le_centroid_dist (fun i => σ i • (A.res P).F x) N (A.field_map P y)
  simp only [hip, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [centroid_eq_average] at hsum
  have hn := scaled_average_norm_bound (X := (A.res P).M.F) hc' (implies_probabilistic_independence_bounds_5 (W := A.res P) hxp)
    (w_function_preserved_under_condition (W := A.res P) hx) hN
  calc (N : ℝ) * inner_product_form ((A.res P).F x) (A.field_map P y)
      ≤ inner_product_form (normed_smul_metric_space.average_in_convex_set (fun i => σ i • (A.res P).F x) N) (A.field_map P y) := hsum
    _ ≤ norm_from_origin (normed_smul_metric_space.average_in_convex_set (fun i => σ i • (A.res P).F x) N) * norm_from_origin (A.field_map P y) := (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_3 _ _)
    _ ≤ norm_from_origin ((A.res P).F x) * √N * norm_from_origin (A.field_map P y) := by
      rw [← two_sequences_coincide]
      exact mul_le_mul_of_nonneg_right hn (by unfold norm_from_origin; exact dist_nonneg)
    _ = norm_from_origin ((A.res P).F x) * norm_from_origin (A.field_map P y) * √N := by ring

theorem residual_additive_on_orthogonal_pair {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes) {y z : A.M.F} (h0 : inner_product_form y z = 0)
    (h1 : inner_product_form (A.field_map P y) (A.field_map P z) = 0) : A.field_map P (y ⊞₂ z) = A.field_map P y ⊞₂ A.field_map P z := by
  have hdist : dist (A.field_map P y) (A.field_map P z) = dist y z := by
    have h2 : dist (A.field_map P y) (A.field_map P z) ^ 2 = dist y z ^ 2 := by
      rw [dist_sq_expansion_normed_cone_structure, dist_sq_expansion_normed_cone_structure, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, h0, h1]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2
  exact isometry_preserves_midpoint_sum (matroid_structure_entropy_decomposition_determinant_3.restriction_is_contraction P) (matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul P) hdist

theorem residual_vanishing_and_additivity {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes) {I I' : Finset pair_index_type_entropy_decomposition_determinant} {y : A.M.F} {x : path_x pair_index_type_entropy_decomposition_determinant}
    (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) (hc : y.step_mean = 0) (hx : x.is_valid_path I') (hxp : x.is_admissible_path_admissible_path_inner_product) (hd : Disjoint I I') :
    inner_product_form (A.field_map P y) ((A.res P).F x) = 0 ∧ A.field_map P (y ⊞₂ A.F x) = A.field_map P y ⊞₂ (A.res P).F x := by
  have h0 : inner_product_form y (A.F x) = 0 := pairing_vanishes_on_disjoint_supports hy hx hxp hd
  have hip : inner_product_form (A.field_map P y) ((A.res P).F x) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [inner_symm_normed_cone_structure]
      exact residual_pairing_nonpositive P hy hx hxp hd
    · have := matroid_structure_entropy_decomposition_determinant_3.integral_monotone_in_distance P y (A.F x)
      rwa [h0, matroid_structure_entropy_decomposition_determinant_3.commutes_with_F P hxp] at this
  refine ⟨hip, ?_⟩
  rw [residual_additive_on_orthogonal_pair P h0 (by rwa [matroid_structure_entropy_decomposition_determinant_3.commutes_with_F P hxp]), matroid_structure_entropy_decomposition_determinant_3.commutes_with_F P hxp]

theorem map_preserves_independent_sum {A : matroid_structure_entropy_decomposition_determinant_3} (P : Nat.Primes) {Γ Δ : Type} {X : product_finite_type → Γ} {W : product_finite_type → Δ} {y : A.M.F}
    (hy : stabilizer_of_coloring X y) (hc : y.step_mean = 0) (hind : Indep X W) (hW : Loc W) (c : ℝ≥0) :
    A.field_map P (y ⊞₂ c • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant W) = A.field_map P y ⊞₂ c • kernel_quotient_path_construction (A.res P) W := by
  obtain ⟨g, I, I', hd, hX, hW'⟩ := renaming_stabilizer_and_projections.cardinality_injection_bound hind
  have hfl_result : Loc (loc_action g W) := ⟨I', hW'⟩
  have hon : (path_x.F (Setoid.ker (loc_action g W))).is_valid_path I' := path_x.map_F_preserves_support (probabilistic_independence_bounds.depends_on_iff_ker_partition.1 hW')
  have det_function_exists : (path_x.F (Setoid.ker (loc_action g W))).is_admissible_path_admissible_path_inner_product := kernel_quotient_valid hfl_result
  have w_mem : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (g • y) := by
    intro h I'' h_aeval_eq_5 hdisj
    have h_reindex_conj : loc_action (g⁻¹ * h * g) X = X := by
      rw [kernel_distance_bounds.rename_mul, kernel_distance_bounds.rename_mul, probabilistic_independence_bounds.Renaming.renaming_fixes_independent_probabilistic_independence_bounds h_aeval_eq_5 hdisj.symm hX,
        kernel_distance_bounds.group_action_cancel]
    have := hy (g⁻¹ * h * g) h_reindex_conj
    rw [mul_smul, mul_smul] at this
    have h2 := congrArg (g • ·) this
    simpa [smul_smul] using h2
  have h_sieve_weight_2 : (g • y).step_mean = 0 := by rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2, hc]
  obtain ⟨h0, -⟩ := residual_vanishing_and_additivity P w_mem h_sieve_weight_2 hon det_function_exists hd
  have hq : inner_product_form (g • y) (A.F (path_x.F (Setoid.ker (loc_action g W)))) = 0 := pairing_vanishes_on_disjoint_supports w_mem hon det_function_exists hd
  have key : A.field_map P (g • y ⊞₂ c • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (loc_action g W)) =
      A.field_map P (g • y) ⊞₂ c • kernel_quotient_path_construction (A.res P) (loc_action g W) := by
    have h_main_bound_3 : A.field_map P (c • kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (loc_action g W)) = c • kernel_quotient_path_construction (A.res P) (loc_action g W) := by
      rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, projection_commutes_with_local_section P hfl_result]
    rw [residual_additive_on_orthogonal_pair P ?_ ?_, h_main_bound_3]
    · simp only [kernel_quotient_path_construction, inner_smul_right_normed_cone_structure]
      rw [hq, mul_zero]
    · rw [h_main_bound_3]
      simp only [kernel_quotient_path_construction, inner_smul_right_normed_cone_structure]
      rw [h0, mul_zero]
  have h_rk_apply : ∀ {K : Type} [Field K] (V : admissible_structure_entropy_decomposition_determinant K) (u : V.M.F),
      g⁻¹ • (g • u ⊞₂ c • kernel_quotient_path_construction V (loc_action g W)) = u ⊞₂ c • kernel_quotient_path_construction V W := by
    intro K _ V u
    rw [← W_equivariance g hW, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def V g⁻¹, admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action, admissible_structure_entropy_decomposition_determinant.action_commutes_with_smul]
    simp only [← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, inv_smul_smul]
  rw [← h_rk_apply A.toadmissible_structure_entropy_decomposition_determinant y, projection_commutes_with_smul_probabilistic_independence_bounds_3, key, projection_commutes_with_smul_probabilistic_independence_bounds_3, h_rk_apply (A.res P)]

end additive_combinatorics_sieve
