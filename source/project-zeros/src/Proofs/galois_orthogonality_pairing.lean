module
public import Proofs.field_structure_module_gen
public import Proofs.residual_pairing_preservation
public import Proofs.rat_integral_functional
public import Proofs.rat_approximation_structure
public import Proofs.reduction_map_monotonicity
public import Proofs.reduction_map_commutes
public import Proofs.residual_pairing_vanishing

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.galois_orthogonality_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_action_commutes_with_scalar_mult (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) (g : equiv_relabeling_as_monodromy_matrix) (y : w.W.M.F) :
    w.field_map p (g • y) = g • w.field_map p y := by
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def w.W, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def (w.A.res p.1.P)]
  exact masking_structure.restriction_commutes_with_map w.tomasking_structure p g y

theorem orthogonality_disjoint_supports (w : main_construction_data_additive_combinatorics_sieve L) {I I' : Finset pair_index_type_entropy_decomposition_determinant} {y : w.W.M.F} {x : path_x pair_index_type_entropy_decomposition_determinant}
    (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) (hx : x.is_valid_path I') (hxp : x.is_admissible_path_admissible_path_inner_product) (hd : Disjoint I I') : inner_product_form y (w.W.F x) = 0 := by
  haveI := w.toExt.is_dense_field_ext
  rw [inner_symm_normed_cone_structure]
  exact inner_disjoint_support_zero (W := w.W) hd.symm (implies_probabilistic_independence_bounds_5 hxp) (w_function_preserved_under_condition hx) hy

theorem galois_res_orthogonality_nonpositive (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) {I I' : Finset pair_index_type_entropy_decomposition_determinant} {y : w.W.M.F} {x : path_x pair_index_type_entropy_decomposition_determinant}
    (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) (hx : x.is_valid_path I') (hxp : x.is_admissible_path_admissible_path_inner_product) (hd : Disjoint I I') :
    inner_product_form ((w.A.res p.1.P).F x) (w.field_map p y) ≤ 0 := by
  obtain ⟨σ, J, hc, -⟩ := flat_measure_construction hd ∅
  have hfix : ∀ i, σ i • w.field_map p y = w.field_map p y := by
    intro i
    rw [← galois_action_commutes_with_scalar_mult w p]
    congr 1
    refine hy (σ i) (I' ∪ J i) (related_by_perm_on_finset.renaming (hc.H_property i)).1 ?_
    refine Finset.disjoint_union_right.2 ⟨hd, ?_⟩
    exact (Finset.disjoint_of_subset_right Finset.subset_union_left (hc.entropy_dual_neg i)).symm
  have hip : ∀ i, inner_product_form (σ i • (w.A.res p.1.P).F x) (w.field_map p y) = inner_product_form ((w.A.res p.1.P).F x) (w.field_map p y) := by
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
  refine nonpositive_from_sublinear_growth (D := norm_from_origin ((w.A.res p.1.P).F x) * norm_from_origin (w.field_map p y)) fun N hN => ?_
  have hsum := sum_dist_le_centroid_dist (fun i => σ i • (w.A.res p.1.P).F x) N (w.field_map p y)
  simp only [hip, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  rw [centroid_eq_average] at hsum
  have hn := scaled_average_norm_bound (X := (w.A.res p.1.P).M.F) hc' (implies_probabilistic_independence_bounds_5 (W := w.A.res p.1.P) hxp)
    (w_function_preserved_under_condition (W := w.A.res p.1.P) hx) hN
  calc (N : ℝ) * inner_product_form ((w.A.res p.1.P).F x) (w.field_map p y)
      ≤ inner_product_form (normed_smul_metric_space.average_in_convex_set (fun i => σ i • (w.A.res p.1.P).F x) N) (w.field_map p y) := hsum
    _ ≤ norm_from_origin (normed_smul_metric_space.average_in_convex_set (fun i => σ i • (w.A.res p.1.P).F x) N) * norm_from_origin (w.field_map p y) :=
        (le_abs_self _).trans (inner_le_norm_mul_norm_normed_cone_structure_3 _ _)
    _ ≤ norm_from_origin ((w.A.res p.1.P).F x) * √N * norm_from_origin (w.field_map p y) := by
      rw [← two_sequences_coincide]
      exact mul_le_mul_of_nonneg_right hn (by unfold norm_from_origin; exact dist_nonneg)
    _ = norm_from_origin ((w.A.res p.1.P).F x) * norm_from_origin (w.field_map p y) * √N := by ring

theorem additivity_of_map_on_kernel_pair (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) {y z : w.W.M.F} (h0 : inner_product_form y z = 0)
    (h1 : inner_product_form (w.field_map p y) (w.field_map p z) = 0) : w.field_map p (y ⊞₂ z) = w.field_map p y ⊞₂ w.field_map p z := by
  have hdist : dist (w.field_map p y) (w.field_map p z) = dist y z := by
    have h2 : dist (w.field_map p y) (w.field_map p z) ^ 2 = dist y z ^ 2 := by
      rw [dist_sq_expansion_normed_cone_structure, dist_sq_expansion_normed_cone_structure, (masking_structure.restriction_preserves_invariants w.tomasking_structure p y).2, (masking_structure.restriction_preserves_invariants w.tomasking_structure p z).2, h0, h1]
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2
  have hlip : LipschitzWith 1 (w.field_map p) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa using masking_structure.restriction_is_contraction w.tomasking_structure p a b
  exact isometry_preserves_midpoint_sum hlip (fun a u => (w.res p).commutes_with_smul a u) hdist

theorem map_preserves_independent_sum (w : main_construction_data_additive_combinatorics_sieve L) (p : place_type_measure_minkowski_constructions L) {Γ Δ : Type} {def_height_bounds_and_constructions_4 : product_finite_type → Γ} {Z : product_finite_type → Δ} {y : w.W.M.F}
    (hy : probabilistic_independence_bounds.stabilizer_of_coloring def_height_bounds_and_constructions_4 y) (hc : y.step_mean = 0) (hind : Indep def_height_bounds_and_constructions_4 Z) (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) :
    w.field_map p (y ⊞₂ kernel_quotient_path_construction w.W Z) = w.field_map p y ⊞₂ kernel_quotient_path_construction (w.A.res p.1.P) Z := by
  obtain ⟨g, I, I', hd, hX, hW'⟩ := renaming_stabilizer_and_projections.cardinality_injection_bound hind
  have hfl_result : Loc (loc_action g Z) := ⟨I', hW'⟩
  have hon : (path_x.F (Setoid.ker (loc_action g Z))).is_valid_path I' := path_x.map_F_preserves_support (probabilistic_independence_bounds.depends_on_iff_ker_partition.1 hW')
  have det_function_exists : (path_x.F (Setoid.ker (loc_action g Z))).is_admissible_path_admissible_path_inner_product := kernel_quotient_valid hfl_result
  have w_mem : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (g • y) := by
    intro h I'' h_aeval_eq_5 hdisj
    have h_reindex_conj : loc_action (g⁻¹ * h * g) def_height_bounds_and_constructions_4 = def_height_bounds_and_constructions_4 := by
      rw [kernel_distance_bounds.rename_mul, kernel_distance_bounds.rename_mul, probabilistic_independence_bounds.Renaming.renaming_fixes_independent_probabilistic_independence_bounds h_aeval_eq_5 hdisj.symm hX,
        kernel_distance_bounds.group_action_cancel]
    have := hy (g⁻¹ * h * g) h_reindex_conj
    rw [mul_smul, mul_smul] at this
    have h2 := congrArg (g • ·) this
    simpa [smul_smul] using h2
  have hq : inner_product_form (g • y) (w.W.F (path_x.F (Setoid.ker (loc_action g Z)))) = 0 := orthogonality_disjoint_supports w w_mem hon det_function_exists hd
  have h0 : inner_product_form (w.field_map p (g • y)) ((w.A.res p.1.P).F (path_x.F (Setoid.ker (loc_action g Z)))) = 0 := by
    refine le_antisymm ?_ ?_
    · rw [inner_symm_normed_cone_structure]
      exact galois_res_orthogonality_nonpositive w p w_mem hon det_function_exists hd
    · have := (w.res p).integral_monotone_in_distance (g • y) (w.W.F (path_x.F (Setoid.ker (loc_action g Z))))
      change inner_product_form _ _ ≤ inner_product_form (w.field_map p _) (w.field_map p _) at this
      rwa [hq, masking_structure.res_map_compatibility w.tomasking_structure p _ det_function_exists] at this
  have h_main_bound_3 : w.field_map p (kernel_quotient_path_construction w.W (loc_action g Z)) = kernel_quotient_path_construction (w.A.res p.1.P) (loc_action g Z) := projection_commutes_with_local_section w.tomasking_structure p hfl_result
  have key : w.field_map p (g • y ⊞₂ kernel_quotient_path_construction w.W (loc_action g Z)) = w.field_map p (g • y) ⊞₂ kernel_quotient_path_construction (w.A.res p.1.P) (loc_action g Z) := by
    rw [additivity_of_map_on_kernel_pair w p ?_ ?_, h_main_bound_3]
    · simpa only [kernel_quotient_path_construction] using hq
    · rw [h_main_bound_3]
      simpa only [kernel_quotient_path_construction] using h0
  have h_rk_apply : ∀ {K : Type} [Field K] (V : admissible_structure_entropy_decomposition_determinant K) (u : V.M.F),
      g⁻¹ • (g • u ⊞₂ kernel_quotient_path_construction V (loc_action g Z)) = u ⊞₂ kernel_quotient_path_construction V Z := by
    intro K _ V u
    rw [← W_equivariance g one_point_weighted_sum_probabilistic_independence_bounds, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def V g⁻¹, admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action]
    simp only [← admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, inv_smul_smul]
  rw [← h_rk_apply w.W y, galois_action_commutes_with_scalar_mult w p, key, galois_action_commutes_with_scalar_mult w p, h_rk_apply (w.A.res p.1.P)]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.galois_orthogonality_approximation
