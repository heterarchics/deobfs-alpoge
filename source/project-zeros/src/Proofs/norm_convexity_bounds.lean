module
public import Proofs.averaged_smoothed_function

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense]
variable {I₀ : Finset pair_index_type_entropy_decomposition_determinant} {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : linear_recurrence_and_polynomial_bounds p W.M}

theorem norm_convexity_midpoint (hG : ∀ g ∈ G, loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀) {η : ℝ} {u u' : W.M.F} (hu : approximation_within_eta I₀ η u)
    (hu' : approximation_within_eta I₀ η u') (θ : ℝ≥0) :
    (averaged_smoothed_function_with_offset I₀ G s t w θ u + averaged_smoothed_function_with_offset I₀ G s t w θ u') / 2 ≤
      averaged_smoothed_function_with_offset I₀ G s t w θ (mid u u') + 2 * η * (t * norm_from_origin w) := by
  have hfix : ∀ x : W.M.F, stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) x) := fun x =>
    (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed (coordinate_projection_probabilistic_independence_bounds I₀)).1 (fixed_set_of_cocycle_nonempty_closed (coordinate_projection_probabilistic_independence_bounds I₀)).2 x).1
  set v := preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u with v_def_2
  set v' := preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u' with hv'_def
  have boolean_component_weight : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) v := hfix u
  have hv' : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) v' := hfix u'
  have hm : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) (mid v v') :=
    (convex_cone_with_addition.closed_convex_cone_implies_closed_convex_nonempty (fixed_set_of_cocycle_nonempty_closed (coordinate_projection_probabilistic_independence_bounds I₀)).1 (fixed_set_of_cocycle_nonempty_closed (coordinate_projection_probabilistic_independence_bounds I₀)).2).convex v boolean_component_weight v' hv' (1 / 2)
      ⟨by norm_num, by norm_num⟩
  have hmid : mid v v' ⊞₂ θ • indexed_module_construction W I₀ = mid (v ⊞₂ θ • indexed_module_construction W I₀) (v' ⊞₂ θ • indexed_module_construction W I₀) := by
    have := midpoint_commutes_with_translation (W := W) (hG 1 G.one_mem) boolean_component_weight hv' θ
    simpa only [one_smul] using this
  have hc := averaged_smoothed_function_measurable (G := G) (s := s) (t := t) (w := w) (v ⊞₂ θ • indexed_module_construction W I₀)
    (v' ⊞₂ θ • indexed_module_construction W I₀) (1 / 2) ⟨by norm_num, by norm_num⟩
  have h3 : (averaged_smoothed_function_with_offset I₀ G s t w θ v + averaged_smoothed_function_with_offset I₀ G s t w θ v') / 2 ≤
      averaged_smoothed_function_with_offset I₀ G s t w θ (mid v v') := by
    rw [averaged_smoothed_offset_simplification hG boolean_component_weight θ, averaged_smoothed_offset_simplification hG hv' θ, averaged_smoothed_offset_simplification hG hm θ, hmid]
    have e : mid (v ⊞₂ θ • indexed_module_construction W I₀) (v' ⊞₂ θ • indexed_module_construction W I₀) =
        convex_comb_preserved (v ⊞₂ θ • indexed_module_construction W I₀) (v' ⊞₂ θ • indexed_module_construction W I₀) (1 / 2) := rfl
    rw [e]
    linarith
  have h1 := averaged_smoothed_offset_lipschitz (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ u v
  have h2 := averaged_smoothed_offset_lipschitz (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ u' v'
  have h4 := averaged_smoothed_offset_lipschitz (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ (mid v v') (mid u u')
  have h5 : dist (mid v v') (mid u u') ≤ (dist u v + dist u' v') / 2 := by
    rw [normed_smul_metric_space.midpoint_eq_half_midpoint_sum, normed_smul_metric_space.midpoint_eq_half_midpoint_sum, normed_smul_metric_space.dist_smul_nnreal]
    have hb := normed_smul_metric_space.op_lipschitz v v' u u'
    rw [dist_comm v u, dist_comm v' u'] at hb
    have : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [this]
    linarith
  have hL : 0 ≤ (t : ℝ) * norm_from_origin w := mul_nonneg t.2 (norm_nonneg_normed_cone_structure_3 w)
  have hη : 0 ≤ η := le_trans dist_nonneg hu
  have ceiling_quotient_formula := mul_le_mul_of_nonneg_left (show dist u v ≤ η from hu) hL
  have degree_formula_local_embedding_approximation := mul_le_mul_of_nonneg_left (show dist u' v' ≤ η from hu') hL
  have hu0 : dist u v ≤ η := hu
  have h_eval_ne_zero_2 : dist u' v' ≤ η := hu'
  have unit_shift_lemma : (t : ℝ) * norm_from_origin w * dist (mid v v') (mid u u') ≤ (t : ℝ) * norm_from_origin w * η := by
    apply mul_le_mul_of_nonneg_left _ hL
    linarith
  nlinarith

theorem norm_half_shift_bound (hG : ∀ g ∈ G, loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀) {η : ℝ} {u : W.M.F} (hu : approximation_within_eta I₀ η u)
    (e : ℝ≥0) :
    averaged_smoothed_function_with_offset I₀ G s t w (1 / 2 + e) (u ⊞₂ (1 / 2 : ℝ≥0) • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) ≤
      averaged_smoothed_function_with_offset I₀ G s t w e u + 2 * η * (t * norm_from_origin w) := by
  have hfix : ∀ x : W.M.F, stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) x) := fun x =>
    (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed (coordinate_projection_probabilistic_independence_bounds I₀)).1 (fixed_set_of_cocycle_nonempty_closed (coordinate_projection_probabilistic_independence_bounds I₀)).2 x).1
  set v := preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u with v_def_2
  have boolean_component_weight : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) v := hfix u
  have e1 : averaged_smoothed_function_with_offset I₀ G s t w (1 / 2 + e) (v ⊞₂ (1 / 2 : ℝ≥0) • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) =
      averaged_smoothed_function_with_offset I₀ G s t w e v := by
    unfold averaged_smoothed_function_with_offset
    refine Finset.expect_congr rfl fun g _ => ?_
    rw [binary_op_half_shift_identity (hG g g.2) boolean_component_weight e]
  have h1 := averaged_smoothed_offset_lipschitz (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) (1 / 2 + e)
    (u ⊞₂ (1 / 2 : ℝ≥0) • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) (v ⊞₂ (1 / 2 : ℝ≥0) • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀))
  have h2 := averaged_smoothed_offset_lipschitz (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) e v u
  have hd : dist (u ⊞₂ (1 / 2 : ℝ≥0) • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) (v ⊞₂ (1 / 2 : ℝ≥0) • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) ≤ dist u v := by
    have := normed_smul_metric_space.op_lipschitz u ((1 / 2 : ℝ≥0) • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀)) v ((1 / 2 : ℝ≥0) • kernel_quotient_path_construction W (coordinate_projection_probabilistic_independence_bounds I₀))
    simpa using this
  have hL : 0 ≤ (t : ℝ) * norm_from_origin w := mul_nonneg t.2 (norm_nonneg_normed_cone_structure_3 w)
  have ceiling_quotient_formula := mul_le_mul_of_nonneg_left (le_trans hd hu) hL
  have degree_formula_local_embedding_approximation := mul_le_mul_of_nonneg_left (show dist v u ≤ η by rw [dist_comm]; exact hu) hL
  rw [e1] at h1
  nlinarith

theorem norm_lift_distance_bound (hG : ∀ g ∈ G, loc_action g (coordinate_projection_probabilistic_independence_bounds I₀) = coordinate_projection_probabilistic_independence_bounds I₀) {η : ℝ} {u : W.M.F} (hu : exists_coloring_stabilizer_probabilistic_independence_bounds_3 u)
    (hη : approximation_within_eta I₀ η u) (e : ℝ≥0) (hx : approximation_within_eta I₀ η (entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W e u))
    (hpr : dist (Lift.proj_fixed_points G (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u ⊞₂ e • indexed_module_construction W I₀)) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u ⊞₂ e • indexed_module_construction W I₀)) ≤ η) :
    averaged_smoothed_function_with_offset I₀ G s t w e u ≤ martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) (t • entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W e u) w + 5 * η * (t * norm_from_origin w) := by
  have hfix : ∀ x : W.M.F, stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) x) := fun x =>
    (projection_properties_probabilistic_independence_bounds_3 (fixed_set_of_cocycle_nonempty_closed (coordinate_projection_probabilistic_independence_bounds I₀)).1 (fixed_set_of_cocycle_nonempty_closed (coordinate_projection_probabilistic_independence_bounds I₀)).2 x).1
  set v := preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) u with v_def_2
  have boolean_component_weight : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) v := hfix u
  have hB : (partition_block.identity_basis I₀).Is (coordinate_projection_probabilistic_independence_bounds I₀) := independent_family_measure.is_iff_ker_eq_independent_family_measure_3.2 (ker_indicator_eq_partition I₀)
  have h_k_g_snd : entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W e v = preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) (v ⊞₂ e • indexed_module_construction W I₀) := by
    rw [eq_G_minus hB boolean_component_weight e]
    simp [partition_block.tag_negate, partition_block.identity_basis]
  have hcf : stabilizer_of_coloring (coordinate_projection_probabilistic_independence_bounds I₀) (entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W e v) := flow_preserves_measurability (independent_family_measure.reindex_is_local I₀) boolean_component_weight e
  have h5 : averaged_smoothed_function G s t w (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) (v ⊞₂ e • indexed_module_construction W I₀)) =
      martingale_type_via_monotone_linear_growth.lipschitz_extension (onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) (t • entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W e v) w := by
    rw [← h_k_g_snd]
    unfold averaged_smoothed_function
    have hg : ∀ g : G, (g : equiv_relabeling_as_monodromy_matrix) • entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W e v = entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W e v :=
      fun g => hcf g (hG g g.2)
    simp only [hg]
    exact Finset.expect_const ⟨⟨1, G.one_mem⟩, Finset.mem_univ _⟩ _
  have h1 := averaged_smoothed_offset_lipschitz (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) e u v
  have h2 := averaged_smoothed_offset_simplification (s := s) (t := t) (w := w) hG boolean_component_weight e
  have h3 := averaged_smoothed_function_lift_bound (G := G) (s := s) (t := t) (w := w) (v ⊞₂ e • indexed_module_construction W I₀)
  have h4 := averaged_smoothed_function_lipschitz (G := G) (s := s) (t := t) (w := w) (Lift.proj_fixed_points G (v ⊞₂ e • indexed_module_construction W I₀))
    (preserves_truncation (coordinate_projection_probabilistic_independence_bounds I₀) (v ⊞₂ e • indexed_module_construction W I₀))
  have reduction_coordinate_height_dichotomy := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z (ξ := w) (s := onepoint_embedding_zmodp_to_k (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p) p s) (z := t • entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W e v)
    (z' := t • entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W e u)
  rw [normed_smul_metric_space.dist_smul_nnreal] at reduction_coordinate_height_dichotomy
  have z_sub_x_ne_zero : dist (entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W e v) (entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W e u) ≤ dist v u :=
    flow_is_contraction (stabilizer_of_coloring.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer boolean_component_weight (independent_family_measure.reindex_is_local I₀)) hu e
  have hL : 0 ≤ (t : ℝ) * norm_from_origin w := mul_nonneg t.2 (norm_nonneg_normed_cone_structure_3 w)
  have huv : dist u v ≤ η := hη
  have h_cc_nonzero : 0 ≤ η := le_trans dist_nonneg huv
  have hvu : dist v u ≤ η := by rw [dist_comm]; exact huv
  have ceiling_quotient_formula := mul_le_mul_of_nonneg_left huv hL
  have degree_formula_local_embedding_approximation := mul_le_mul_of_nonneg_left hpr hL
  have unit_shift_lemma : (t : ℝ) * dist (entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W e v) (entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W e u) * norm_from_origin w ≤
      (t : ℝ) * norm_from_origin w * η := by
    have := mul_le_mul_of_nonneg_left (le_trans z_sub_x_ne_zero hvu) hL
    nlinarith [norm_nonneg_normed_cone_structure_3 w, t.2, dist_nonneg (x := entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W e v) (y := entropy_decomposition_determinant.probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W e u)]
  nlinarith

end additive_combinatorics_sieve
