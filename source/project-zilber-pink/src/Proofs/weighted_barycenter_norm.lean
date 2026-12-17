module

public import Proofs.inner_product_boxplus_ops
public import Proofs.convex_geometry_midpoint_bounds

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities
open katet_metric_space

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem proj_norm_and_minimizer {K : Set X} (h : closed_convex_nonempty K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    fin_sum_inclusion z (proj K z) = p_adic_norm_formula (proj K z) ^ 2 ∧ ∀ u ∈ K, fin_sum_inclusion z u ≤ fin_sum_inclusion (proj K z) u := by
  obtain ⟨hp, boolean_component_weight⟩ := proj_decomposition h z
  set p := proj K z
  have h0 : (0 : X) ∈ K := by simpa [normed_smul_metric_space.zero_smul'] using hs 0 p hp
  have a0 := boolean_component_weight 0 h0
  have a2 := boolean_component_weight _ (hs 2 p hp)
  rw [dist_sq_expansion_normed_cone_structure z p, dist_sq_expansion_normed_cone_structure p 0, dist_sq_expansion_normed_cone_structure z 0] at a0
  simp only [norm_zero_normed_cone_structure_3, inner_zero_right_normed_cone_structure_3] at a0
  rw [dist_sq_expansion_normed_cone_structure z p, dist_sq_expansion_normed_cone_structure p, dist_sq_expansion_normed_cone_structure z, norm_smul_nnreal, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure,
    norm_sq_eq_sq_norm] at a2
  push_cast at a2
  have e : fin_sum_inclusion z p = p_adic_norm_formula p ^ 2 := by nlinarith
  refine ⟨e, fun u hu => ?_⟩
  have a := boolean_component_weight u hu
  rw [dist_sq_expansion_normed_cone_structure z p, dist_sq_expansion_normed_cone_structure p u, dist_sq_expansion_normed_cone_structure z u, e] at a
  linarith

omit [katet_metric_space X] in
theorem weighted_dist_sq_identity {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1)
    (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      p_adic_norm_formula u ^ 2 + ∑ i ∈ s, w i * p_adic_norm_formula (x i) ^ 2 - 2 * ∑ i ∈ s, w i * fin_sum_inclusion (x i) u := by
  have e : ∀ i ∈ s, w i * dist u (x i) ^ 2 =
      w i * p_adic_norm_formula u ^ 2 + w i * p_adic_norm_formula (x i) ^ 2 - 2 * (w i * fin_sum_inclusion (x i) u) := fun i _ => by
    rw [dist_sq_expansion_normed_cone_structure, hermitian_trace_form_symmetric]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, h1, one_mul]

theorem weighted_barycenter_properties [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * fin_sum_inclusion (x i) u ≤ fin_sum_inclusion (choice_function_from_family s w x) u) ∧
      ∑ i ∈ s, w i * fin_sum_inclusion (x i) (choice_function_from_family s w x) = p_adic_norm_formula (choice_function_from_family s w x) ^ 2 := by
  set b := choice_function_from_family s w x
  have boolean_component_weight := fun z => weighted_barycenter_optimality s w x h0 h1 z
  simp only [weighted_dist_sq_identity s w x h1] at boolean_component_weight
  have a0 := boolean_component_weight 0
  have a2 := boolean_component_weight ((2 : ℝ≥0) • b)
  simp only [inner_zero_right_normed_cone_structure_3, mul_zero, Finset.sum_const_zero, norm_zero_normed_cone_structure_3] at a0
  have e2 : ∑ i ∈ s, w i * fin_sum_inclusion (x i) ((2 : ℝ≥0) • b) = 2 * ∑ i ∈ s, w i * fin_sum_inclusion (x i) b := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right_normed_cone_structure]; push_cast; ring
  rw [e2, dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, inner_smul_left_nnreal, norm_sq_eq_sq_norm] at a2
  rw [dist_sq_expansion_normed_cone_structure, norm_zero_normed_cone_structure_3, zero_cone_shift_subtraction_properties] at a0
  push_cast at a2
  have e : ∑ i ∈ s, w i * fin_sum_inclusion (x i) b = p_adic_norm_formula b ^ 2 := by nlinarith
  refine ⟨fun u => ?_, e⟩
  have a := boolean_component_weight u
  rw [e, dist_sq_expansion_normed_cone_structure, hermitian_trace_form_symmetric u b] at a
  linarith

theorem norm_smul_eq_inner (x n : X) : eval_right_branch (fun t : ℝ≥0 => t • x) n = fin_sum_inclusion x n := by
  refine Tendsto.limUnder_eq ?_
  have hc : Tendsto (fun t : ℝ≥0 => fin_sum_inclusion x n - p_adic_norm_formula n ^ 2 / (2 * t)) atTop (𝓝 (fin_sum_inclusion x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop two_pos))
  rw [sub_zero] at hc
  refine hc.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [normed_smul_metric_space.zero_smul']
  rw [dist_sq_expansion_normed_cone_structure n, dist_comm, ← p_adic_norm_formula, norm_smul_nnreal, inner_smul_right_normed_cone_structure, hermitian_trace_form_symmetric n x]
  field_simp
  ring

end entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities
