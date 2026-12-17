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
    inner_product_form z (proj K z) = norm_from_origin (proj K z) ^ 2 ∧ ∀ u ∈ K, inner_product_form z u ≤ inner_product_form (proj K z) u := by
  obtain ⟨hp, boolean_component_weight⟩ := proj_pythagorean_inequality h z
  set p := proj K z
  have h0 : (0 : X) ∈ K := by simpa [normed_smul_metric_space.zero_smul'] using hs 0 p hp
  have a0 := boolean_component_weight 0 h0
  have a2 := boolean_component_weight _ (hs 2 p hp)
  rw [dist_sq_expansion_normed_cone_structure z p, dist_sq_expansion_normed_cone_structure p 0, dist_sq_expansion_normed_cone_structure z 0] at a0
  simp only [norm_zero_normed_cone_structure_3, inner_zero_right_normed_cone_structure_3] at a0
  rw [dist_sq_expansion_normed_cone_structure z p, dist_sq_expansion_normed_cone_structure p, dist_sq_expansion_normed_cone_structure z, norm_smul_nnreal, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure,
    norm_sq_eq_sq_norm] at a2
  push_cast at a2
  have e : inner_product_form z p = norm_from_origin p ^ 2 := by nlinarith
  refine ⟨e, fun u hu => ?_⟩
  have a := boolean_component_weight u hu
  rw [dist_sq_expansion_normed_cone_structure z p, dist_sq_expansion_normed_cone_structure p u, dist_sq_expansion_normed_cone_structure z u, e] at a
  linarith

omit [katet_metric_space X] in
theorem weighted_dist_sq_identity {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1)
    (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      norm_from_origin u ^ 2 + ∑ i ∈ s, w i * norm_from_origin (x i) ^ 2 - 2 * ∑ i ∈ s, w i * inner_product_form (x i) u := by
  have e : ∀ i ∈ s, w i * dist u (x i) ^ 2 =
      w i * norm_from_origin u ^ 2 + w i * norm_from_origin (x i) ^ 2 - 2 * (w i * inner_product_form (x i) u) := fun i _ => by
    rw [dist_sq_expansion_normed_cone_structure, inner_symm_normed_cone_structure]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, h1, one_mul]

theorem weighted_barycenter_properties [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * inner_product_form (x i) u ≤ inner_product_form (choice_function_from_family s w x) u) ∧
      ∑ i ∈ s, w i * inner_product_form (x i) (choice_function_from_family s w x) = norm_from_origin (choice_function_from_family s w x) ^ 2 := by
  set b := choice_function_from_family s w x
  have boolean_component_weight := fun z => weighted_barycenter_optimality s w x h0 h1 z
  simp only [weighted_dist_sq_identity s w x h1] at boolean_component_weight
  have a0 := boolean_component_weight 0
  have a2 := boolean_component_weight ((2 : ℝ≥0) • b)
  simp only [inner_zero_right_normed_cone_structure_3, mul_zero, Finset.sum_const_zero, norm_zero_normed_cone_structure_3] at a0
  have e2 : ∑ i ∈ s, w i * inner_product_form (x i) ((2 : ℝ≥0) • b) = 2 * ∑ i ∈ s, w i * inner_product_form (x i) b := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right_normed_cone_structure]; push_cast; ring
  rw [e2, dist_sq_expansion_normed_cone_structure, norm_smul_nnreal, inner_smul_left_nnreal, norm_sq_eq_sq_norm] at a2
  rw [dist_sq_expansion_normed_cone_structure, norm_zero_normed_cone_structure_3, zero_cone_shift_subtraction_properties] at a0
  push_cast at a2
  have e : ∑ i ∈ s, w i * inner_product_form (x i) b = norm_from_origin b ^ 2 := by nlinarith
  refine ⟨fun u => ?_, e⟩
  have a := boolean_component_weight u
  rw [e, dist_sq_expansion_normed_cone_structure, inner_symm_normed_cone_structure u b] at a
  linarith

theorem norm_smul_eq_inner (x n : X) : eval_right_branch (fun t : ℝ≥0 => t • x) n = inner_product_form x n := by
  refine Tendsto.limUnder_eq ?_
  have hc : Tendsto (fun t : ℝ≥0 => inner_product_form x n - norm_from_origin n ^ 2 / (2 * t)) atTop (𝓝 (inner_product_form x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop two_pos))
  rw [sub_zero] at hc
  refine hc.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [normed_smul_metric_space.zero_smul']
  rw [dist_sq_expansion_normed_cone_structure n, dist_comm, ← norm_from_origin, norm_smul_nnreal, inner_smul_right_normed_cone_structure, inner_symm_normed_cone_structure n x]
  field_simp
  ring

end entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities
