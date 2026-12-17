module

public import Proofs.infop_inner_product_identities
public import Proofs.convex_projection_bounds

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities
open katet_metric_space

variable {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X]

theorem projection_minimizes_distance_normed_cone_structure {K : Set X} (h : closed_convex_nonempty K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    inner_product_form z (proj K z) = norm_from_origin (proj K z) ^ 2 ∧ ∀ u ∈ K, inner_product_form z u ≤ inner_product_form (proj K z) u := by
  have key : ∀ u ∈ K, norm_from_origin (proj K z) ^ 2 + inner_product_form z u ≤ inner_product_form z (proj K z) + inner_product_form (proj K z) u := fun u hu => by
    have := (proj_pythagorean_inequality h z).2 u hu
    simp only [dist_sq_formula_geodesic_square_embedding] at this
    linarith
  have h₀ := key _ (hs 0 _ (proj_mem h z))
  have h₂ := key _ (hs 2 _ (proj_mem h z))
  simp only [bregman_smul_right, inner_self_eq_norm_sq_normed_cone_structure_2, NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  exact ⟨by linarith, fun u hu => by linarith [key u hu]⟩

omit [katet_metric_space X] in
theorem weighted_squared_distance_identity {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h1 : ∑ i ∈ s, w i = 1) (u : X) :
    ∑ i ∈ s, w i * dist u (x i) ^ 2 =
      norm_from_origin u ^ 2 + ∑ i ∈ s, w i * norm_from_origin (x i) ^ 2 - 2 * ∑ i ∈ s, w i * inner_product_form (x i) u := by
  rw [← one_mul (norm_from_origin u ^ 2), ← h1, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [dist_sq_formula_geodesic_square_embedding, dist_symm_normed_cone_structure]; ring

theorem weighted_average_projection_bound [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
    (h1 : ∑ i ∈ s, w i = 1) : (∀ u, ∑ i ∈ s, w i * inner_product_form (x i) u ≤ inner_product_form (choice_function_from_family s w x) u) ∧
      ∑ i ∈ s, w i * inner_product_form (x i) (choice_function_from_family s w x) = norm_from_origin (choice_function_from_family s w x) ^ 2 := by
  have key : ∀ u, norm_from_origin (choice_function_from_family s w x) ^ 2 + ∑ i ∈ s, w i * inner_product_form (x i) u ≤
      ∑ i ∈ s, w i * inner_product_form (x i) (choice_function_from_family s w x) + inner_product_form (choice_function_from_family s w x) u := fun u => by
    have := weighted_centroid_distance_inequality s w x h0 h1 u
    rw [weighted_squared_distance_identity s w x h1, weighted_squared_distance_identity s w x h1, dist_sq_formula_geodesic_square_embedding, dist_symm_normed_cone_structure u] at this
    linarith
  have hsum : ∀ a : ℝ≥0, ∑ i ∈ s, w i * inner_product_form (x i) (a • choice_function_from_family s w x) = a * ∑ i ∈ s, w i * inner_product_form (x i) (choice_function_from_family s w x) :=
    fun a => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [bregman_smul_right]; ring
  have h₀ := key ((0 : ℝ≥0) • choice_function_from_family s w x)
  have h₂ := key ((2 : ℝ≥0) • choice_function_from_family s w x)
  rw [hsum, bregman_smul_right, inner_self_eq_norm_sq_normed_cone_structure_2] at h₀ h₂
  rw [NNReal.coe_zero] at h₀
  rw [NNReal.coe_ofNat] at h₂
  exact ⟨fun u => by linarith [key u], by linarith⟩

theorem seminorm_scalar_mul (x n : X) : eval_right_branch (fun t : ℝ≥0 => t • x) n = inner_product_form x n := by
  refine Tendsto.limUnder_eq ?_
  have h₁ : Tendsto (fun t : ℝ≥0 => inner_product_form x n - norm_from_origin n ^ 2 / 2 / (t : ℝ)) atTop (𝓝 (inner_product_form x n - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.2 tendsto_id))
  rw [sub_zero] at h₁
  refine h₁.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
  have ht' : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 ht.ne'
  simp only [dist_sq_formula_geodesic_square_embedding, zero_smul', norm_zero_normed_cone_structure_2, inner_zero_right_normed_cone_structure_2, bregman_smul_right, dist_symm_normed_cone_structure n x]
  field_simp
  ring

end entropy_decomposition_determinant.normed_smul_metric_space.inner_product_identities
