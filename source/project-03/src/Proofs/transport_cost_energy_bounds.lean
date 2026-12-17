module

public import Proofs.l2_norm_properties
public import Proofs.step_function_integrated_degree
public import Proofs.rational_approximation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.specialization_data_local_embedding_approximation
open normed_smul_metric_space

theorem norm_subadditive_sieve_projection_bounds {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y : X) : norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  simpa [norm_from_origin] using shift_isometry x y 0 0

theorem norm_bound_by_dist {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x y : X) : norm_from_origin x ≤ dist x y + norm_from_origin y := dist_triangle x y 0

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {hM : M.top_val = 1} {L : valuation_extension_structure M hM}
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R m ε : ℝ} {z : ι → M.F} {ξ ζ : step_function_structure_entropy_decomposition_determinant L.S}

abbrev distance_p1X_2L (L : valuation_extension_structure M hM) (ν : ι → K) (z : ι → M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : ℝ :=
  root_mean_square fun i => dist (z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ)

omit [Nonempty ι] in
theorem loss_decomposition (z : ι → M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : L.quadratic_energy_functional ν ϑ z ξ = distance_p1X_2L L ν z ξ ^ 2 / 2 + ϑ * (L.integrated_degree ξ).toReal := by
  rw [l2_norm_sq_eq_sum_sq, valuation_extension_structure.quadratic_energy_functional]

theorem cost_and_regularization_bounds (h : L.quadratic_energy_minimizer ν ϑ z ξ) (h_threshold_pos : 0 ≤ ϑ) (hz : ∀ i, norm_from_origin (z i) ≤ m) :
    distance_p1X_2L L ν z ξ ≤ m ∧ ϑ * (L.integrated_degree ξ).toReal ≤ m ^ 2 / 2 := by
  have hm : 0 ≤ m := (norm_nonneg_normed_cone_structure_2 _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, norm_from_origin (z i) ^ 2) ≤ m ^ 2 :=
    Finset.expect_le Finset.univ_nonempty fun i _ => pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) (hz i) 2
  have en := h.optimal_center_energy_variance_bound
  rw [loss_decomposition] at en
  have dg : 0 ≤ ϑ * (L.integrated_degree ξ).toReal := by positivity
  exact ⟨(abs_le_of_sq_le_sq' (by linarith) hm).2, by linarith [sq_nonneg (distance_p1X_2L L ν z ξ)]⟩

theorem norm_bound_from_bounded_z (h : L.quadratic_energy_minimizer ν ϑ z ξ) (h_threshold_pos : 0 ≤ ϑ) (hz : ∀ i, norm_from_origin (z i) ≤ m) : norm_from_origin ξ ≤ m := by
  have hm : 0 ≤ m := (norm_nonneg_normed_cone_structure_2 _).trans (hz (Classical.arbitrary ι))
  have mean : (𝔼 i, inner_product_form (z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ)) ≤ m * norm_from_origin ξ :=
    Finset.expect_le Finset.univ_nonempty fun i _ => (le_abs_self _).trans <| (inner_le_norm_mul_norm_normed_cone_structure_2 _ _).trans <| by
      rw [L.shift_preserves_norm]
      exact mul_le_mul_of_nonneg_right (hz i) (norm_nonneg_normed_cone_structure_2 _)
  have self := h.optimal_center_energy_equals_squared_radius
  have dg : 0 ≤ ϑ * (L.integrated_degree ξ).toReal := by positivity
  rw [valuation_extension_structure.linear_energy_functional] at self
  nlinarith [norm_nonneg_normed_cone_structure_2 ξ]

theorem approximate_additivity_bound (hν : ultraproduct_transfer_framework ν π) (hR : 0 ≤ R) (hξ : step_function_bounded_support_probabilistic_independence_bounds ξ R) (hζ : step_function_bounded_support_probabilistic_independence_bounds ζ R) (h₁ : L.integrated_degree ξ ≠ ∞)
    (h₂ : L.integrated_degree ζ ≠ ∞) (hε₀ : 0 ≤ ε) (hε : 2 * (π * (2 * R * ((L.integrated_degree ξ).toReal + (L.integrated_degree ζ).toReal))) ≤ ε ^ 2) :
    root_mean_square (fun i => dist (L.eval_at_point_integrated_degree_energy (ν i) (ξ ⊞₂ ζ)) (L.eval_at_point_integrated_degree_energy (ν i) ξ ⊞₂ L.eval_at_point_integrated_degree_energy (ν i) ζ)) ≤ ε := by
  refine l2_norm_le_bound hε₀ ((Finset.expect_le_expect fun i _ => L.shift_addition_error_bound (ν i) ξ ζ).trans ?_)
  rw [← Finset.mul_expect]
  linarith [L.expected_shift_distance_bound_integrated_degree_energy_2 hν hR hξ hζ h₁ h₂]

theorem energy_subadditivity_equidistribution_approximation (hξ : step_function_bounded_support_probabilistic_independence_bounds ξ R) (hζ : step_function_bounded_support_probabilistic_independence_bounds ζ R) (h₁ : L.integrated_degree ξ ≠ ∞) (h₂ : L.integrated_degree ζ ≠ ∞) :
    L.integrated_degree (ξ ⊞₂ ζ) ≠ ∞ ∧ (L.integrated_degree (ξ ⊞₂ ζ)).toReal ≤ (L.integrated_degree ξ).toReal + (L.integrated_degree ζ).toReal := by
  have fin := ENNReal.add_ne_top.2 ⟨h₁, h₂⟩
  refine ⟨ne_top_of_le_ne_top fin (L.norm_subadditive_integrated_degree_energy hξ hζ), ?_⟩
  rw [← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono fin (L.norm_subadditive_integrated_degree_energy hξ hζ)

theorem gen_set_at_j {x : ι → M.F} {χ poly_family : step_function_structure_entropy_decomposition_determinant L.S} {β : ℝ} (hν : ultraproduct_transfer_framework ν π) (h_threshold_pos : 0 ≤ ϑ) (hR : 0 ≤ R) (hβ : 0 ≤ β)
    (hz : ∀ i, norm_from_origin (z i) ≤ m) (hχ : step_function_bounded_support_probabilistic_independence_bounds χ R) (fin : L.integrated_degree χ ≠ ∞) (hx : ∀ i, dist (x i) (L.eval_at_point_integrated_degree_energy (ν i) χ) ≤ β)
    (h₀ : L.quadratic_energy_minimizer ν ϑ z poly_family) (h_aeval_eq_4 : step_function_bounded_support_probabilistic_independence_bounds poly_family R) (hε₀ : 0 ≤ ε)
    (hε : 2 * (π * (2 * R * ((L.integrated_degree χ).toReal + (L.integrated_degree poly_family).toReal))) ≤ ε ^ 2) :
    L.quadratic_energy_functional ν ϑ (fun i => x i ⊞₂ z i) (χ ⊞₂ poly_family) ≤
      L.quadratic_energy_functional ν ϑ z poly_family + m * (β + ε) + (β + ε) ^ 2 / 2 + ϑ * (L.integrated_degree χ).toReal := by
  have triangular_map : distance_p1X_2L L ν (fun i => x i ⊞₂ z i) (χ ⊞₂ poly_family) ≤ distance_p1X_2L L ν z poly_family + (β + ε) := by
    refine (l2_norm_add_error_bound hβ (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right (approximate_additivity_bound hν hR hχ h_aeval_eq_4 fin h₀.1 hε₀ hε) _) _)
    linarith [dist_triangle_right (x i ⊞₂ z i) (L.eval_at_point_integrated_degree_energy (ν i) (χ ⊞₂ poly_family)) (L.eval_at_point_integrated_degree_energy (ν i) χ ⊞₂ L.eval_at_point_integrated_degree_energy (ν i) poly_family),
      shift_isometry (x i) (z i) (L.eval_at_point_integrated_degree_energy (ν i) χ) (L.eval_at_point_integrated_degree_energy (ν i) poly_family), hx i]
  have sq := pow_le_pow_left₀ (l2_norm_nonneg _) triangular_map 2
  have cross := mul_le_mul_of_nonneg_right (cost_and_regularization_bounds h₀ h_threshold_pos hz).1 (add_nonneg hβ hε₀)
  have dg := mul_le_mul_of_nonneg_left (energy_subadditivity_equidistribution_approximation hχ h_aeval_eq_4 fin h₀.1).2 h_threshold_pos
  rw [loss_decomposition, loss_decomposition]
  linarith

theorem transport_compatibility_error_bound {x : ι → M.F} {x₀ : M.F} {c₀ : K} {χ poly_family : step_function_structure_entropy_decomposition_determinant L.S} {β : ℝ} (hν : ultraproduct_transfer_framework ν π) (hR : 0 ≤ R)
    (hχ : step_function_bounded_support_probabilistic_independence_bounds χ R) (fin : L.integrated_degree χ ≠ ∞) (h_aeval_eq_4 : step_function_bounded_support_probabilistic_independence_bounds poly_family R) (degree_ne_infinite : L.integrated_degree poly_family ≠ ∞) (hm : norm_from_origin poly_family ≤ m)
    (hx : ∀ i, dist (L.eval_at_point_integrated_degree_energy (ν i) χ) (x i) ≤ β) (hx₀ : dist (L.eval_at_point_integrated_degree_energy c₀ χ) x₀ ≤ β)
    (greedy_orthogonal_outside : ∀ i, inner_product_form (L.eval_at_point_integrated_degree_energy (ν i) poly_family) (x i) = 0) (h_c0_orthogonal : inner_product_form (L.eval_at_point_integrated_degree_energy c₀ poly_family) x₀ = 0)
    (hε : 2 * (π * (2 * R * ((L.integrated_degree χ).toReal + (L.integrated_degree poly_family).toReal))) ≤ ε ^ 2) :
    dist (L.eval_at_point_integrated_degree_energy c₀ (χ ⊞₂ poly_family)) (L.eval_at_point_integrated_degree_energy c₀ χ ⊞₂ L.eval_at_point_integrated_degree_energy c₀ poly_family) ^ 2 ≤ 4 * m * β + ε ^ 2 := by
  have small : ∀ (c : K) (y : M.F), dist (L.eval_at_point_integrated_degree_energy c χ) y ≤ β → inner_product_form (L.eval_at_point_integrated_degree_energy c poly_family) y = 0 →
      |inner_product_form (L.eval_at_point_integrated_degree_energy c χ) (L.eval_at_point_integrated_degree_energy c poly_family)| ≤ m * β := fun c y hy h0 => by
    have := bregman_abs_lipschitz (L.eval_at_point_integrated_degree_energy c poly_family) (L.eval_at_point_integrated_degree_energy c χ) y
    rw [h0, sub_zero, dist_symm_normed_cone_structure, L.shift_preserves_norm] at this
    exact this.trans (mul_le_mul hm hy dist_nonneg ((norm_nonneg_normed_cone_structure_2 _).trans hm))
  have drop := L.expected_shift_distance_bound_integrated_degree_energy_2 hν hR hχ h_aeval_eq_4 fin degree_ne_infinite
  have low : -(m * β) - inner_product_form χ poly_family ≤ 𝔼 i, (inner_product_form (L.eval_at_point_integrated_degree_energy (ν i) χ) (L.eval_at_point_integrated_degree_energy (ν i) poly_family) - inner_product_form χ poly_family) :=
    Finset.le_expect Finset.univ_nonempty fun i _ => by linarith [(abs_le.1 (small _ _ (hx i) (greedy_orthogonal_outside i))).1]
  linarith [L.shift_addition_error_bound c₀ χ poly_family, (abs_le.1 (small _ _ hx₀ h_c0_orthogonal)).2]

end entropy_decomposition_determinant.probabilistic_independence_bounds.specialization_data_local_embedding_approximation
