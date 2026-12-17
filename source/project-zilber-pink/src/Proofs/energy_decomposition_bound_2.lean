module

public import Proofs.root_mean_square
public import Proofs.shift_operator_invariants
public import Proofs.rational_approximation_bounds_2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
open normed_smul_metric_space
theorem add_subadditive_norm {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y : X) :
    p_adic_norm_formula (x ⊞₂ y) ≤ p_adic_norm_formula x + p_adic_norm_formula y := by
  have := (abs_le.1 (inner_le_norm_mul_norm_normed_cone_structure_3 x y)).2
  refine (pow_le_pow_iff_left₀ (norm_nonneg_normed_cone_structure_3 _) (by linarith [norm_nonneg_normed_cone_structure_3 x, norm_nonneg_normed_cone_structure_3 y])
    two_ne_zero).1 ?_
  nlinarith [norm_sq_expansion x y]
theorem norm_le_dist_add_norm {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x y : X) : p_adic_norm_formula x ≤ dist x y + p_adic_norm_formula y :=
  dist_triangle x y 0

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {hM : M.lift_sum_formula = 1} {L : term_znkbkc M hM}
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R m ε : ℝ} {z : ι → M.F}
  {ξ ζ : step_function_structure_entropy_decomposition_determinant L.S}
abbrev val_power_bound (L : term_znkbkc M hM) (ν : ι → K) (z : ι → M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : ℝ :=
  root_mean_square fun i => dist (z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ)
omit [Nonempty ι] in
theorem energy_decomposition (z : ι → M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S) :
    L.commutant_of_J ν ϑ z ξ = val_power_bound L ν z ξ ^ 2 / 2 + ϑ * (L.integrated_degree ξ).toReal := by
  rw [val_power_bound, rms_squared_equals_mean_square]; rfl
theorem energy_bounds_from_pointwise (h : L.quadratic_energy_minimizer ν ϑ z ξ) (h_threshold_pos : 0 ≤ ϑ) (hz : ∀ i, p_adic_norm_formula (z i) ≤ m) :
    val_power_bound L ν z ξ ≤ m ∧ ϑ * (L.integrated_degree ξ).toReal ≤ m ^ 2 / 2 := by
  have hm := (norm_nonneg_normed_cone_structure_3 _).trans (hz (Classical.arbitrary ι))
  have e := (energy_decomposition z ξ).symm.trans_le h.minimizer_free_energy_bound
  have := (Finset.expect_le_expect (s := .univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_3 _) (hz i) 2).trans_eq (Fintype.expect_const (m ^ 2))
  have := mul_nonneg h_threshold_pos (L.integrated_degree ξ).toReal_nonneg
  exact ⟨(pow_le_pow_iff_left₀ (l2_norm_nonneg _) hm two_ne_zero).1 (by linarith),
    by nlinarith [sq_nonneg (val_power_bound L ν z ξ)]⟩
theorem norm_bounded_by_pointwise (h : L.quadratic_energy_minimizer ν ϑ z ξ) (h_threshold_pos : 0 ≤ ϑ) (hz : ∀ i, p_adic_norm_formula (z i) ≤ m) : p_adic_norm_formula ξ ≤ m := by
  have e := h.minimizer_energy_equals_norm_sq
  have := (Finset.expect_le_expect (s := .univ) fun i _ => (le_abs_self _).trans
    ((inner_le_norm_mul_norm_normed_cone_structure_3 (z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ)).trans ((mul_le_mul_of_nonneg_right (hz i)
      (norm_nonneg_normed_cone_structure_3 _)).trans_eq (by rw [L.shift_preserves_some_invariant])))).trans_eq (Fintype.expect_const (m * p_adic_norm_formula ξ))
  simp only [term_znkbkc.linear_energy_functional] at e
  nlinarith [mul_nonneg h_threshold_pos (L.integrated_degree ξ).toReal_nonneg, norm_nonneg_normed_cone_structure_3 ξ,
    (norm_nonneg_normed_cone_structure_3 _).trans (hz (Classical.arbitrary ι))]
theorem approximate_additivity_of_evaluation (hν : ultraproduct_transfer_framework ν π) (hR : 0 ≤ R) (hξ : step_function_threshold_probabilistic_independence_bounds ξ R) (hζ : step_function_threshold_probabilistic_independence_bounds ζ R)
    (h₁ : L.integrated_degree ξ ≠ ∞) (h₂ : L.integrated_degree ζ ≠ ∞) (hε₀ : 0 ≤ ε)
    (hε : 2 * (π * (2 * R * ((L.integrated_degree ξ).toReal + (L.integrated_degree ζ).toReal))) ≤ ε ^ 2) :
    root_mean_square (fun i => dist (L.eval_at_point_integrated_degree_energy (ν i) (ξ ⊞₂ ζ)) (L.eval_at_point_integrated_degree_energy (ν i) ξ ⊞₂ L.eval_at_point_integrated_degree_energy (ν i) ζ)) ≤ ε := by
  refine rms_bound_from_mean_square hε₀ ((Finset.expect_le_expect fun i _ => L.shift_triangle_defect_bound (ν i) ξ ζ).trans ?_)
  rw [← Finset.mul_expect]
  linarith [L.expected_shift_distance_bound_integrated_degree_energy_3 hν hR hξ hζ h₁ h₂]
theorem energy_subadditive (hξ : step_function_threshold_probabilistic_independence_bounds ξ R) (hζ : step_function_threshold_probabilistic_independence_bounds ζ R) (h₁ : L.integrated_degree ξ ≠ ∞) (h₂ : L.integrated_degree ζ ≠ ∞) :
    L.integrated_degree (ξ ⊞₂ ζ) ≠ ∞ ∧ (L.integrated_degree (ξ ⊞₂ ζ)).toReal ≤ (L.integrated_degree ξ).toReal + (L.integrated_degree ζ).toReal := by
  have top := ENNReal.add_ne_top.2 ⟨h₁, h₂⟩
  exact ⟨ne_top_of_le_ne_top top (L.norm_triangle_inequality_integrated_degree_energy hξ hζ),
    (ENNReal.toReal_mono top (L.norm_triangle_inequality_integrated_degree_energy hξ hζ)).trans_eq (ENNReal.toReal_add h₁ h₂)⟩
theorem gen_set_at_j {x : ι → M.F} {χ poly_family : step_function_structure_entropy_decomposition_determinant L.S} {β : ℝ} (hν : ultraproduct_transfer_framework ν π) (h_threshold_pos : 0 ≤ ϑ) (hR : 0 ≤ R)
    (hβ : 0 ≤ β) (hz : ∀ i, p_adic_norm_formula (z i) ≤ m) (hχ : step_function_threshold_probabilistic_independence_bounds χ R) (fin : L.integrated_degree χ ≠ ∞)
    (hx : ∀ i, dist (x i) (L.eval_at_point_integrated_degree_energy (ν i) χ) ≤ β) (h₀ : L.quadratic_energy_minimizer ν ϑ z poly_family) (h_aeval_eq_6 : step_function_threshold_probabilistic_independence_bounds poly_family R)
    (hε₀ : 0 ≤ ε) (hε : 2 * (π * (2 * R * ((L.integrated_degree χ).toReal + (L.integrated_degree poly_family).toReal))) ≤ ε ^ 2) :
    L.commutant_of_J ν ϑ (fun i => x i ⊞₂ z i) (χ ⊞₂ poly_family) ≤
      L.commutant_of_J ν ϑ z poly_family + m * (β + ε) + (β + ε) ^ 2 / 2 + ϑ * (L.integrated_degree χ).toReal := by
  have hg : val_power_bound L ν (fun i => x i ⊞₂ z i) (χ ⊞₂ poly_family) ≤ val_power_bound L ν z poly_family + (β + ε) :=
    (rms_perturbation_bound hβ (fun i => dist_nonneg) fun i => by
      linarith [hx i,
        dist_triangle (x i ⊞₂ z i) (L.eval_at_point_integrated_degree_energy (ν i) χ ⊞₂ L.eval_at_point_integrated_degree_energy (ν i) poly_family) (L.eval_at_point_integrated_degree_energy (ν i) (χ ⊞₂ poly_family)),
        shift_preserves_distance_orthogonal_shift_algebra (x i) (z i) (L.eval_at_point_integrated_degree_energy (ν i) χ) (L.eval_at_point_integrated_degree_energy (ν i) poly_family),
        dist_comm (L.eval_at_point_integrated_degree_energy (ν i) (χ ⊞₂ poly_family)) (L.eval_at_point_integrated_degree_energy (ν i) χ ⊞₂ L.eval_at_point_integrated_degree_energy (ν i) poly_family)]).trans
      (add_le_add le_rfl (add_le_add le_rfl (approximate_additivity_of_evaluation hν hR hχ h_aeval_eq_6 fin h₀.1 hε₀ hε)))
  have hd := mul_le_mul_of_nonneg_left (energy_subadditive hχ h_aeval_eq_6 fin h₀.1).2 h_threshold_pos
  rw [energy_decomposition, energy_decomposition]
  nlinarith [pow_le_pow_left₀ (l2_norm_nonneg _) hg 2, mul_le_mul_of_nonneg_right (energy_bounds_from_pointwise h₀ h_threshold_pos hz).1
    (add_nonneg hβ hε₀), l2_norm_nonneg fun i => dist (z i) (L.eval_at_point_integrated_degree_energy (ν i) poly_family)]
theorem evaluation_commutator_bound {x : ι → M.F} {x₀ : M.F} {c₀ : K} {χ poly_family : step_function_structure_entropy_decomposition_determinant L.S} {β : ℝ} (hν : ultraproduct_transfer_framework ν π)
    (hR : 0 ≤ R) (hχ : step_function_threshold_probabilistic_independence_bounds χ R) (fin : L.integrated_degree χ ≠ ∞) (h_aeval_eq_6 : step_function_threshold_probabilistic_independence_bounds poly_family R) (degree_ne_infinite : L.integrated_degree poly_family ≠ ∞)
    (hm : p_adic_norm_formula poly_family ≤ m) (hx : ∀ i, dist (L.eval_at_point_integrated_degree_energy (ν i) χ) (x i) ≤ β) (hx₀ : dist (L.eval_at_point_integrated_degree_energy c₀ χ) x₀ ≤ β)
    (multidim_character_sum : ∀ i, fin_sum_inclusion (L.eval_at_point_integrated_degree_energy (ν i) poly_family) (x i) = 0) (h_c0_orthogonal : fin_sum_inclusion (L.eval_at_point_integrated_degree_energy c₀ poly_family) x₀ = 0)
    (hε : 2 * (π * (2 * R * ((L.integrated_degree χ).toReal + (L.integrated_degree poly_family).toReal))) ≤ ε ^ 2) :
    dist (L.eval_at_point_integrated_degree_energy c₀ (χ ⊞₂ poly_family)) (L.eval_at_point_integrated_degree_energy c₀ χ ⊞₂ L.eval_at_point_integrated_degree_energy c₀ poly_family) ^ 2 ≤ 4 * m * β + ε ^ 2 := by
  have Z_satisfies_relation : ∀ c y, dist (L.eval_at_point_integrated_degree_energy c χ) y ≤ β → fin_sum_inclusion (L.eval_at_point_integrated_degree_energy c poly_family) y = 0 →
      |fin_sum_inclusion (L.eval_at_point_integrated_degree_energy c χ) (L.eval_at_point_integrated_degree_energy c poly_family)| ≤ m * β := fun c y hy h => by
    have := cross_inner_product_approx (L.eval_at_point_integrated_degree_energy c poly_family) (L.eval_at_point_integrated_degree_energy c χ) y
    rw [h, sub_zero, hermitian_trace_form_symmetric, L.shift_preserves_some_invariant] at this
    exact this.trans (mul_le_mul hm hy dist_nonneg ((norm_nonneg_normed_cone_structure_3 poly_family).trans hm))
  have low := (Fintype.expect_const (-(m * β) - fin_sum_inclusion χ poly_family)).symm.trans_le (Finset.expect_le_expect
    fun i _ => sub_le_sub_right (abs_le.1 (Z_satisfies_relation (ν i) (x i) (hx i) (multidim_character_sum i))).1 (fin_sum_inclusion χ poly_family))
  linarith [L.expected_shift_distance_bound_integrated_degree_energy_3 hν hR hχ h_aeval_eq_6 fin degree_ne_infinite, L.shift_triangle_defect_bound c₀ χ poly_family,
    (abs_le.1 (Z_satisfies_relation c₀ x₀ hx₀ h_c0_orthogonal)).2]

end entropy_decomposition_determinant.probabilistic_independence_bounds.weight_data_structure_analytic_structural_axioms
