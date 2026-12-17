module

public import Proofs.step_function_degree_bounds
public import Proofs.submodule_coloring_predicate
public import Proofs.projection_orth_decomp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace partition_degree_bounds

section Lattice
variable {L : Type} [valued_complete_lattice L] {δ : ℝ}

def half_step_forward (hδ : 0 < δ) (w : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L := ((1 / 2 : ℝ≥0) • w).quantize_step δ 0 hδ
def step_function_lower (hδ : 0 < δ) (w : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L :=
  (((1 / 2 : ℝ≥0) • w).translate_step (δ / 2)).quantize_step δ 0 hδ

theorem step_function_upper_step_eval (hδ : 0 < δ) (w : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (half_step_forward hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [half_step_forward, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (by norm_num)]
  simp only [sub_zero, zero_add]
  push_cast
  ring_nf
theorem step_function_lower_step_eval (hδ : 0 < δ) (w : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (step_function_lower hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [step_function_lower, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (by norm_num)]
  simp only [sub_zero, zero_add]
  push_cast
  ring_nf
theorem ceil_mul_div_cancel_energy_approximation_bounds_3 (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]
theorem step_shift_preserves_bounded (hδ : 0 < δ) {r : ℕ} {w y : step_function_structure_entropy_decomposition_determinant L} (hw : step_function_is_staircase w δ (r * δ + r * δ))
    {j : ℤ} (h₀ : 0 ≤ j) (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) :
    step_function_is_staircase y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [hy, hy, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · rw [hy, neg_div, mul_div_cancel_right₀ _ hδ.ne', Int.ceil_neg, Int.floor_natCast]
    refine top_le_iff.1 (hw.2.1.ge.trans (w.anti ?_))
    push_cast
    nlinarith
  · rw [hy]
    have hc : (r : ℤ) + 1 ≤ ⌈a / δ⌉ := Int.lt_ceil.2 (by push_cast; rwa [lt_div_iff₀ hδ])
    have hc' : (r : ℝ) + 1 ≤ (⌈a / δ⌉ : ℝ) := by exact_mod_cast hc
    refine hw.2.2 _ ?_
    push_cast
    nlinarith
theorem upper_step_preserves_bounded (hδ : 0 < δ) {r : ℕ} {w : step_function_structure_entropy_decomposition_determinant L} (hw : step_function_is_staircase w δ (r * δ + r * δ)) :
    step_function_is_staircase (half_step_forward hδ w) δ (r * δ) :=
  step_shift_preserves_bounded hδ hw (j := 0) le_rfl zero_le_one fun a => by rw [step_function_upper_step_eval, sub_zero]
theorem lower_step_preserves_bounded (hδ : 0 < δ) {r : ℕ} {w : step_function_structure_entropy_decomposition_determinant L} (hw : step_function_is_staircase w δ (r * δ + r * δ)) :
    step_function_is_staircase (step_function_lower hδ w) δ (r * δ) :=
  step_shift_preserves_bounded hδ hw (j := 1) zero_le_one le_rfl (step_function_lower_step_eval hδ w)
theorem split_even_odd_sum (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : ℤ => Even i) f]
  congr 1
  · refine Finset.sum_nbij' (2 * ·) (· / 2) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [Int.even_iff] <;> omega
  · refine Finset.sum_nbij' (2 * · - 1) ((· + 1) / 2) ?_ ?_ ?_ ?_ ?_ <;> intro i hi <;>
      simp_all [Int.even_iff] <;> omega
theorem integral_step_decomposition_energy_approximation_bounds (hδ : 0 < δ) {r : ℕ} {w : step_function_structure_entropy_decomposition_determinant L} (hw : step_function_is_staircase w δ (r * δ + r * δ))
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((half_step_forward hδ w).step a)) + ∫ a, χ ((step_function_lower hδ w).step a) = ∫ a, χ (w.step a) := by
  have e := split_even_odd_sum (fun i : ℤ => χ (w.step (i * δ))) r
  rw [(upper_step_preserves_bounded hδ hw).integral_equals_finite_sum hδ χ h₀ h₁ le_rfl,
    (lower_step_preserves_bounded hδ hw).integral_equals_finite_sum hδ χ h₀ h₁ le_rfl,
    hw.integral_equals_finite_sum hδ χ h₀ h₁ (r := 2 * r) (le_of_eq (by push_cast; ring)), ← e, mul_add]
  congr 2 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · rw [step_function_upper_step_eval, ceil_mul_div_cancel_energy_approximation_bounds_3 hδ]
  · rw [step_function_lower_step_eval, ceil_mul_div_cancel_energy_approximation_bounds_3 hδ]
theorem half_convolution_eq_mid (y z : step_function_structure_entropy_decomposition_determinant L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul]
  norm_num
variable (hm : lift_sum_formula L = 1)
include hm

theorem lower_step_diameter_bound (hδ : 0 < δ) (x : step_function_structure_entropy_decomposition_determinant L) : p_adic_norm_formula (x.quantize_step δ 0 hδ).is_rat_of ≤ p_adic_norm_formula x.is_rat_of + δ := by
  have h₁ := step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist hm (x.quantize_step δ 0 hδ) x
  have h₂ := step_function_structure_entropy_decomposition_determinant.approx_point_within_delta hδ x (θ := 0)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at h₂
  have h₃ := dist_triangle (x.quantize_step δ 0 hδ).is_rat_of x.is_rat_of 0
  simp only [p_adic_norm_formula]
  linarith
theorem bounded_implies_diameter_bound {y : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hR : 0 ≤ R) (hy : step_function_is_staircase y δ R) : p_adic_norm_formula y.is_rat_of ≤ R :=
  (step_function_structure_entropy_decomposition_determinant.le_R hm y).trans <| (sq_le_sq₀ (norm_nonneg_normed_cone_structure_3 y) hR).1 <| by
    simpa [hm] using step_function_structure_entropy_decomposition_determinant.step_bounded_by_radius hy.2.1 hy.2.2
theorem norm_sq_bound_via_midpoint {y z u : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R)
    (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R) (hu : p_adic_norm_formula u.is_rat_of ≤ p_adic_norm_formula (mid y z).is_rat_of + δ) :
    p_adic_norm_formula u.is_rat_of ^ 2 ≤ (p_adic_norm_formula y.is_rat_of ^ 2 + p_adic_norm_formula z.is_rat_of ^ 2) / 2 - dist y.is_rat_of z.is_rat_of ^ 2 / 4 + 3 * R * δ := by
  have hc := step_function_structure_entropy_decomposition_determinant.mid_proj_norm_sq_bound hm y z
  have ny := bounded_implies_diameter_bound hm (hδ.le.trans hR) hy
  have nz := bounded_implies_diameter_bound hm (hδ.le.trans hR) hz
  have u₀ := norm_nonneg_normed_cone_structure_3 u.is_rat_of
  have right_mul_end : p_adic_norm_formula (mid y z).is_rat_of ≤ R := (sq_le_sq₀ (norm_nonneg_normed_cone_structure_3 _) (hδ.le.trans hR)).1 (by
    nlinarith [sq_nonneg (dist y.is_rat_of z.is_rat_of), norm_nonneg_normed_cone_structure_3 y.is_rat_of, norm_nonneg_normed_cone_structure_3 z.is_rat_of])
  nlinarith [mul_le_mul hu hu u₀ (u₀.trans hu), mul_le_mul_of_nonneg_right right_mul_end hδ.le,
    mul_le_mul_of_nonneg_right hR hδ.le]
theorem norm_of_lower_approx_le_mid_plus_delta (hδ : 0 < δ) (y z : step_function_structure_entropy_decomposition_determinant L) :
    p_adic_norm_formula (half_step_forward hδ (y ⊞₂ z)).is_rat_of ≤ p_adic_norm_formula (mid y z).is_rat_of + δ := by
  rw [half_step_forward, half_convolution_eq_mid]
  exact lower_step_diameter_bound hm hδ _
theorem norm_of_upper_approx_le_mid_plus_delta (hδ : 0 < δ) (y z : step_function_structure_entropy_decomposition_determinant L) :
    p_adic_norm_formula (step_function_lower hδ (y ⊞₂ z)).is_rat_of ≤ p_adic_norm_formula (mid y z).is_rat_of + δ := by
  rw [step_function_lower, half_convolution_eq_mid]
  simpa only [step_function_structure_entropy_decomposition_determinant.valuation_scalar_invariant hm] using lower_step_diameter_bound hm hδ ((mid y z).translate_step (δ / 2))
end Lattice

variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) (ν : A.geometric_data)

def Parameters (A : matroid_structure_entropy_decomposition_determinant_3) (δ R : ℝ) : Set A.M.F := {y | A.finite_step_range_condition y ∧ step_function_is_staircase y δ R}

def min_gap_nnreal (Λ : ℝ) (y : A.M.F) : ℝ := -d.corrected_integral_def ν y - Λ / 2 * p_adic_norm_formula y.is_rat_of ^ 2

theorem sub_unit_trivial (A : matroid_structure_entropy_decomposition_determinant_3) : lift_sum_formula (A.M.Sub Unit) = 1 := A.mass
theorem lower_approx_preserves_membership {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (twist_map : A.finite_step_range_condition w) : A.finite_step_range_condition (half_step_forward hδ w) :=
  (twist_map.smul _).quantize_step 0 hδ
theorem upper_approx_preserves_membership {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (twist_map : A.finite_step_range_condition w) : A.finite_step_range_condition (step_function_lower hδ w) :=
  ((twist_map.smul _).translate_step _).quantize_step 0 hδ
theorem approx_decomposition_additive {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (twist_map : A.finite_step_range_condition w)
    (hw : step_function_is_staircase w δ (r * δ + r * δ)) :
    d.corrected_integral_def ν (half_step_forward hδ w) + d.corrected_integral_def ν (step_function_lower hδ w) = d.corrected_integral_def ν w := by
  have h := integral_step_decomposition_energy_approximation_bounds hδ hw (d.degree_plus_weighted_log ν) (d.degree_bot_is_zero ν) (d.degree_top_is_zero ν)
  rw [d.height_as_integral_of_step ν (lower_approx_preserves_membership hδ twist_map), d.height_as_integral_of_step ν (upper_approx_preserves_membership hδ twist_map),
    d.height_as_integral_of_step ν twist_map]
  linarith
theorem midpoint_convexity_bound_energy_approximation_bounds {C δ Λ : ℝ} (hC : d.triangle_and_distance_bounds C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ}
    (hr : δ ≤ r * δ) {y z : A.M.F} (hy : y ∈ Parameters A δ (r * δ)) (hz : z ∈ Parameters A δ (r * δ)) :
    ∃ u ∈ Parameters A δ (r * δ), (min_gap_nnreal d ν Λ y + min_gap_nnreal d ν Λ z) / 2 + Λ * dist y.is_rat_of z.is_rat_of ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ min_gap_nnreal d ν Λ u := by
  obtain ⟨successor_x, my⟩ := hy
  obtain ⟨frobenius_lift_degree_bound_result, lifting_with_ring_hom⟩ := hz
  have hm := sub_unit_trivial A
  have twist_map := successor_x.box frobenius_lift_degree_bound_result
  have complement_wrt_subalgebra_sup := my.box hδ lifting_with_ring_hom
  have hb := d.height_subadditivity_with_log_correction ν hC hδ hr successor_x frobenius_lift_degree_bound_result my lifting_with_ring_hom
  have hs := approx_decomposition_additive d ν hδ twist_map complement_wrt_subalgebra_sup
  have ne := mul_le_mul_of_nonneg_left
    (norm_sq_bound_via_midpoint hm hδ hr my lifting_with_ring_hom (norm_of_lower_approx_le_mid_plus_delta hm hδ y z)) hΛ
  have no := mul_le_mul_of_nonneg_left
    (norm_sq_bound_via_midpoint hm hδ hr my lifting_with_ring_hom (norm_of_upper_approx_le_mid_plus_delta hm hδ y z)) hΛ
  by_cases h : min_gap_nnreal d ν Λ (step_function_lower hδ (y ⊞₂ z)) ≤ min_gap_nnreal d ν Λ (half_step_forward hδ (y ⊞₂ z))
  · refine ⟨_, ⟨lower_approx_preserves_membership hδ twist_map, upper_step_preserves_bounded hδ complement_wrt_subalgebra_sup⟩, ?_⟩
    simp only [min_gap_nnreal] at h ⊢
    linarith
  · refine ⟨_, ⟨upper_approx_preserves_membership hδ twist_map, lower_step_preserves_bounded hδ complement_wrt_subalgebra_sup⟩, ?_⟩
    simp only [min_gap_nnreal] at h ⊢
    linarith
end partition_degree_bounds
end entropy_decomposition_determinant
