module

public import Proofs.degree_truncation_shift
public import Proofs.submodule_vanishing_filter
public import Proofs.orthogonal_pair_projection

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
def half_step_backward (hδ : 0 < δ) (w : step_function_structure_entropy_decomposition_determinant L) : step_function_structure_entropy_decomposition_determinant L := (((1 / 2 : ℝ≥0) • w).bounded_shift (δ / 2)).quantize_step δ 0 hδ

theorem half_step_forward_eval (hδ : 0 < δ) (w : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (half_step_forward hδ w).step a = w.step ((2 * ⌈a / δ⌉ : ℤ) * δ) := by
  rw [half_step_forward, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem half_step_backward_eval (hδ : 0 < δ) (w : step_function_structure_entropy_decomposition_determinant L) (a : ℝ) :
    (half_step_backward hδ w).step a = w.step ((2 * ⌈a / δ⌉ - 1 : ℤ) * δ) := by
  rw [half_step_backward, step_function_structure_entropy_decomposition_determinant.ceil_shift_step_eq, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (by norm_num), sub_zero]
  congr 1; push_cast; ring

theorem ceil_mul_div_cancel_energy_approximation_bounds_2 (hδ : 0 < δ) (i : ℤ) : ⌈(i * δ) / δ⌉ = i := by
  rw [mul_div_cancel_right₀ _ hδ.ne', Int.ceil_intCast]

theorem step_shift_preserves_property (hδ : 0 < δ) {r : ℕ} {w y : step_function_structure_entropy_decomposition_determinant L} (hw : step_function_is_staircase w δ (r * δ + r * δ)) {j : ℤ} (h₀ : 0 ≤ j)
    (h₁ : j ≤ 1) (hy : ∀ a, y.step a = w.step ((2 * ⌈a / δ⌉ - j : ℤ) * δ)) : step_function_is_staircase y δ (r * δ) := by
  have j₀ : (0 : ℝ) ≤ j := by exact_mod_cast h₀
  have j₁ : (j : ℝ) ≤ 1 := by exact_mod_cast h₁
  refine ⟨fun a => by rw [hy, hy, mul_comm δ, ceil_mul_div_cancel_energy_approximation_bounds_2 hδ], ?_, fun a ha => ?_⟩
  · rw [hy, show -(r * δ) = ((-r : ℤ) : ℝ) * δ by push_cast; ring, ceil_mul_div_cancel_energy_approximation_bounds_2 hδ, eq_top_iff, ← hw.2.1]
    refine w.anti ?_
    push_cast
    nlinarith
  · have lt : (r : ℤ) < ⌈a / δ⌉ := Int.lt_ceil.2 (by rw [lt_div_iff₀ hδ]; exact_mod_cast ha)
    have le : (r : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast lt
    rw [hy]
    refine hw.2.2 _ ?_
    push_cast
    nlinarith

theorem half_step_forward_preserves_property (hδ : 0 < δ) {r : ℕ} {w : step_function_structure_entropy_decomposition_determinant L} (hw : step_function_is_staircase w δ (r * δ + r * δ)) :
    step_function_is_staircase (half_step_forward hδ w) δ (r * δ) :=
  step_shift_preserves_property hδ hw le_rfl zero_le_one fun a => by rw [half_step_forward_eval, sub_zero]

theorem half_step_backward_preserves_property (hδ : 0 < δ) {r : ℕ} {w : step_function_structure_entropy_decomposition_determinant L} (hw : step_function_is_staircase w δ (r * δ + r * δ)) :
    step_function_is_staircase (half_step_backward hδ w) δ (r * δ) :=
  step_shift_preserves_property hδ hw zero_le_one le_rfl (half_step_backward_eval hδ w)

theorem sum_split_even_odd_energy_approximation_bounds (f : ℤ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i) + ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, f (2 * i - 1) =
      ∑ i ∈ Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc (-((2 * r : ℕ) : ℤ)) (2 * r : ℕ)) (fun i => i % 2 = 0)]
  congr 1
  · refine Finset.sum_bij' (fun i _ => 2 * i) (fun i _ => i / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega
  · refine Finset.sum_bij' (fun i _ => 2 * i - 1) (fun i _ => (i + 1) / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl) <;>
      simp only [Finset.mem_filter, Finset.mem_Ioc] <;> omega

theorem integral_split_step_decomposition (hδ : 0 < δ) {r : ℕ} {w : step_function_structure_entropy_decomposition_determinant L} (hw : step_function_is_staircase w δ (r * δ + r * δ)) (χ : L → ℝ)
    (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    (∫ a, χ ((half_step_forward hδ w).step a)) + ∫ a, χ ((half_step_backward hδ w).step a) = ∫ a, χ (w.step a) := by
  rw [(half_step_forward_preserves_property hδ hw).integral_discretization hδ χ h₀ h₁ le_rfl, (half_step_backward_preserves_property hδ hw).integral_discretization hδ χ h₀ h₁ le_rfl,
    hw.integral_discretization hδ χ h₀ h₁ (r := 2 * r) (by push_cast; linarith), ← mul_add,
    ← sum_split_even_odd_energy_approximation_bounds (fun i => χ (w.step (i * δ))) r]
  simp only [half_step_forward_eval, half_step_backward_eval, ceil_mul_div_cancel_energy_approximation_bounds_2 hδ]

theorem half_dil_midpoint_eq (y z : step_function_structure_entropy_decomposition_determinant L) : (1 / 2 : ℝ≥0) • (y ⊞₂ z) = mid y z := by
  rw [box, smul_smul, one_div, inv_mul_cancel₀ two_ne_zero, one_smul]

variable (hm : top_val L = 1)
include hm

theorem step_norm_bound (hδ : 0 < δ) (x : step_function_structure_entropy_decomposition_determinant L) : norm_from_origin (x.quantize_step δ 0 hδ).shift_by_neg_mean ≤ norm_from_origin x.shift_by_neg_mean + δ := by
  have of_target := (step_function_structure_entropy_decomposition_determinant.proj_distance_le_distance hm _ _).trans (step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := 0) hδ x)
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at of_target
  linarith [dist_triangle (x.quantize_step δ 0 hδ).shift_by_neg_mean x.shift_by_neg_mean 0, show norm_from_origin x.shift_by_neg_mean = dist x.shift_by_neg_mean 0 from rfl,
    show norm_from_origin (x.quantize_step δ 0 hδ).shift_by_neg_mean = dist (x.quantize_step δ 0 hδ).shift_by_neg_mean 0 from rfl]

theorem bounded_norm_le_radius {y : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hR : 0 ≤ R) (hy : step_function_is_staircase y δ R) : norm_from_origin y.shift_by_neg_mean ≤ R := by
  have := step_function_structure_entropy_decomposition_determinant.second_moment_bound_by_R hy.2.1 hy.2.2
  rw [hm, mul_one] at this
  exact (step_function_structure_entropy_decomposition_determinant.proj_norm_le_norm_orthogonal_pair_lattice_steps_2 hm y).trans (abs_le_of_sq_le_sq' this hR).2

theorem midpoint_norm_squared_inequality {y z u : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hδ : 0 < δ) (hR : δ ≤ R) (hy : step_function_is_staircase y δ R) (hz : step_function_is_staircase z δ R)
    (hu : norm_from_origin u.shift_by_neg_mean ≤ norm_from_origin (mid y z).shift_by_neg_mean + δ) :
    norm_from_origin u.shift_by_neg_mean ^ 2 ≤ (norm_from_origin y.shift_by_neg_mean ^ 2 + norm_from_origin z.shift_by_neg_mean ^ 2) / 2 - dist y.shift_by_neg_mean z.shift_by_neg_mean ^ 2 / 4 + 3 * R * δ := by
  have pair_relation_def : 0 ≤ R := hδ.le.trans hR
  have cn := step_function_structure_entropy_decomposition_determinant.midpoint_proj_norm_bound hm y z
  have ry := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) (bounded_norm_le_radius hm pair_relation_def hy) 2
  have rho_z_equals_one := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) (bounded_norm_le_radius hm pair_relation_def hz) 2
  have multiplication_is_invariant : norm_from_origin (mid y z).shift_by_neg_mean ≤ R :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (dist y.shift_by_neg_mean z.shift_by_neg_mean)]) pair_relation_def).2
  have := pow_le_pow_left₀ (norm_nonneg_normed_cone_structure_2 _) hu 2
  nlinarith

theorem first_step_dil_norm_bound (hδ : 0 < δ) (y z : step_function_structure_entropy_decomposition_determinant L) : norm_from_origin (half_step_forward hδ (y ⊞₂ z)).shift_by_neg_mean ≤ norm_from_origin (mid y z).shift_by_neg_mean + δ := by
  rw [half_step_forward, half_dil_midpoint_eq]; exact step_norm_bound hm hδ _

theorem second_step_dil_norm_bound (hδ : 0 < δ) (y z : step_function_structure_entropy_decomposition_determinant L) : norm_from_origin (half_step_backward hδ (y ⊞₂ z)).shift_by_neg_mean ≤ norm_from_origin (mid y z).shift_by_neg_mean + δ := by
  rw [half_step_backward, half_dil_midpoint_eq, ← step_function_structure_entropy_decomposition_determinant.invariant_under_scaling_orthogonal_pair_lattice_steps hm (mid y z) (δ / 2)]; exact step_norm_bound hm hδ _
end Lattice

variable {A : adelic_structure} (d : entropy_structure A) (ν : A.geometric_data)

def data_structure_valuation_approximation_graph (A : adelic_structure) (δ R : ℝ) : Set A.M.F := {y | A.finite_step_range_condition y ∧ step_function_is_staircase y δ R}

def teichmuller_product (Λ : ℝ) (y : A.M.F) : ℝ := -d.deficiency_minus_weighted_log ν y - Λ / 2 * norm_from_origin y.shift_by_neg_mean ^ 2

theorem sub_unit_has_trivial_valuation (A : adelic_structure) : top_val (A.M.Sub Unit) = 1 := A.mass

theorem first_step_preserves_feasibility {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (mono_product_construction : A.finite_step_range_condition w) : A.finite_step_range_condition (half_step_forward hδ w) :=
  (mono_product_construction.smul _).quantize_step 0 hδ

theorem second_step_preserves_feasibility {δ : ℝ} (hδ : 0 < δ) {w : A.M.F} (mono_product_construction : A.finite_step_range_condition w) : A.finite_step_range_condition (half_step_backward hδ w) :=
  ((mono_product_construction.smul _).bounded_shift _).quantize_step 0 hδ

theorem entropy_additivity_under_steps {δ : ℝ} (hδ : 0 < δ) {r : ℕ} {w : A.M.F} (mono_product_construction : A.finite_step_range_condition w) (hw : step_function_is_staircase w δ (r * δ + r * δ)) :
    d.deficiency_minus_weighted_log ν (half_step_forward hδ w) + d.deficiency_minus_weighted_log ν (half_step_backward hδ w) = d.deficiency_minus_weighted_log ν w := by
  rw [d.defect_as_integral ν mono_product_construction, d.defect_as_integral ν (first_step_preserves_feasibility hδ mono_product_construction), d.defect_as_integral ν (second_step_preserves_feasibility hδ mono_product_construction),
    ← integral_split_step_decomposition hδ hw (d.degree_plus_weighted_log ν) (d.degree_bot_eq_zero_height_and_prime_bounds_3 ν) (d.degree_top_eq_zero_height_and_prime_bounds_3 ν), neg_add]

theorem midpoint_energy_lower_bound {C δ Λ : ℝ} (hC : d.joint_deficiency_lower_bound C) (hδ : 0 < δ) (hΛ : 0 ≤ Λ) {r : ℕ} (hr : δ ≤ r * δ)
    {y z : A.M.F} (hy : y ∈ data_structure_valuation_approximation_graph A δ (r * δ)) (hz : z ∈ data_structure_valuation_approximation_graph A δ (r * δ)) :
    ∃ u ∈ data_structure_valuation_approximation_graph A δ (r * δ), (teichmuller_product d ν Λ y + teichmuller_product d ν Λ z) / 2 + Λ * dist y.shift_by_neg_mean z.shift_by_neg_mean ^ 2 / 8 -
      (C * (r * δ) * Real.log (2 * (r * δ) / δ) / 2 + 3 / 2 * Λ * (r * δ) * δ) ≤ teichmuller_product d ν Λ u := by
  have mono_product_construction := hy.1.box hz.1
  have hw := step_function_is_staircase.box hδ hy.2 hz.2
  have box := d.defect_subadditivity_bound ν hC hδ hr hy.1 hz.1 hy.2 hz.2
  have exists_dyadic_partition := entropy_additivity_under_steps d ν hδ mono_product_construction hw
  have even := mul_le_mul_of_nonneg_left
    (midpoint_norm_squared_inequality (sub_unit_has_trivial_valuation A) hδ hr hy.2 hz.2 (first_step_dil_norm_bound (sub_unit_has_trivial_valuation A) hδ y z)) hΛ
  have odd := mul_le_mul_of_nonneg_left
    (midpoint_norm_squared_inequality (sub_unit_has_trivial_valuation A) hδ hr hy.2 hz.2 (second_step_dil_norm_bound (sub_unit_has_trivial_valuation A) hδ y z)) hΛ
  rcases le_total (d.deficiency_minus_weighted_log ν (half_step_forward hδ (y ⊞₂ z))) (d.deficiency_minus_weighted_log ν (half_step_backward hδ (y ⊞₂ z))) with le | le
  · refine ⟨_, ⟨first_step_preserves_feasibility hδ mono_product_construction, half_step_forward_preserves_property hδ hw⟩, ?_⟩
    simp only [teichmuller_product]
    linarith
  · refine ⟨_, ⟨second_step_preserves_feasibility hδ mono_product_construction, half_step_backward_preserves_property hδ hw⟩, ?_⟩
    simp only [teichmuller_product]
    linarith

end partition_degree_bounds
end entropy_decomposition_determinant
