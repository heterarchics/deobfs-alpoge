module

public import Proofs.step_indicator_integral_2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant

section Chain
variable {α : Type*} [PartialOrder α] {s : ℝ → α} (anti : Antitone s) (fin : (range s).Finite)
include anti fin

theorem measurable_comp_step {β : Type*} [MeasurableSpace β] (χ : α → β) : Measurable fun a => χ (s a) :=
  fun t _ => by
    have : (fun a => χ (s a)) ⁻¹' t = ⋃ S ∈ range s ∩ χ ⁻¹' t, s ⁻¹' {S} := by ext; simp
    rw [this]
    exact (fin.subset inter_subset_left).measurableSet_biUnion fun S _ =>
      (ordConnected_singleton.preimage_anti anti).measurableSet

theorem integrable_step_minus_indicator_entropy_decomposition_determinant {T B : α} {lo hi : ℝ} (low : ∀ a ≤ lo, s a = T) (high : ∀ a ≥ hi, s a = B)
    (χ : α → ℝ) (h₀ : χ B = 0) : Integrable fun a => χ (s a) - if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun S => |χ S|).bddAbove
  have lp_element_measurable : Measurable fun a => χ (s a) - if a ≤ 0 then χ T else 0 :=
    (measurable_comp_step anti fin χ).sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have bounded : IntegrableOn (fun a => χ (s a) - if a ≤ 0 then χ T else 0) (Icc (min lo 0) (max hi 1)) :=
    Measure.integrableOn_of_bounded (M := C + |χ T|) measure_Icc_lt_top.ne lp_element_measurable.aestronglyMeasurable
      (.of_forall fun a => (abs_sub _ _).trans
        (add_le_add (hC ⟨_, mem_range_self a, rfl⟩) (by split_ifs <;> simp)))
  refine bounded.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [not_le, lt_min_iff] at h
    rw [low a h.1.le, ite_eq_left h.2.le, sub_self]
  · rw [not_le, max_lt_iff] at h
    rw [high a h.1.le, ite_eq_right (by linarith [h.2]), h₀, sub_self]
end Chain

namespace step_function_structure_entropy_decomposition_determinant
open normed_smul_metric_space valued_lattice
variable {L : Type*} [valued_complete_lattice L]

theorem integral_formula_for {deg : L → ℝ} {x : step_function_structure_entropy_decomposition_determinant L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    degree_integral_orthogonal_pair_lattice_steps deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, degree_integral_orthogonal_pair_lattice_steps]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem bounded_support_step.integral_bound_by_range {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (hR : bounded_support_step x R) (h_r_nonneg_2 : 0 ≤ R) (hx : (range x.step).Finite)
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {c : ℝ} (h : ∀ a, χ (x.step a) ≤ c) :
    ∫ a, χ (x.step a) ≤ 2 * R * c := by
  have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => c) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  refine (integral_mono (step_function_integrable_orthogonal_pair_lattice_steps_2 hx χ h₀ h₁) int fun a => ?_).trans_eq ?_
  · by_cases ha : a ∈ Ioc (-R) R
    · rw [indicator_of_mem ha]; exact h a
    · rw [indicator_of_notMem ha]
      rcases not_and_or.1 ha with h' | h'
      · rw [hR.low a (not_lt.1 h'), h₁]
      · rw [hR.high a (not_le.1 h'), h₀]
  · rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring

theorem chi_integral_tendsto {ι : Type*} {l : Filter ι} {x : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) (χ : ι → L → ℝ)
    (h₀ : ∀ i, χ i ⊥ = 0) (h₁ : ∀ i, χ i ⊤ = 0) (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, χ i (x.step a)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := exists_bounded_radius hx
  have bound : Tendsto (fun i => 2 * (R : ℝ) * ∑ S ∈ hx.toFinset, |χ i S|) l (𝓝 0) := by
    simpa using (tendsto_finsetSum hx.toFinset fun S _ => (lim S).abs).const_mul (2 * (R : ℝ))
  refine squeeze_zero_norm (fun i => norm_integral_le_integral_norm _ |>.trans ?_) bound
  exact hR.integral_bound_by_range R.coe_nonneg hx (fun S => |χ i S|) (by simp [h₀]) (by simp [h₁]) fun a =>
    Finset.single_le_sum (f := fun S => |χ i S|) (fun _ _ => abs_nonneg _) (hx.mem_toFinset.2 (mem_range_self a))

section h_section_17
variable {L' : Type*} [valued_complete_lattice L'] {ι : Type*} {l : Filter ι} (f : ι → L →o L') (frame_derivative_formula : ∀ i a, val (f i a) = val a)
  (ht : ∀ i, f i ⊤ = ⊤) (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T))))
include lim

private theorem tendsto_difference_of_valuations_to_zero (S : L) {y : step_function_structure_entropy_decomposition_determinant L} (hy : (range y.step).Finite) :
    Tendsto (fun i => inner_product_form (is_unit_of_is_unit_submodule (f i S)) (ball_map (f i) (frame_derivative_formula i) (ht i) y) - inner_product_form (is_unit_of_is_unit_submodule S) y) l (𝓝 0) := by
  refine (chi_integral_tendsto hy (fun i T => val (f i S ⊓ f i T) - val (S ⊓ T)) (fun i => ?_) (fun i => ?_)
    fun T => by simpa using (lim S T).sub_const (val (S ⊓ T))).congr fun i => ?_
  · simp [map_bot_is_bot_orthogonal_pair_lattice_steps (f i) (frame_derivative_formula i), valued_complete_lattice.val_bot]
  · simp [ht, frame_derivative_formula]
  · rw [meet_val_integral_formula, meet_val_integral_formula, ← integral_sub (meet_val_integrable _ _)
      (meet_val_integrable _ _)]
    simp only [map_step_eq_apply, frame_derivative_formula, sub_sub_sub_cancel_right]

private theorem tendsto_approx_metric_diff_zero {x y : step_function_structure_entropy_decomposition_determinant L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    Tendsto (fun i => inner_product_form (ball_map (f i) (frame_derivative_formula i) (ht i) x) (ball_map (f i) (frame_derivative_formula i) (ht i) y) - inner_product_form x y) l (𝓝 0) := by
  refine (chi_integral_tendsto hx (fun i S => inner_product_form (is_unit_of_is_unit_submodule (f i S)) (ball_map (f i) (frame_derivative_formula i) (ht i) y) - inner_product_form (is_unit_of_is_unit_submodule S) y)
    (fun i => ?_) (fun i => ?_) fun S => tendsto_difference_of_valuations_to_zero f frame_derivative_formula ht lim S hy).congr fun i => ?_
  · simp [map_bot_is_bot_orthogonal_pair_lattice_steps (f i) (frame_derivative_formula i), step_fun_bot_equals_zero]
  · simp [ht, inner_top_eq, map_mean_preserved]
  · rw [bilinear_form_integral_formula, bilinear_form_integral_formula, ← integral_sub (step_difference_integrable_orthogonal_pair_lattice_steps_2 _ _) (step_difference_integrable_orthogonal_pair_lattice_steps_2 _ _)]
    simp only [map_step_eq_apply, map_mean_preserved, sub_sub_sub_cancel_right]

theorem tendsto_approx_metric_convergence (x y : step_function_structure_entropy_decomposition_determinant L) :
    Tendsto (fun i => inner_product_form (ball_map (f i) (frame_derivative_formula i) (ht i) x) (ball_map (f i) (frame_derivative_formula i) (ht i) y)) l (𝓝 (inner_product_form x y)) := by
  have F_variance_equals_norm : ∀ i z, norm_from_origin (ball_map (f i) (frame_derivative_formula i) (ht i) z) = norm_from_origin z := fun i z => (f_preserves_dist_and _ _ _ z z).2
  have short : ∀ i z z', dist (ball_map (f i) (frame_derivative_formula i) (ht i) z) (ball_map (f i) (frame_derivative_formula i) (ht i) z') ≤ dist z z' :=
    fun i z z' => by simpa using (projection_lipschitz_one (f i) (frame_derivative_formula i) (ht i)).dist_le_mul z z'
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', -, hx', -, formal_derivative_of_bivariate_poly⟩ := finite_range_dense_approximation x (ε := ε / 5 / (norm_from_origin y + 1)) (by have := norm_nonneg_normed_cone_structure_2 y; positivity)
  obtain ⟨y', -, hy', -, vanishing_on_invertible_R_matrices⟩ := finite_range_dense_approximation y (ε := ε / 5 / (norm_from_origin x' + 1)) (by have := norm_nonneg_normed_cone_structure_2 x'; positivity)
  rw [lt_div_iff₀ (by have := norm_nonneg_normed_cone_structure_2 y; positivity)] at formal_derivative_of_bivariate_poly
  rw [lt_div_iff₀ (by have := norm_nonneg_normed_cone_structure_2 x'; positivity)] at vanishing_on_invertible_R_matrices
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_approx_metric_diff_zero f frame_derivative_formula ht lim hx' hy') (ε / 5) (by positivity)]
    with i hi
  have h₁ := bregman_abs_lipschitz y x x'
  have h₂ := bregman_abs_lipschitz x' y y'
  have h₃ := (bregman_abs_lipschitz (ball_map (f i) (frame_derivative_formula i) (ht i) y) _ _).trans
    (mul_le_mul_of_nonneg_left (short i x x') (norm_nonneg_normed_cone_structure_2 _))
  have h₄ := (bregman_abs_lipschitz (ball_map (f i) (frame_derivative_formula i) (ht i) x') _ _).trans
    (mul_le_mul_of_nonneg_left (short i y y') (norm_nonneg_normed_cone_structure_2 _))
  rw [F_variance_equals_norm] at h₃ h₄
  rw [dist_symm_normed_cone_structure y, dist_symm_normed_cone_structure y] at h₁
  rw [dist_symm_normed_cone_structure (ball_map (f i) (frame_derivative_formula i) (ht i) y), dist_symm_normed_cone_structure (ball_map (f i) (frame_derivative_formula i) (ht i) y)] at h₃
  rw [Real.dist_eq, abs_lt] at hi ⊢
  rw [abs_le] at h₁ h₂ h₃ h₄
  constructor <;> linarith [dist_nonneg (x := x) (y := x'), dist_nonneg (x := y) (y := y')]
end h_section_17

end step_function_structure_entropy_decomposition_determinant
end entropy_decomposition_determinant
