module

public import Proofs.modular_lattice_step_metric
public import Proofs.lattice_eval_norm_properties

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.distance_integral_bounds
open normed_smul_metric_space valued_lattice step_function_structure_entropy_decomposition_determinant
variable {L L' : Type*} [valued_complete_lattice L] [valued_complete_lattice L']

private theorem tree_distance_le_step_distance {x y : step_function_structure_entropy_decomposition_determinant L} {x' y' : step_function_structure_entropy_decomposition_determinant L'} {R δ : ℝ} (hx : x.bounded_support_step R) (hy : y.bounded_support_step R)
    (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) {r : ℝ} (hr : 0 < r) :
    cross_rel x y r ≤ cross_rel x' y' r + (Ioc 0 (2 * R)).indicator (fun _ => 2 * R * δ) r := by
  have high : ∀ a, R < a → rel (x.step a) (y.step (a - r)) = 0 := fun a ha => rel_eq_zero_of_le_modular_lattice_metric ((hx.high a ha).trans_le bot_le)
  have low : ∀ a, a - r ≤ -R → rel (x.step a) (y.step (a - r)) = 0 := fun a ha =>
    rel_eq_zero_of_le_modular_lattice_metric (le_top.trans_eq (hy.low _ ha).symm)
  rcases le_or_gt r (2 * R) with h₂ | h₂
  · have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => δ) :=
      (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
    have val : ∫ a, (Ioc (-R) R).indicator (fun _ : ℝ => δ) a = 2 * R * δ := by
      rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [indicator_of_mem (show r ∈ Ioc 0 (2 * R) from ⟨hr, h₂⟩), ← val, cross_rel, cross_rel,
      ← integral_add (rel_of_step_functions_integrable x' y' r hr.le) int]
    refine integral_mono (rel_of_step_functions_integrable x y r hr.le) ((rel_of_step_functions_integrable x' y' r hr.le).add int) fun a => ?_
    by_cases ha : a ∈ Ioc (-R) R
    · simpa only [indicator_of_mem ha] using h a (a - r)
    · have zero : rel (x.step a) (y.step (a - r)) = 0 := by
        rcases not_and_or.1 ha with h' | h'
        exacts [low a (by linarith [not_lt.1 h']), high a (not_le.1 h')]
      simpa only [indicator_of_notMem ha, add_zero, zero] using rel_nonneg_modular_lattice_metric_2 _ _
  · rw [indicator_of_notMem (fun h' => h₂.not_ge h'.2), add_zero]
    refine integral_mono (rel_of_step_functions_integrable x y r hr.le) (rel_of_step_functions_integrable x' y' r hr.le) fun a => ?_
    have zero : rel (x.step a) (y.step (a - r)) = 0 := (lt_or_ge R a).elim (high a) fun h' => low a (by linarith)
    simpa only [zero] using rel_nonneg_modular_lattice_metric_2 _ _

private theorem integral_bound_distance_integral_bounds {x y : step_function_structure_entropy_decomposition_determinant L} {x' y' : step_function_structure_entropy_decomposition_determinant L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.bounded_support_step R)
    (hy : y.bounded_support_step R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ) :
    ∫ r in Ioi 0, cross_rel x y r ≤ (∫ r in Ioi 0, cross_rel x' y' r) + 4 * R ^ 2 * δ := by
  have int : IntegrableOn ((Ioc 0 (2 * R)).indicator fun _ : ℝ => 2 * R * δ) (Ioi 0) :=
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have val : ∫ r in Ioi 0, (Ioc 0 (2 * R)).indicator (fun _ : ℝ => 2 * R * δ) r = 4 * R ^ 2 * δ := by
    rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.2 Ioc_subset_Ioi_self, setIntegral_const,
      Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring
  rw [← val, ← integral_add (integrable_on_positive_reals_of_pair_function x' y') int]
  exact setIntegral_mono_on (integrable_on_positive_reals_of_pair_function x y) ((integrable_on_positive_reals_of_pair_function x' y').add int) measurableSet_Ioi
    fun r hr => tree_distance_le_step_distance hx hy h hr

private theorem dist_squared_as_integral_distance_integral_bounds_2 (x y : step_function_structure_entropy_decomposition_determinant L) :
    dist x y ^ 2 = 2 * ((∫ r in Ioi 0, cross_rel x y r) + ∫ r in Ioi 0, cross_rel y x r) := by
  have nonneg : ∀ x y : step_function_structure_entropy_decomposition_determinant L, 0 ≤ ∫ r in Ioi 0, cross_rel x y r := fun x y =>
    integral_nonneg fun r => integral_nonneg fun a => rel_nonneg_modular_lattice_metric_2 _ _
  rw [dist_integral_formula, integral_add (integrable_on_positive_reals_of_pair_function x y) (integrable_on_positive_reals_of_pair_function y x),
    Real.sq_sqrt (by linarith [nonneg x y, nonneg y x])]

theorem dist_squared_perturbation_bound {x y : step_function_structure_entropy_decomposition_determinant L} {x' y' : step_function_structure_entropy_decomposition_determinant L'} {R δ : ℝ} (hR : 0 ≤ R) (hx : x.bounded_support_step R)
    (hy : y.bounded_support_step R) (h : ∀ a b, rel (x.step a) (y.step b) ≤ rel (x'.step a) (y'.step b) + δ)
    (h' : ∀ a b, rel (y.step a) (x.step b) ≤ rel (y'.step a) (x'.step b) + δ) :
    dist x y ^ 2 ≤ dist x' y' ^ 2 + 16 * R ^ 2 * δ := by
  rw [dist_squared_as_integral_distance_integral_bounds_2, dist_squared_as_integral_distance_integral_bounds_2]
  linarith [integral_bound_distance_integral_bounds hR hx hy h, integral_bound_distance_integral_bounds hR hy hx h']

theorem rel_after_truncation_bound (O S T : L) : rel S T ≤ rel (matrix_mod_hom O ⊤ S) (matrix_mod_hom O ⊤ T) + val O := by
  have e : rel (matrix_mod_hom O ⊤ S) (matrix_mod_hom O ⊤ T) = rel (S ⊔ O) (T ⊔ O) := by
    change val (S ⊓ ⊤ ⊔ O) - val O - (val ((S ⊓ ⊤ ⊔ O) ⊓ (T ⊓ ⊤ ⊔ O)) - val O) = _
    rw [inf_top_eq, inf_top_eq, rel]
    ring
  have h₁ := rel_triangle_inequality_modular_lattice_metric_3 S (T ⊔ O) T
  have h₂ := rel_mono_left_modular_lattice_metric_2 (le_sup_left : S ≤ S ⊔ O) (T ⊔ O)
  have h₃ := rel_join_left_subadditive_modular_lattice_metric_2 T O T
  have h₄ := valued_complete_lattice.padic_val_nonneg_from_norm_bound (O ⊓ T)
  rw [rel_eq_zero_of_le_modular_lattice_metric le_rfl, zero_add] at h₃
  rw [e]
  linarith [show rel O T = val O - val (O ⊓ T) from rfl]

theorem dist_approx_by_truncation (x y : step_function_structure_entropy_decomposition_determinant L) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : L, val O ≤ δ →
    dist x y ≤ dist (residue_map_abbrev O ⊤ x) (residue_map_abbrev O ⊤ y) + ε := by
  have of_target : ∀ z : step_function_structure_entropy_decomposition_determinant L, ∀ᶠ R : ℝ≥0 in atTop, dist (is_unit_dilation R z) z < ε / 5 := fun z =>
    Metric.tendsto_nhds.1 (truncation_tendsto_self z) _ (by positivity)
  obtain ⟨R, hx, hy⟩ := ((of_target x).and (of_target y)).exists
  refine ⟨(ε / 5) ^ 2 / (16 * R ^ 2 + 1), by positivity, fun O hO => ?_⟩
  have small : 16 * (R : ℝ) ^ 2 * val O ≤ (ε / 5) ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at hO
    nlinarith [valued_complete_lattice.padic_val_nonneg_from_norm_bound O]
  have sq := dist_squared_perturbation_bound (x' := residue_map_abbrev O ⊤ (is_unit_dilation R x)) (y' := residue_map_abbrev O ⊤ (is_unit_dilation R y)) R.coe_nonneg
    (truncation_has_bounded_support x R) (truncation_has_bounded_support y R) (fun _ _ => rel_after_truncation_bound O _ _) fun _ _ => rel_after_truncation_bound O _ _
  have bounded : dist (is_unit_dilation R x) (is_unit_dilation R y) ≤ dist (residue_map_abbrev O ⊤ (is_unit_dilation R x)) (residue_map_abbrev O ⊤ (is_unit_dilation R y)) + ε / 5 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_nonneg (dist_nonneg (x := residue_map_abbrev O ⊤ (is_unit_dilation R x)) (y := residue_map_abbrev O ⊤ (is_unit_dilation R y))) hε.le
    linarith [add_sq (dist (residue_map_abbrev O ⊤ (is_unit_dilation R x)) (residue_map_abbrev O ⊤ (is_unit_dilation R y))) (ε / 5)]
  have realized_L_lipschitz : ∀ z z' : step_function_structure_entropy_decomposition_determinant L, dist (residue_map_abbrev O ⊤ z) (residue_map_abbrev O ⊤ z') ≤ dist z z' := fun z z' => by
    simpa using (interval_map_lipschitz_one_orthogonal_pair_lattice_steps_2 O ⊤).dist_le_mul z z'
  have h₁ := dist_triangle4 x (is_unit_dilation R x) (is_unit_dilation R y) y
  have h₂ := dist_triangle4 (residue_map_abbrev O ⊤ (is_unit_dilation R x)) (residue_map_abbrev O ⊤ x) (residue_map_abbrev O ⊤ y) (residue_map_abbrev O ⊤ (is_unit_dilation R y))
  have h₃ := realized_L_lipschitz y (is_unit_dilation R y)
  rw [dist_comm x (is_unit_dilation R x)] at h₁
  rw [dist_comm y (is_unit_dilation R y)] at h₃
  linarith [realized_L_lipschitz (is_unit_dilation R x) x]

theorem midpoint_image_distance_bound {X Y : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] [MetricSpace Y] [normed_smul_metric_space Y]
    [katet_metric_space Y] {f : X → Y} (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (hs : ∀ (a : ℝ≥0) x, f (a • x) = a • f x)
    (x y : X) : dist (f (x ⊞₂ y)) (f x ⊞₂ f y) ^ 2 ≤ dist x y ^ 2 - dist (f x) (f y) ^ 2 := by
  have pair_to_index : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have h₁ := (hf _ _).trans_eq ((dist_comm _ _).trans (katet_metric_space.geodesic_dist_from_start x y pair_to_index))
  have h₂ := (hf _ _).trans_eq (katet_metric_space.geodesic_dist_to_end x y pair_to_index)
  have cn := katet_metric_space.midpoint_distance_inequality_convex_geometry_busemann (f x) (f y) (f (katet_metric_space.linear_combination_nonnegativity x y (1 / 2)))
  have s₁ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have s₂ := pow_le_pow_left₀ dist_nonneg h₂ 2
  rw [box, box, hs, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, katet_metric_space.mid, NNReal.coe_ofNat]
  nlinarith

end entropy_decomposition_determinant.distance_integral_bounds
