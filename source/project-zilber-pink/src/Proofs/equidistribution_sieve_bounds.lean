module

public import Proofs.perm_group_action_bounds
import Proofs.interval_indicator_bounds
import Proofs.projection_orth_decomp

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (weight_exception_sum_bound)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space

theorem measure_subadditivity_union {A B B' : saturation_set → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : probability_x A ≤ probability_x B + probability_x B' := by
  calc probability_x A ≤ probability_x fun ω => B ω ∨ B' ω := measureReal_mono fun ω hω => h ω hω
    _ ≤ probability_x B + probability_x B' := measureReal_union_le _ _

theorem inverse_action_cancellation {Γ : Type} (g : equiv_relabeling_as_monodromy_matrix) (Z : saturation_set → Γ) : loc_action g⁻¹ (loc_action g Z) = Z := by
  funext ω; simp [loc_action, Equiv.Perm.inv_def]

theorem uniformity_scaled_pair {m : ℕ} [NeZero m] {E₁ E₂ : saturation_set → ZMod m} (h : proper_analytic_action_data (pair_height_add E₁ E₂)) (c : ℤ) :
    proper_analytic_action_data (height_inv_real_le_two E₁ E₂ c) := by
  let e : ZMod m × ZMod m ≃ ZMod m × ZMod m := ⟨fun x => (x.1 + c * x.2, x.2),
    fun x => (x.1 - c * x.2, x.2), fun x => by simp, fun x => by simp⟩
  exact (indep_pair_iff_probabilistic_independence_bounds_3.1 (h.comp (equiv_is_measurable e) : proper_analytic_action_data (pair_height_add (height_inv_real_le_two E₁ E₂ c) E₂))).1

theorem equidistribution_pullback_inverse {s : Sc} {m : ℕ} [NeZero m] {E : saturation_set → ZMod m} {V : saturation_set → ℤ} {g : equiv_relabeling_as_monodromy_matrix}
    (h : zmod_equidistribution_main s E (loc_action g V)) (hV : Loc V) : zmod_equidistribution_main s (loc_action g⁻¹ E) V := by
  simpa [inverse_action_cancellation] using h.loc_action (hV.loc_action g) g⁻¹

theorem equidistribution_pair_decomposition {s : Sc} (left_kernel_of_one_minus_eps : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : saturation_set → ZMod m} {X Y : saturation_set → ℤ}
    {g : equiv_relabeling_as_monodromy_matrix} {v : ℤ} (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (h : probability_x (fun ω => E₁ ω ≠ real_span_lie _ X ω ∨ E₂ ω ≠ real_span_lie _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : probability_x (fun ω => loc_action g (pair_height_add X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    zmod_equidistribution_main s (height_inv_real_le_two E₁ E₂ v) (loc_action g X) ∧ zmod_equidistribution_main s E₂ (loc_action g Y) := by
  have h4 : s.J⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) left_kernel_of_one_minus_eps
  have key : 4 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 := by
    rw [pow_succ]; nlinarith [pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ s.J)) 4]
  have property_C_monotone : ∀ A : saturation_set → Prop, (∀ ω, A ω → (E₁ ω ≠ real_span_lie _ X ω ∨ E₂ ω ≠ real_span_lie _ Y ω) ∨
      loc_action g (pair_height_add X Y) ω ≠ (X ω + v * Y ω, Y ω)) → probability_x A ≤ s.J⁻¹ ^ 4 := fun A hA =>
    (measure_subadditivity_union hA).trans (by linarith)
  refine ⟨⟨uniformity_scaled_pair hE v, property_C_monotone _ fun ω hω => ?_⟩, ⟨(indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1, property_C_monotone _ fun ω hω => ?_⟩⟩
  all_goals
    by_contra hc; push Not at hc; obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    simp only [loc_action, pair_height_add, Function.comp, Prod.mk.injEq] at h3
    apply hω; simp only [height_inv_real_le_two, real_span_lie, loc_action, Function.comp, h1, h2, h3.1, h3.2]
    all_goals push_cast; ring

theorem inverse_j_fifth_nonneg {C₀ : ℕ} {J ε : ℝ} {Q : product_dimension_structure C₀ J → Prop} (h : weight_exception_sum_bound ε Q) (hn : 0 < prime_count_in_interval C₀ J) :
    0 ≤ ε := by
  obtain ⟨option_condition, hb, -⟩ := h
  have : (0 : ℝ) < prime_count_in_interval C₀ J := by exact_mod_cast hn
  nlinarith [(Nat.cast_nonneg option_condition.card : (0 : ℝ) ≤ _)]

theorem add_subadditive_norm {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y : X) :
    p_adic_norm_formula (x ⊞₂ y) ≤ p_adic_norm_formula x + p_adic_norm_formula y := by
  simpa [p_adic_norm_formula] using shift_preserves_distance_orthogonal_shift_algebra x y 0 0

theorem norm_lipschitz_sieve_approximation_bounds_2_3 {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x y : X) :
    |p_adic_norm_formula x - p_adic_norm_formula y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem dist_eq_abs_val {L : Type*} [valued_complete_lattice L] (hm : lift_sum_formula L = 1) (y : step_function_structure_entropy_decomposition_determinant L) :
    dist y.is_rat_of y = |y.step_mean| := by
  have h := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps hm y.is_rat_of y
  rw [step_function_structure_entropy_decomposition_determinant.valuation_idempotent hm, dist_self, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm] at h
  rw [← Real.sqrt_sq dist_nonneg, h, ← Real.sqrt_sq_eq_abs]; ring_nf

structure parameter_conditions (η l : ℝ) : Prop where
  pos : 0 < η
  small : η < 1 / 4
  h_eta_bound_5 : η / 2 ≤ log_ratio_expr η
  le_good_regime_parameter_bounds : log_ratio_expr η ≤ η
  exp_bound_from_log_inequality : Real.exp (log_ratio_expr η) ≤ 1 + η
  lower_endpoint_bound : l / 2 ≤ lo η l
  lo_le : lo η l ≤ l
  len : hi_expand η l - lo η l ≤ (1 + η) * lo η l * log_ratio_expr η

theorem holds_for_small_eta {η l : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 0 ≤ l) : parameter_conditions η l := by
  have hx : 0 < 1 - η / 4 := by linarith
  have hq : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have hw : log_ratio_expr η = Real.log ((1 + η / 2) / (1 - η / 4)) := rfl
  have up := Real.log_le_sub_one_of_pos hq
  have bounded_of_succ := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div, one_sub_div (by positivity), div_le_iff₀ (by linarith), ← hw] at bounded_of_succ
  rw [div_sub_one hx.ne', le_div_iff₀ hx, ← hw] at up
  have hw0 : 0 ≤ log_ratio_expr η := by nlinarith
  refine ⟨h0, h4, by nlinarith, by nlinarith, ?_, by simp only [lo]; nlinarith,
    by simp only [lo]; nlinarith, ?_⟩
  · rw [hw, Real.exp_log hq, div_le_iff₀ hx]; nlinarith
  · simp only [hi_expand, lo]
    nlinarith [mul_le_mul_of_nonneg_left bounded_of_succ hl, mul_nonneg (mul_nonneg hl hw0) h0.le,
      mul_nonneg (mul_nonneg hl hw0) (mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ 1 - η))]

theorem eventually_sieve_approximation_bounds_2 : ∀ᶠ s : Sc in good_filter, parameter_conditions s.inv_sq s.lam := by
  filter_upwards [eventually_c_le_t 3, eventually_c_le_lam 0] with s ht hl
  have h3 : s.t⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) ht
  have hp : 0 < s.t⁻¹ := inv_pos.2 (by linarith)
  have he : s.inv_sq = s.t⁻¹ ^ 2 := rfl
  exact holds_for_small_eta (by rw [he]; positivity) (by rw [he]; nlinarith) hl

theorem eventually_sqrt_bounds_sieve_approximation_bounds_2_3 : ∀ᶠ s : Sc in good_filter, s.t⁻¹ / 2 ≤ √(log_ratio_expr s.inv_sq) ∧ √(log_ratio_expr s.inv_sq) ≤ s.t⁻¹ := by
  filter_upwards [eventually_sieve_approximation_bounds_2, eventually_c_le_t 3] with s w ht
  have height_of_finite_family_nonneg : 0 ≤ s.t⁻¹ := inv_nonneg.2 (by linarith)
  have he : s.inv_sq = s.t⁻¹ ^ 2 := rfl
  constructor
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ s.t⁻¹ / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [w.h_eta_bound_5])
  · rw [← Real.sqrt_sq height_of_finite_family_nonneg, ← he]; exact Real.sqrt_le_sqrt w.le_good_regime_parameter_bounds

theorem eventually_lo_product_bounds : ∀ᶠ s : Sc in good_filter, 0 ≤ (1 + 3 / √s.t) * lo s.inv_sq s.lam * log_ratio_expr s.inv_sq ∧
    (1 + 3 / √s.t) * lo s.inv_sq s.lam * log_ratio_expr s.inv_sq ≤ s.lam := by
  filter_upwards [eventually_sieve_approximation_bounds_2, eventually_c_le_t 3] with s w ht
  have hr : 3 / √s.t ≤ 3 := div_le_self (by norm_num) (Real.one_le_sqrt.2 (by linarith))
  have h3 : s.t⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) ht
  have he : s.inv_sq ≤ 1 / 9 := show s.t⁻¹ ^ 2 ≤ 1 / 9 by nlinarith [inv_pos.2 (by linarith : 0 < s.t)]
  have hl : 0 ≤ s.lam := by linarith [w.lower_endpoint_bound, w.lo_le]
  have h_last_bound_4 : 0 ≤ lo s.inv_sq s.lam := by linarith [w.lower_endpoint_bound]
  have hw0 : 0 ≤ log_ratio_expr s.inv_sq := by linarith [w.h_eta_bound_5, w.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.inv_sq s.lam * log_ratio_expr s.inv_sq ≤ 4 * s.lam * s.inv_sq := by
        gcongr <;> first | linarith | exact w.lo_le | exact w.le_good_regime_parameter_bounds
    _ ≤ s.lam := by nlinarith [mul_le_mul_of_nonneg_left he hl]

section apply_martingale_transform
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j : ℕ} {lam η α : ℝ}
  (T : flat_sequence W n lam η)

theorem t_operator_at_one (j : ℕ) : T.apply_martingale_transform j 1 = T.G (j + 1) := by
  funext E; simp [flat_sequence.apply_martingale_transform, metric_convex_combination]

theorem t_operator_convex_combination_property (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : eqv_and_measurable_structure (T.apply_martingale_transform j α) :=
  T.interpolation_properties j hj α hα

theorem le_threshold_bound (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Le (T.apply_martingale_transform j α) (gamma_condition W) :=
  T.tower_eval_le_scaled j hj α hα

theorem norm_bound_of_T (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ log_ratio_expr η) {E} (hE : proper_analytic_action_data E) :
    p_adic_norm_formula (T.apply_martingale_transform j α E) ≤ √(n * log_ratio_expr η) := by
  have hn : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.interpolation_bound_convolution_shift_and_tower_norm_bounds j hj α hα E hE).2.1.trans (by nlinarith))

theorem norm_bound_of_G (hj : j ≤ n) (hw : 0 ≤ log_ratio_expr η) {E} (hE : proper_analytic_action_data E) :
    p_adic_norm_formula (T.G j E) ≤ √(n * log_ratio_expr η) := by
  have hn : (j : ℝ) ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le (by nlinarith [(T.norm_moment_bound j hj E hE).1])

theorem dist_T_G_formula (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : proper_analytic_action_data E) :
    dist (T.apply_martingale_transform j α E) (T.G (j + 1) E) = (1 - α) * √(log_ratio_expr η) := by
  rw [← Real.sqrt_sq dist_nonneg, flat_sequence.apply_martingale_transform, (T.interpolation_bound_convolution_shift_and_tower_norm_bounds j hj α hα E hE).2.2,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hα.2])]

end apply_martingale_transform

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
