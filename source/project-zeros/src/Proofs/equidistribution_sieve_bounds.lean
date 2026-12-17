module

public import Proofs.probabilistic_independence_map
import Proofs.interval_indicator_bounds
import Proofs.projection_orth_decomp

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
open normed_smul_metric_space

theorem measure_subadditivity_union {A B B' : product_finite_type → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : probability_x A ≤ probability_x B + probability_x B' := by
  calc probability_x A ≤ probability_x fun ω => B ω ∨ B' ω := measureReal_mono fun ω hω => h ω hω
    _ ≤ probability_x B + probability_x B' := measureReal_union_le _ _

theorem group_action_cancel {Γ : Type} (g : equiv_relabeling_as_monodromy_matrix) (Z : product_finite_type → Γ) : loc_action g⁻¹ (loc_action g Z) = Z := by
  funext ω; simp [loc_action, Equiv.Perm.inv_def]

theorem uniformity_scaled_pair {m : ℕ} [NeZero m] {E₁ E₂ : product_finite_type → ZMod m} (h : uniform_random_variable (shifted_pair E₁ E₂)) (c : ℤ) :
    uniform_random_variable (span_scaled_element E₁ E₂ c) := by
  let e : ZMod m × ZMod m ≃ ZMod m × ZMod m := ⟨fun x => (x.1 + c * x.2, x.2),
    fun x => (x.1 - c * x.2, x.2), fun x => by simp, fun x => by simp⟩
  exact (indep_pair_iff_probabilistic_independence_bounds_3.1 (h.comp (equiv_is_valid e) : uniform_random_variable (shifted_pair (span_scaled_element E₁ E₂ c) E₂))).1

theorem equidistribution_pullback_inverse {s : Sc} {m : ℕ} [NeZero m] {E : product_finite_type → ZMod m} {V : product_finite_type → ℤ} {g : equiv_relabeling_as_monodromy_matrix}
    (h : zmod_equidistribution_main s E (loc_action g V)) (hV : Loc V) : zmod_equidistribution_main s (loc_action g⁻¹ E) V := by
  simpa [group_action_cancel] using h.loc_action (hV.loc_action g) g⁻¹

theorem equidistribution_pair_decomposition {s : Sc} (left_kernel_of_one_minus_eps : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : product_finite_type → ZMod m} {X Y : product_finite_type → ℤ}
    {g : equiv_relabeling_as_monodromy_matrix} {v : ℤ} (hE : uniform_random_variable (shifted_pair E₁ E₂))
    (h : probability_x (fun ω => E₁ ω ≠ slice_by_fixed_q _ X ω ∨ E₂ ω ≠ slice_by_fixed_q _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : probability_x (fun ω => loc_action g (shifted_pair X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    zmod_equidistribution_main s (span_scaled_element E₁ E₂ v) (loc_action g X) ∧ zmod_equidistribution_main s E₂ (loc_action g Y) := by
  have h4 : s.J⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) left_kernel_of_one_minus_eps
  have key : 4 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 := by
    rw [pow_succ]; nlinarith [pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ s.J)) 4]
  have counting_indicator_finite : ∀ A : product_finite_type → Prop, (∀ ω, A ω → (E₁ ω ≠ slice_by_fixed_q _ X ω ∨ E₂ ω ≠ slice_by_fixed_q _ Y ω) ∨
      loc_action g (shifted_pair X Y) ω ≠ (X ω + v * Y ω, Y ω)) → probability_x A ≤ s.J⁻¹ ^ 4 := fun A hA =>
    (measure_subadditivity_union hA).trans (by linarith)
  refine ⟨⟨uniformity_scaled_pair hE v, counting_indicator_finite _ fun ω hω => ?_⟩, ⟨(indep_pair_iff_probabilistic_independence_bounds_3.1 hE).2.1, counting_indicator_finite _ fun ω hω => ?_⟩⟩
  all_goals
    by_contra hc; push Not at hc; obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    simp only [loc_action, shifted_pair, Function.comp, Prod.mk.injEq] at h3
    apply hω; simp only [span_scaled_element, slice_by_fixed_q, loc_action, Function.comp, h1, h2, h3.1, h3.2]
    all_goals push_cast; ring

theorem inverse_j_fifth_nonneg {C₀ : ℕ} {J ε : ℝ} {Q : divisibility_constraints_full C₀ J → Prop} (h : weight_exception_sum_bound ε Q) (hn : 0 < prime_count_in_interval C₀ J) :
    0 ≤ ε := by
  obtain ⟨option_condition, hb, -⟩ := h
  have : (0 : ℝ) < prime_count_in_interval C₀ J := by exact_mod_cast hn
  nlinarith [(Nat.cast_nonneg option_condition.card : (0 : ℝ) ≤ _)]

theorem norm_subadditive_norm_group_action_properties {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y : X) :
    norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  simpa [norm_from_origin] using op_lipschitz x y 0 0

theorem norm_lipschitz_sieve_approximation_bounds_2_3 {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (x y : X) :
    |norm_from_origin x - norm_from_origin y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem dist_eq_abs_val {L : Type*} [valued_complete_lattice L] (hm : top_val L = 1) (y : step_function_structure_entropy_decomposition_determinant L) :
    dist y.is_rat_of y = |y.step_mean| := by
  have h := step_function_structure_entropy_decomposition_determinant.dist_sq_decomposition_orthogonal_pair_lattice_steps hm y.is_rat_of y
  rw [step_function_structure_entropy_decomposition_determinant.valuation_idempotent hm, dist_self, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero hm] at h
  rw [← Real.sqrt_sq dist_nonneg, h, ← Real.sqrt_sq_eq_abs]; ring_nf

structure parameter_conditions (η l : ℝ) : Prop where
  pos : 0 < η
  small : η < 1 / 4
  h_eta_bound_3 : η / 2 ≤ log_ratio_expr η
  le_good_regime_parameter_bounds : log_ratio_expr η ≤ η
  exp_neg_keta_le_three_pow : Real.exp (log_ratio_expr η) ≤ 1 + η
  lower_endpoint_bound : l / 2 ≤ lo η l
  lo_le : lo η l ≤ l
  len : hi_expand η l - lo η l ≤ (1 + η) * lo η l * log_ratio_expr η

theorem shift_join {η l : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 0 ≤ l) : parameter_conditions η l := by
  have hx : 0 < 1 - η / 4 := by linarith
  have hq : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have hw : log_ratio_expr η = Real.log ((1 + η / 2) / (1 - η / 4)) := rfl
  have up := Real.log_le_sub_one_of_pos hq
  have eval_composed_with_w_nonzero := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div, one_sub_div (by positivity), div_le_iff₀ (by linarith), ← hw] at eval_composed_with_w_nonzero
  rw [div_sub_one hx.ne', le_div_iff₀ hx, ← hw] at up
  have hw0 : 0 ≤ log_ratio_expr η := by nlinarith
  refine ⟨h0, h4, by nlinarith, by nlinarith, ?_, by simp only [lo]; nlinarith,
    by simp only [lo]; nlinarith, ?_⟩
  · rw [hw, Real.exp_log hq, div_le_iff₀ hx]; nlinarith
  · simp only [hi_expand, lo]
    nlinarith [mul_le_mul_of_nonneg_left eval_composed_with_w_nonzero hl, mul_nonneg (mul_nonneg hl hw0) h0.le,
      mul_nonneg (mul_nonneg hl hw0) (mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ 1 - η))]

theorem eventually_sieve_approximation_bounds_2 : ∀ᶠ s : Sc in filter_at_infinity, parameter_conditions s.sc_v_eq_inv_log_j_sq s.lam := by
  filter_upwards [t_eventually_ge_const 3, lam_eventually_ge_const 0] with s ht hl
  have h3 : s.t⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) ht
  have hp : 0 < s.t⁻¹ := inv_pos.2 (by linarith)
  have he : s.sc_v_eq_inv_log_j_sq = s.t⁻¹ ^ 2 := rfl
  exact shift_join (by rw [he]; positivity) (by rw [he]; nlinarith) hl

theorem eventually_sqrt_bounds_sieve_approximation_bounds_2_3 : ∀ᶠ s : Sc in filter_at_infinity, s.t⁻¹ / 2 ≤ √(log_ratio_expr s.sc_v_eq_inv_log_j_sq) ∧ √(log_ratio_expr s.sc_v_eq_inv_log_j_sq) ≤ s.t⁻¹ := by
  filter_upwards [eventually_sieve_approximation_bounds_2, t_eventually_ge_const 3] with s w ht
  have height_of_finite_family_nonneg : 0 ≤ s.t⁻¹ := inv_nonneg.2 (by linarith)
  have he : s.sc_v_eq_inv_log_j_sq = s.t⁻¹ ^ 2 := rfl
  constructor
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ s.t⁻¹ / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [w.h_eta_bound_3])
  · rw [← Real.sqrt_sq height_of_finite_family_nonneg, ← he]; exact Real.sqrt_le_sqrt w.le_good_regime_parameter_bounds

theorem eventually_lo_product_bounds : ∀ᶠ s : Sc in filter_at_infinity, 0 ≤ (1 + 3 / √s.t) * lo s.sc_v_eq_inv_log_j_sq s.lam * log_ratio_expr s.sc_v_eq_inv_log_j_sq ∧
    (1 + 3 / √s.t) * lo s.sc_v_eq_inv_log_j_sq s.lam * log_ratio_expr s.sc_v_eq_inv_log_j_sq ≤ s.lam := by
  filter_upwards [eventually_sieve_approximation_bounds_2, t_eventually_ge_const 3] with s w ht
  have hr : 3 / √s.t ≤ 3 := div_le_self (by norm_num) (Real.one_le_sqrt.2 (by linarith))
  have h3 : s.t⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) ht
  have he : s.sc_v_eq_inv_log_j_sq ≤ 1 / 9 := show s.t⁻¹ ^ 2 ≤ 1 / 9 by nlinarith [inv_pos.2 (by linarith : 0 < s.t)]
  have hl : 0 ≤ s.lam := by linarith [w.lower_endpoint_bound, w.lo_le]
  have h_last_bound_3 : 0 ≤ lo s.sc_v_eq_inv_log_j_sq s.lam := by linarith [w.lower_endpoint_bound]
  have hw0 : 0 ≤ log_ratio_expr s.sc_v_eq_inv_log_j_sq := by linarith [w.h_eta_bound_3, w.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.sc_v_eq_inv_log_j_sq s.lam * log_ratio_expr s.sc_v_eq_inv_log_j_sq ≤ 4 * s.lam * s.sc_v_eq_inv_log_j_sq := by
        gcongr <;> first | linarith | exact w.lo_le | exact w.le_good_regime_parameter_bounds
    _ ≤ s.lam := by nlinarith [mul_le_mul_of_nonneg_left he hl]

section apply_martingale_transform
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n j : ℕ} {lam η α : ℝ}
  (T : flat_sequence W n lam η)

theorem t_operator_at_one (j : ℕ) : T.apply_martingale_transform j 1 = T.G (j + 1) := by
  funext E; simp [flat_sequence.apply_martingale_transform, metric_convex_combination]

theorem t_operator_convex_combination_property (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : eqv_and_measurable_structure (T.apply_martingale_transform j α) :=
  T.weighted_sum_equivalence j hj α hα

theorem le_threshold_bound (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Le (T.apply_martingale_transform j α) (kernel_quotient_path_construction W) :=
  T.tower_eval_le_scaled j hj α hα

theorem norm_bound_of_T (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ log_ratio_expr η) {E} (hE : uniform_random_variable E) :
    norm_from_origin (T.apply_martingale_transform j α E) ≤ √(n * log_ratio_expr η) := by
  have hn : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.interpolation_bound_convolution_shift_and_tower_norm_bounds j hj α hα E hE).2.1.trans (by nlinarith))

theorem norm_bound_of_G (hj : j ≤ n) (hw : 0 ≤ log_ratio_expr η) {E} (hE : uniform_random_variable E) :
    norm_from_origin (T.G j E) ≤ √(n * log_ratio_expr η) := by
  have hn : (j : ℝ) ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le (by nlinarith [(T.norm_moment_bound j hj E hE).1])

theorem dist_T_G_formula (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : uniform_random_variable E) :
    dist (T.apply_martingale_transform j α E) (T.G (j + 1) E) = (1 - α) * √(log_ratio_expr η) := by
  rw [← Real.sqrt_sq dist_nonneg, flat_sequence.apply_martingale_transform, (T.interpolation_bound_convolution_shift_and_tower_norm_bounds j hj α hα E hE).2.2,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hα.2])]

end apply_martingale_transform

end entropy_decomposition_determinant.probabilistic_independence_bounds.symmetry_extension
