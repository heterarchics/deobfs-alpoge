module

public import Proofs.gauss_sum_orthogonality
public import Proofs.interval_indicator_integral

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : modular_function_space W j}

abbrev apply_martingale_transform (G : modular_function_space W j) (G' : modular_function_space W (j + 1)) (α : ℝ≥0) : modular_function_space W (j + 1) :=
  fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem gamma_properties_under_bound (h : valid_params_probabilistic_independence_bounds p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ}
    (hk : 2 * Real.exp (log_ratio_expr η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * interval_indicator_probabilistic_independence_bounds_3 η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (scaled_gamma_minus_mu k γ μ : ℝ) = (k * α * lo η l - μ) * interval_indicator_probabilistic_independence_bounds_3 η l μ ∧
      (gamma_support_indicator γ μ : ℝ) = μ * interval_indicator_probabilistic_independence_bounds_3 η l μ := by
  have extend_char_hom_integral := lo_pos_and_le_upper h
  by_cases hw : μ ∈ shift_join η l
  · have hγ : (γ μ : ℝ) = lo η l * α := by rw [e, indicator_function_on_set_equals_one hw, NNReal.coe_one, mul_one]
    have top : μ < lo η l * Real.exp (log_ratio_expr η) := integral_equals_lower_bound_times_exp h ▸ hw.2
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      rw [hγ]; nlinarith [mul_le_mul_of_nonneg_left hk extend_char_hom_integral.le]
    obtain ⟨on, off⟩ := expr_eq_under_bound (k := k)    (extend_char_hom_integral.trans hw.1) two
    rw [on, off, hγ, indicator_function_on_set_equals_one hw, NNReal.coe_one]
    refine ⟨Or.inr ⟨hγ ▸ two, ?_⟩, by ring, by ring⟩
    nlinarith [hw.1, (NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  · have z : γ μ = 0 := by simpa [indicator_function_off_set_equals_zero hw] using e μ
    simp [z, scaled_gamma_minus_mu, gamma_support_indicator, indicator_function_off_set_equals_zero hw]

private theorem absolute_value_bound_gamma (h : valid_params_probabilistic_independence_bounds p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * interval_indicator_probabilistic_independence_bounds_3 η l μ| ≤ η / k * interval_indicator_probabilistic_independence_bounds_3 η l μ := by
  by_cases hw : μ ∈ shift_join η l
  · rw [indicator_function_on_set_equals_one hw, NNReal.coe_one, mul_one, mul_one]
    have extend_char_hom_integral := lo_pos_and_le_upper h
    have up : μ ≤ (1 + η) * lo η l := by
      have := hw.2; simp only [hi_expand, lo] at this ⊢
      nlinarith [mul_nonneg (mul_nonneg (by linarith [h.sum_le_sqrt_bound] : (0 : ℝ) ≤ l) h.eta_pos.le)
        (by linarith [h.eta_lt_quarter] : (0 : ℝ) ≤ 1 - η)]
    have e : μ / (k * lo η l) - k⁻¹ = (μ / lo η l - 1) / k := by field_simp
    rw [e, abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [(one_le_div extend_char_hom_integral).2 hw.1.le, h.eta_pos],
      by linarith [(div_le_iff₀ extend_char_hom_integral).2 up]⟩) hk.le
  · simp [indicator_function_off_set_equals_zero hw]

private def indicator_truncation (η l : ℝ) (k : ℕ) : ℝ → ℝ≥0 :=
  {μ | 2 * μ ≤ k * (min_gap_nnreal η l μ : ℝ)}.indicator (min_gap_nnreal η l)
private theorem indicator_truncation_satisfies_condition (k : ℕ) : measurable_bdd_above_on_Ico p (indicator_truncation η l k) :=
  (min_gap_measure_property η l).pred_dom_indicator (measurableSet_le (by fun_prop)
    (measurable_const.mul (measurable_coe_nnreal_real.comp (min_gap_measure_property (p := p) η l).1)))

private theorem truncated_function_approximation_bounds (h : valid_params_probabilistic_independence_bounds p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (indicator_truncation η l k μ = 0 ∨ 2 * μ ≤ k * (indicator_truncation η l k μ : ℝ) ∧ (indicator_truncation η l k μ : ℝ) ≤ μ) ∧
      |(k * min_gap_nnreal η l μ : ℝ) - k * indicator_truncation η l k μ| ≤ 2 * hi_expand η l * interval_indicator_probabilistic_independence_bounds_3 η l μ ∧
      |(scaled_gamma_minus_mu k (indicator_truncation η l k) μ : ℝ) - k * indicator_truncation η l k μ| ≤ hi_expand η l * interval_indicator_probabilistic_independence_bounds_3 η l μ ∧
      |(gamma_support_indicator (indicator_truncation η l k) μ : ℝ) - 0| ≤ hi_expand η l * interval_indicator_probabilistic_independence_bounds_3 η l μ := by
  have extend_char_hom_integral := lo_pos_and_le_upper h
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 ≤ hi_expand η l * interval_indicator_probabilistic_independence_bounds_3 η l μ := mul_nonneg (by rw [integral_equals_lower_bound_times_exp h]; positivity) (by simp)
  have h_nonzero_in_shift_join : min_gap_nnreal η l μ ≠ 0 → μ ∈ shift_join η l := fun hp => by
    have := lt_min_iff.1 (lt_of_not_ge fun le => hp (Real.toNNReal_eq_zero.2 le))
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  set S := {μ | 2 * μ ≤ k * (min_gap_nnreal η l μ : ℝ)}
  by_cases hz : indicator_truncation η l k μ = 0
  · obtain ⟨on, off⟩ := zero_at_root_preserved (k := k) hz
    refine ⟨Or.inl hz, ?_, by simp [on, hz, kernel_preservation_bounded_height_polynomials_and_eigenform_exi], by simp [off, kernel_preservation_bounded_height_polynomials_and_eigenform_exi]⟩
    rw [hz, NNReal.coe_zero, mul_zero, sub_zero]
    by_cases hp : min_gap_nnreal η l μ = 0
    · simp [hp]; linarith
    have hc : μ ∉ S := fun hc => hp (by rw [← hz]; exact (Set.indicator_of_mem hc _).symm)
    rw [abs_of_nonneg (by positivity), indicator_function_on_set_equals_one (h_nonzero_in_shift_join hp), NNReal.coe_one, mul_one]
    linarith [(h_nonzero_in_shift_join hp).2, not_le.1 (show ¬ 2 * μ ≤ k * (min_gap_nnreal η l μ : ℝ) from hc)]
  have hc : μ ∈ S := by by_contra hc; exact hz (Set.indicator_of_notMem hc _)
  have e : indicator_truncation η l k μ = min_gap_nnreal η l μ := Set.indicator_of_mem hc _
  have hw := h_nonzero_in_shift_join (e ▸ hz)
  have mu_is_nonzero : 0 < μ := extend_char_hom_integral.trans hw.1
  have hl : hi_expand η l ≤ 2 * lo η l := by simp only [hi_expand, lo]; nlinarith [h.eta_pos, h.eta_lt_quarter, h.sum_le_sqrt_bound]
  have le : (min_gap_nnreal η l μ : ℝ) ≤ μ := by
    rw [min_gap_nnreal, Real.coe_toNNReal']
    exact max_le ((min_le_left _ _).trans (by linarith [hw.1])) mu_is_nonzero.le
  obtain ⟨on, off⟩ := expr_eq_under_bound (k := k) mu_is_nonzero (e ▸ hc : 2 * μ ≤ k * (indicator_truncation η l k μ : ℝ))
  rw [indicator_function_on_set_equals_one hw, NNReal.coe_one, mul_one, mul_one, on, off, e, sub_self, abs_zero,
    sub_sub_cancel_left, abs_neg, sub_zero, abs_of_pos mu_is_nonzero]
  exact ⟨Or.inr ⟨hc, le⟩, by linarith [hw.2], hw.2.le, hw.2.le⟩

variable [W.IsDense] {O : valuation_lift_structure D η l G} (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG
theorem lift_preserved_under_convex_combination {G' : modular_function_space W (j + 1)} (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_3 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • interval_indicator_probabilistic_independence_bounds_3 η l) (apply_martingale_transform G G' α) := by
  have hb := ((O.lift_one_zero_up_succ h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)
  rwa [mul_one, mul_one, tsub_add_cancel_of_le hα, _root_.smul_zero, zero_add] at hb

omit [W.IsDense] h hG in
private theorem zmod2_sign_decomposition_as_binary_convolution {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (g : transfer_structure_congruence p j)
    (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    Z_F_family O γ g C s =
      O.Z.F (scaled_gamma_minus_mu C.card γ) (subspace_measure_difference g s) ⊞₂ O.Z.F (gamma_support_indicator γ) (subspace_measure_difference g (one_point_swap_infinity_and_zero s)) :=
  O.Z.split_into_two_components (independence_of_family_from_finset g) hγ C e (one_point_ne_involution_orthogonal_lift_decomposition_3 s)

theorem lift_one_exp_bound {G' : modular_function_space W (j + 1)} (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_3 η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (g : transfer_structure_congruence p j) (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (log_ratio_expr η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := scaled_grid_construction (fun E => c • apply_martingale_transform G G' α E) (fun E => c • G.up (j + 1) E) g
    norm_from_origin (fibonacci_map_zmod_p p C x s) ^ 2 = C.card ^ 2 * norm_from_origin (x s) ^ 2 -
      2 * C.card * α * lo η l * (hi_expand η l - lo η l) + (hi_expand η l ^ 2 - lo η l ^ 2) ∧
    dist (fibonacci_map_zmod_p p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi_expand η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibonacci_map_zmod_p p C x s)
        (scaled_grid_construction (apply_martingale_transform G G' (α - (C.card : ℝ≥0)⁻¹)) (apply_martingale_transform G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * log_ratio_expr η) / C.card := by
  intro c x
  have extend_char_hom_integral := lo_pos_and_le_upper h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ extend_char_hom_integral.le
  have law := O.pushforward_measure h hG
  have d₀ := group_homomorphism_evaluation_nonzero g s
  have d₁ := group_homomorphism_evaluation_nonzero g (one_point_swap_infinity_and_zero s)
  have ind := linear_indep_pair_under_involution (independence_of_family_from_finset g) s
  have hq : O.Lift c (c • α • interval_indicator_probabilistic_independence_bounds_3 η l) fun E => c • apply_martingale_transform G G' α E := by
    simpa using (lift_preserved_under_convex_combination h hG hG' hα).smul h hG c
  set γ := c • α • interval_indicator_probabilistic_independence_bounds_3 η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * interval_indicator_probabilistic_independence_bounds_3 η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have weighted_step_function := gamma_properties_under_bound h hα hk eγ
  have hon := iterate_preserves_property_orthogonal_lift_decomposition hq.weighted_step_function C.card
  have hoff := transform_preserves_property_orthogonal_lift_decomposition hq.weighted_step_function
  have to_multilinear_map := zmod2_sign_decomposition_as_binary_convolution (O := O) hq.weighted_step_function g C (fun μ _ => (weighted_step_function μ).1) s
  have combine_two_height_bounds := norm_squared_formula_orthogonal_lift_decomposition_3 O.Z law h d₁ hoff 0 1 fun μ _ => by rw [(weighted_step_function μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [lifted_sum_norm_squared h hG hq, orthogonal_decomposition_sq h hG hq, to_multilinear_map, norm_sq_expansion, O.Z.f_f_indep_zero hon hoff ind, combine_two_height_bounds,
      norm_squared_formula_orthogonal_lift_decomposition_3 O.Z law h d₀ hon (C.card * α * lo η l) (-1) fun μ _ => by
        rw [(weighted_step_function μ).2.1]; ring,
      norm_squared_formula_orthogonal_lift_decomposition_3 O.Z law h d₀ hq.weighted_step_function (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [lifted_sum_distance_identity h hG hq, to_multilinear_map, ← op_zero_right (O.Z.F ((C.card : ℝ≥0) • γ) (subspace_measure_difference g s)),
      ← B_F_zero_is_zero O.Z d₁, orthogonal_decomposition_of_distance O.Z ind hon hoff (hq.weighted_step_function.smul _) zero_is_valid_weight, B_F_zero_is_zero O.Z d₁,
      ← norm_from_origin, combine_two_height_bounds, distance_squared_formula_orthogonal_lift_decomposition O.Z law h d₀ hon (hq.weighted_step_function.smul _) 0 (-1) fun μ _ => by
        simp [(weighted_step_function μ).2.1, eγ]; ring]
    ring
  have kronecker_delta_index : 0 ≤ log_ratio_expr η := by linarith [h.le_good_regime_parameter_bounds.1, h.eta_pos]
  have ceiling_quotient_formula : (1 : ℝ) ≤ C.card * α := by linarith [Real.add_one_le_exp (log_ratio_expr η)]
  have drop_first_var_aeval : (0 : ℝ) < C.card := by nlinarith [(NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' drop_first_var_aeval]
    exact ceiling_quotient_formula
  have unit_ball_embedding : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]; exact (mul_pos drop_first_var_aeval extend_char_hom_integral).ne'
  have l₀ := lift_preserved_under_convex_combination h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := lift_preserved_under_convex_combination h hG hG' (inv.trans hα)
  obtain ⟨mem, to_onnf_abbrev⟩ := lifted_sum_decomposition h hG hq g C s
  obtain ⟨mem', full_step_window_eq⟩ := lift_decomposition_orthogonal_lift_decomposition h hG l₀ l₁ g s
  have T := iterate_reduction O h hG g
  rw [← (box_map_isometry_preserves_structure h hG O.T ((box_is_closed_and_compact h hG g).1.smul _ _ mem) (eventually_approximation_probabilistic_independence_bounds.closure_subset_2 mem')).1, O.T.O_map_smul,
    ← valuation_lift_structure.to_onnf_abbrev, ← valuation_lift_structure.to_onnf_abbrev, to_onnf_abbrev, full_step_window_eq, smul_dist_add _ (Z_F_family O γ g C s), smul_smul,
    inv_mul_cancel₀ unit_ball_embedding, to_multilinear_map, smul_dist_add, ← O.Z.f_map_smul hon _ d₀, ← O.Z.f_map_smul hoff _ d₁,
    T.op_lipschitz (T.relation_closed_under_addition (admissibility_of_Z_F O h hG g (hon.smul _) d₀) (admissibility_of_Z_F O h hG g (hoff.smul _) d₁))
      (T.relation_closed_under_addition (admissibility_of_Z_F O h hG g l₀.weighted_step_function d₀) (admissibility_of_Z_F O h hG g l₁.weighted_step_function d₁))]
  have h_derivation_witness : 0 ≤ η / C.card := div_nonneg h.eta_pos.le drop_first_var_aeval.le
  have b₀ := dist_bound_energy_triangle O.Z law h d₀ (hon.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.weighted_step_function h_derivation_witness fun μ _ => by
    refine (absolute_value_bound_gamma h drop_first_var_aeval μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv,
      NNReal.coe_natCast, hc, (weighted_step_function μ).2.1]
    field_simp
    ring
  have b₁ := dist_bound_energy_triangle O.Z law h d₁ (hoff.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.weighted_step_function h_derivation_witness fun μ _ => by
    refine (absolute_value_bound_gamma h drop_first_var_aeval μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc,
      (weighted_step_function μ).2.2]
    ring
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.eta_pos.le (Real.sqrt_nonneg _)) drop_first_var_aeval.le)).1 ?_
  rw [orthogonal_decomposition_of_distance O.Z ind (hon.smul _) (hoff.smul _) l₀.weighted_step_function l₁.weighted_step_function]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2)
    (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt kronecker_delta_index, Real.sq_sqrt (by linarith)]
  ring

theorem lift_phi_definition {q : modular_function_space W (j + 1)} (hq : O.Lift (upper_bound_nnreal η l) (min_gap_nnreal η l) q) (g : transfer_structure_congruence p j)
    (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := scaled_grid_construction q (fun E => upper_bound_nnreal η l • G.up (j + 1) E) g
    dist (fibonacci_map_zmod_p p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(log_ratio_expr η) := by
  intro Φ
  have law := O.pushforward_measure h hG
  have hψ' := indicator_truncation_satisfies_condition (p := p) (η := η) (l := l) C.card
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 ≤ hi_expand η l := by rw [integral_equals_lower_bound_times_exp h]; exact mul_nonneg (lo_pos_and_le_upper h).le (Real.exp_pos _).le
  set F := fun (γ : ℝ → ℝ≥0) v => O.Z.F ((C.card : ℝ≥0) • γ) (subspace_measure_difference g v)
  have swap : ∀ v, dist (F (min_gap_nnreal η l) v) (F (indicator_truncation η l C.card) v) ≤ 2 * hi_expand η l * √(log_ratio_expr η) := fun v =>
    dist_bound_energy_triangle O.Z law h (group_homomorphism_evaluation_nonzero g v) (hq.weighted_step_function.smul _) (hψ'.smul _) (by linarith)
      fun μ hμ => by simpa using (truncated_function_approximation_bounds h C.card hμ).2.1
  have forall_transfer : dist (Z_F_family O (min_gap_nnreal η l) g C s) (Z_F_family O (indicator_truncation η l C.card) g C s) ≤
      2 * hi_expand η l * √(log_ratio_expr η) := by
    refine (sum_dist_triangle_ineq C s).trans ?_
    rcases C.eq_empty_or_nonempty with rfl | ne
    · simp; nlinarith [Real.sqrt_nonneg (log_ratio_expr η)]
    have drop_first_var_aeval : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (Finset.sum_le_sum fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ drop_first_var_aeval.ne'])
    have := swap v
    simp only [F] at this
    rw [O.Z.f_map_smul hq.weighted_step_function _ (group_homomorphism_evaluation_nonzero g v), O.Z.f_map_smul hψ' _ (group_homomorphism_evaluation_nonzero g v),
      normed_smul_metric_space.dist_smul_nnreal] at this
    rw [le_div_iff₀' drop_first_var_aeval]; exact_mod_cast this
  have han : dist (Z_F_family O (indicator_truncation η l C.card) g C s) (F (indicator_truncation η l C.card) s) ≤
      hi_expand η l * √(log_ratio_expr η) + hi_expand η l * √(log_ratio_expr η) := by
    rw [zmod2_sign_decomposition_as_binary_convolution hψ' g C (fun μ hμ => (truncated_function_approximation_bounds h C.card hμ).1) s, ← op_zero_right (F _ s),
      ← B_F_zero_is_zero O.Z (group_homomorphism_evaluation_nonzero g (one_point_swap_infinity_and_zero s))]
    refine (op_lipschitz _ _ _ _).trans (add_le_add ?_ ?_) <;>
      refine dist_bound_energy_triangle O.Z law h (group_homomorphism_evaluation_nonzero g _) ?_ ?_ kernel_preservation_bounded_height_polynomials_and_eigenform_exi fun μ hμ => ?_
    exacts [iterate_preserves_property_orthogonal_lift_decomposition hψ' _, hψ'.smul _, by simpa using (truncated_function_approximation_bounds h C.card hμ).2.2.1,
      transform_preserves_property_orthogonal_lift_decomposition hψ', zero_is_valid_weight, (truncated_function_approximation_bounds h C.card hμ).2.2.2]
  have base_case_implies_step : 6 * hi_expand η l ≤ 7 * l := by rw [hi_expand]; nlinarith [h.sum_le_sqrt_bound, h.eta_lt_quarter]
  rw [lifted_sum_distance_identity h hG hq]
  refine (dist_triangle4 _ _ (F (indicator_truncation η l C.card) s) _).trans
    ((add_le_add_three forall_transfer han ((dist_comm _ _).trans_le (swap s))).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right base_case_implies_step (Real.sqrt_nonneg (log_ratio_expr η))]

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
