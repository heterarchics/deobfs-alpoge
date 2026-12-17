module

public import Proofs.gauss_sum_orthogonality_2
public import Proofs.interval_indicator_integral

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : divisibility_structure W j}

abbrev apply_martingale_transform (G : divisibility_structure W j) (G' : divisibility_structure W (j + 1)) (α : ℝ≥0) : divisibility_structure W (j + 1) :=
  fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem gamma_properties_under_bound (h : valid_params_probabilistic_independence_bounds p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ}
    (hk : 2 * Real.exp (log_ratio_expr η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * interval_indicator_probabilistic_independence_bounds_3 η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (scaled_gamma_minus_mu k γ μ : ℝ) = (k * α * lo η l - μ) * interval_indicator_probabilistic_independence_bounds_3 η l μ ∧
      (gamma_support_indicator γ μ : ℝ) = μ * interval_indicator_probabilistic_independence_bounds_3 η l μ := by
  have extend_char_hom_integral := lo_pos_and_le_upper h
  by_cases hw : μ ∈ holds_for_small_eta η l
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

private theorem ratio_bounded_by_two (h : valid_params_probabilistic_independence_bounds p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * interval_indicator_probabilistic_independence_bounds_3 η l μ| ≤ η / k * interval_indicator_probabilistic_independence_bounds_3 η l μ := by
  by_cases hw : μ ∈ holds_for_small_eta η l
  · rw [indicator_function_on_set_equals_one hw, NNReal.coe_one, mul_one, mul_one]
    have extend_char_hom_integral := lo_pos_and_le_upper h
    have up : μ ≤ (1 + η) * lo η l := by
      have := hw.2; simp only [hi_expand, lo] at this ⊢
      nlinarith [mul_nonneg (mul_nonneg (by linarith [h.height_one_inv_le_two] : (0 : ℝ) ≤ l) h.eta_pos.le)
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

private theorem multi_approximation_bounds (h : valid_params_probabilistic_independence_bounds p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (indicator_truncation η l k μ = 0 ∨ 2 * μ ≤ k * (indicator_truncation η l k μ : ℝ) ∧ (indicator_truncation η l k μ : ℝ) ≤ μ) ∧
      |(k * min_gap_nnreal η l μ : ℝ) - k * indicator_truncation η l k μ| ≤ 2 * hi_expand η l * interval_indicator_probabilistic_independence_bounds_3 η l μ ∧
      |(scaled_gamma_minus_mu k (indicator_truncation η l k) μ : ℝ) - k * indicator_truncation η l k μ| ≤ hi_expand η l * interval_indicator_probabilistic_independence_bounds_3 η l μ ∧
      |(gamma_support_indicator (indicator_truncation η l k) μ : ℝ) - 0| ≤ hi_expand η l * interval_indicator_probabilistic_independence_bounds_3 η l μ := by
  have extend_char_hom_integral := lo_pos_and_le_upper h
  have kernel_preservation_bounded_height_polynomials_and_eigenform_existence : 0 ≤ hi_expand η l * interval_indicator_probabilistic_independence_bounds_3 η l μ := mul_nonneg (by rw [integral_equals_lower_bound_times_exp h]; positivity) (by simp)
  have h_nonzero_in_shift_join : min_gap_nnreal η l μ ≠ 0 → μ ∈ holds_for_small_eta η l := fun hp => by
    have := lt_min_iff.1 (lt_of_not_ge fun le => hp (Real.toNNReal_eq_zero.2 le))
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  set S := {μ | 2 * μ ≤ k * (min_gap_nnreal η l μ : ℝ)}
  by_cases hz : indicator_truncation η l k μ = 0
  · obtain ⟨on, off⟩ := zero_at_root_preserved (k := k) hz
    refine ⟨Or.inl hz, ?_, by simp [on, hz, kernel_preservation_bounded_height_polynomials_and_eigenform_existence], by simp [off, kernel_preservation_bounded_height_polynomials_and_eigenform_existence]⟩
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
  have hl : hi_expand η l ≤ 2 * lo η l := by simp only [hi_expand, lo]; nlinarith [h.eta_pos, h.eta_lt_quarter, h.height_one_inv_le_two]
  have le : (min_gap_nnreal η l μ : ℝ) ≤ μ := by
    rw [min_gap_nnreal, Real.coe_toNNReal']
    exact max_le ((min_le_left _ _).trans (by linarith [hw.1])) mu_is_nonzero.le
  obtain ⟨on, off⟩ := expr_eq_under_bound (k := k) mu_is_nonzero (e ▸ hc : 2 * μ ≤ k * (indicator_truncation η l k μ : ℝ))
  rw [indicator_function_on_set_equals_one hw, NNReal.coe_one, mul_one, mul_one, on, off, e, sub_self, abs_zero,
    sub_sub_cancel_left, abs_neg, sub_zero, abs_of_pos mu_is_nonzero]
  exact ⟨Or.inr ⟨hc, le⟩, by linarith [hw.2], hw.2.le, hw.2.le⟩

variable [W.IsDense] {O : valuation_lift_structure D η l G} (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG
theorem lift_preserved_under_convex_combination {G' : divisibility_structure W (j + 1)} (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_3 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • interval_indicator_probabilistic_independence_bounds_3 η l) (apply_martingale_transform G G' α) := by
  have hb := ((O.lift_one_zero_up_succ h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)
  rwa [mul_one, mul_one, tsub_add_cancel_of_le hα, _root_.smul_zero, zero_add] at hb

omit [W.IsDense] h hG in
private theorem zmod2_sign_decomposition_as_binary_convolution {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (g : transfer_structure_congruence p j)
    (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    Z_F_family O γ g C s =
      O.Z.F (scaled_gamma_minus_mu C.card γ) (evaluate_group_homomorphism_at_point g s) ⊞₂ O.Z.F (gamma_support_indicator γ) (evaluate_group_homomorphism_at_point g (one_point_swap_infinity_and_zero s)) :=
  O.Z.split_into_two_components (independence_of_family_from_finset g) hγ C e (one_point_ne_involution_orthogonal_lift_decomposition_3 s)

theorem lift_one_exp_bound {G' : divisibility_structure W (j + 1)} (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_3 η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (g : transfer_structure_congruence p j) (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (log_ratio_expr η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := scaled_grid_construction (fun E => c • apply_martingale_transform G G' α E) (fun E => c • G.up (j + 1) E) g
    p_adic_norm_formula (fibonacci_map_zmod_p p C x s) ^ 2 = C.card ^ 2 * p_adic_norm_formula (x s) ^ 2 -
      2 * C.card * α * lo η l * (hi_expand η l - lo η l) + (hi_expand η l ^ 2 - lo η l ^ 2) ∧
    dist (fibonacci_map_zmod_p p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi_expand η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • fibonacci_map_zmod_p p C x s)
        (scaled_grid_construction (apply_martingale_transform G G' (α - (C.card : ℝ≥0)⁻¹)) (apply_martingale_transform G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * log_ratio_expr η) / C.card := by
  intro c x
  have extend_char_hom_integral := lo_pos_and_le_upper h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ extend_char_hom_integral.le
  have law := O.measure_m_equals_opaque_constant h hG
  have d₀ := group_homomorphism_evaluation_nonzero g s
  have d₁ := group_homomorphism_evaluation_nonzero g (one_point_swap_infinity_and_zero s)
  have ind := linear_indep_pair_under_involution (independence_of_family_from_finset g) s
  have hq : O.Lift c (c • α • interval_indicator_probabilistic_independence_bounds_3 η l) fun E => c • apply_martingale_transform G G' α E := by
    simpa using (lift_preserved_under_convex_combination h hG hG' hα).smul h hG c
  set γ := c • α • interval_indicator_probabilistic_independence_bounds_3 η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * interval_indicator_probabilistic_independence_bounds_3 η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have is_orthogonal_to_span_generalized := gamma_properties_under_bound h hα hk eγ
  have hon := iterate_preserves_property_orthogonal_lift_decomposition hq.is_orthogonal_to_span_generalized C.card
  have hoff := transform_preserves_property_orthogonal_lift_decomposition hq.is_orthogonal_to_span_generalized
  have base_structure_exists := zmod2_sign_decomposition_as_binary_convolution (O := O) hq.is_orthogonal_to_span_generalized g C (fun μ _ => (is_orthogonal_to_span_generalized μ).1) s
  have combine_two_height_bounds := norm_squared_formula_orthogonal_lift_decomposition_3 O.Z law h d₁ hoff 0 1 fun μ _ => by rw [(is_orthogonal_to_span_generalized μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [lifted_sum_norm_squared h hG hq, lifted_element_norm_squared h hG hq, base_structure_exists, norm_sq_expansion, O.Z.f_f_indep_zero hon hoff ind, combine_two_height_bounds,
      norm_squared_formula_orthogonal_lift_decomposition_3 O.Z law h d₀ hon (C.card * α * lo η l) (-1) fun μ _ => by
        rw [(is_orthogonal_to_span_generalized μ).2.1]; ring,
      norm_squared_formula_orthogonal_lift_decomposition_3 O.Z law h d₀ hq.is_orthogonal_to_span_generalized (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [lifted_sum_distance_identity h hG hq, base_structure_exists, ← op_zero_right (O.Z.F ((C.card : ℝ≥0) • γ) (evaluate_group_homomorphism_at_point g s)),
      ← B_F_zero_is_zero O.Z d₁, orthogonal_decomposition_of_distance O.Z ind hon hoff (hq.is_orthogonal_to_span_generalized.smul _) zero_is_valid_exponent, B_F_zero_is_zero O.Z d₁,
      ← p_adic_norm_formula, combine_two_height_bounds, distance_squared_formula_orthogonal_lift_decomposition O.Z law h d₀ hon (hq.is_orthogonal_to_span_generalized.smul _) 0 (-1) fun μ _ => by
        simp [(is_orthogonal_to_span_generalized μ).2.1, eγ]; ring]
    ring
  have w_is_grade_zero : 0 ≤ log_ratio_expr η := by linarith [h.le_good_regime_parameter_bounds.1, h.eta_pos]
  have matrix_right_inverse : (1 : ℝ) ≤ C.card * α := by linarith [Real.add_one_le_exp (log_ratio_expr η)]
  have kappa_injective : (0 : ℝ) < C.card := by nlinarith [(NNReal.coe_le_coe.2 hα : (α : ℝ) ≤ 1), α.2]
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' kappa_injective]
    exact matrix_right_inverse
  have derivation_vanishes_on_k0 : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]; exact (mul_pos kappa_injective extend_char_hom_integral).ne'
  have l₀ := lift_preserved_under_convex_combination h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := lift_preserved_under_convex_combination h hG hG' (inv.trans hα)
  obtain ⟨mem, to_onnf_abbrev⟩ := lifted_sum_decomposition h hG hq g C s
  obtain ⟨mem', full_step_window_eq⟩ := lift_decomposition_orthogonal_lift_decomposition h hG l₀ l₁ g s
  have T := iterate_R_ge_two O h hG g
  rw [← (box_map_isometry_preserves_structure h hG O.T ((box_is_closed_and_compact h hG g).1.smul _ _ mem) (eventually_approximation_probabilistic_independence_bounds.closure_subset_2 mem')).1, O.T.O_map_smul,
    ← valuation_lift_structure.to_onnf_abbrev, ← valuation_lift_structure.to_onnf_abbrev, to_onnf_abbrev, full_step_window_eq, box_equivariant _ (Z_F_family O γ g C s), smul_smul,
    inv_mul_cancel₀ derivation_vanishes_on_k0, base_structure_exists, box_equivariant, ← O.Z.f_map_smul hon _ d₀, ← O.Z.f_map_smul hoff _ d₁,
    T.shift_preserves_distance_orthogonal_shift_algebra (T.relation_closed_under_addition (admissibility_of_Z_F O h hG g (hon.smul _) d₀) (admissibility_of_Z_F O h hG g (hoff.smul _) d₁))
      (T.relation_closed_under_addition (admissibility_of_Z_F O h hG g l₀.is_orthogonal_to_span_generalized d₀) (admissibility_of_Z_F O h hG g l₁.is_orthogonal_to_span_generalized d₁))]
  have h_derivation_witness : 0 ≤ η / C.card := div_nonneg h.eta_pos.le kappa_injective.le
  have b₀ := distance_upper_bound_orthogonal_lift_decomposition O.Z law h d₀ (hon.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.is_orthogonal_to_span_generalized h_derivation_witness fun μ _ => by
    refine (ratio_bounded_by_two h kappa_injective μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv,
      NNReal.coe_natCast, hc, (is_orthogonal_to_span_generalized μ).2.1]
    field_simp
    ring
  have b₁ := distance_upper_bound_orthogonal_lift_decomposition O.Z law h d₁ (hoff.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.is_orthogonal_to_span_generalized h_derivation_witness fun μ _ => by
    refine (ratio_bounded_by_two h kappa_injective μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc,
      (is_orthogonal_to_span_generalized μ).2.2]
    ring
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.eta_pos.le (Real.sqrt_nonneg _)) kappa_injective.le)).1 ?_
  rw [orthogonal_decomposition_of_distance O.Z ind (hon.smul _) (hoff.smul _) l₀.is_orthogonal_to_span_generalized l₁.is_orthogonal_to_span_generalized]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2)
    (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt w_is_grade_zero, Real.sq_sqrt (by linarith)]
  ring

theorem lift_phi_definition {q : divisibility_structure W (j + 1)} (hq : O.Lift (eigendecomposition_data η l) (min_gap_nnreal η l) q) (g : transfer_structure_congruence p j)
    (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := scaled_grid_construction q (fun E => eigendecomposition_data η l • G.up (j + 1) E) g
    dist (fibonacci_map_zmod_p p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(log_ratio_expr η) := by
  intro Φ
  have law := O.measure_m_equals_opaque_constant h hG
  have hψ' := indicator_truncation_satisfies_condition (p := p) (η := η) (l := l) C.card
  have kernel_preservation_bounded_height_polynomials_and_eigenform_existence : 0 ≤ hi_expand η l := by rw [integral_equals_lower_bound_times_exp h]; exact mul_nonneg (lo_pos_and_le_upper h).le (Real.exp_pos _).le
  set F := fun (γ : ℝ → ℝ≥0) v => O.Z.F ((C.card : ℝ≥0) • γ) (evaluate_group_homomorphism_at_point g v)
  have swap : ∀ v, dist (F (min_gap_nnreal η l) v) (F (indicator_truncation η l C.card) v) ≤ 2 * hi_expand η l * √(log_ratio_expr η) := fun v =>
    distance_upper_bound_orthogonal_lift_decomposition O.Z law h (group_homomorphism_evaluation_nonzero g v) (hq.is_orthogonal_to_span_generalized.smul _) (hψ'.smul _) (by linarith)
      fun μ hμ => by simpa using (multi_approximation_bounds h C.card hμ).2.1
  have basis_decomposition_with_bounds : dist (Z_F_family O (min_gap_nnreal η l) g C s) (Z_F_family O (indicator_truncation η l C.card) g C s) ≤
      2 * hi_expand η l * √(log_ratio_expr η) := by
    refine (lipschitz_orthogonal_lift_decomposition C s).trans ?_
    rcases C.eq_empty_or_nonempty with rfl | ne
    · simp; nlinarith [Real.sqrt_nonneg (log_ratio_expr η)]
    have kappa_injective : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (Finset.sum_le_sum fun v _ => ?_).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ kappa_injective.ne'])
    have := swap v
    simp only [F] at this
    rw [O.Z.f_map_smul hq.is_orthogonal_to_span_generalized _ (group_homomorphism_evaluation_nonzero g v), O.Z.f_map_smul hψ' _ (group_homomorphism_evaluation_nonzero g v),
      normed_smul_metric_space.dist_smul_nnreal] at this
    rw [le_div_iff₀' kappa_injective]; exact_mod_cast this
  have han : dist (Z_F_family O (indicator_truncation η l C.card) g C s) (F (indicator_truncation η l C.card) s) ≤
      hi_expand η l * √(log_ratio_expr η) + hi_expand η l * √(log_ratio_expr η) := by
    rw [zmod2_sign_decomposition_as_binary_convolution hψ' g C (fun μ hμ => (multi_approximation_bounds h C.card hμ).1) s, ← op_zero_right (F _ s),
      ← B_F_zero_is_zero O.Z (group_homomorphism_evaluation_nonzero g (one_point_swap_infinity_and_zero s))]
    refine (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (add_le_add ?_ ?_) <;>
      refine distance_upper_bound_orthogonal_lift_decomposition O.Z law h (group_homomorphism_evaluation_nonzero g _) ?_ ?_ kernel_preservation_bounded_height_polynomials_and_eigenform_existence fun μ hμ => ?_
    exacts [iterate_preserves_property_orthogonal_lift_decomposition hψ' _, hψ'.smul _, by simpa using (multi_approximation_bounds h C.card hμ).2.2.1,
      transform_preserves_property_orthogonal_lift_decomposition hψ', zero_is_valid_exponent, (multi_approximation_bounds h C.card hμ).2.2.2]
  have scaled_matrix_entry_expansion : 6 * hi_expand η l ≤ 7 * l := by rw [hi_expand]; nlinarith [h.height_one_inv_le_two, h.eta_lt_quarter]
  rw [lifted_sum_distance_identity h hG hq]
  refine (dist_triangle4 _ _ (F (indicator_truncation η l C.card) s) _).trans
    ((add_le_add_three basis_decomposition_with_bounds han ((dist_comm _ _).trans_le (swap s))).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_right scaled_matrix_entry_expansion (Real.sqrt_nonneg (log_ratio_expr η))]

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
