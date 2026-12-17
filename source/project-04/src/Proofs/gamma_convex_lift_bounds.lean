module

public import Proofs.orthogonal_lift_decomposition
public import Proofs.density_integral_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : reduction_structure_residue_map_module_structure W j}

abbrev valuation_condition_at_variable (G : reduction_structure_residue_map_module_structure W j) (G' : reduction_structure_residue_map_module_structure W (j + 1)) (α : ℝ≥0) : reduction_structure_residue_map_module_structure W (j + 1) := fun E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E

omit [Fact p.Prime] in
private theorem gamma_pointwise_bounds (h : sieve_parameter_conditions p η l) {α : ℝ≥0} (hα : α ≤ 1) {k : ℕ} (hk : 2 * Real.exp (eval_option_pl_u η) ≤ k * α)
    {γ : ℝ → ℝ≥0} (e : ∀ μ, (γ μ : ℝ) = lo η l * α * interval_indicator_probabilistic_independence_bounds_2 η l μ) (μ : ℝ) :
    (γ μ = 0 ∨ 2 * μ ≤ k * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) ∧
      (scaled_gamma_minus_mu k γ μ : ℝ) = (k * α * lo η l - μ) * interval_indicator_probabilistic_independence_bounds_2 η l μ ∧ (gamma_support_indicator γ μ : ℝ) = μ * interval_indicator_probabilistic_independence_bounds_2 η l μ := by
  have extend_char_hom_integral := lo_positive_row_ops_weighted_comb h
  by_cases hw : μ ∈ shift_join η l
  · have e₁ : (γ μ : ℝ) = lo η l * α := by simpa [interval_indicator_equals_one_on_shifted_submodule hw] using e μ
    have two : 2 * μ ≤ k * (γ μ : ℝ) := by
      have := mul_le_mul_of_nonneg_left hk extend_char_hom_integral.le
      have := hw.2.trans_eq (equals_lo_times_exp h)
      rw [e₁]
      linarith
    obtain ⟨a, b⟩ := values_when_gamma_dominates (extend_char_hom_integral.trans hw.1) two
    refine ⟨.inr ⟨two, e₁ ▸ (mul_le_of_le_one_right extend_char_hom_integral.le hα).trans hw.1.le⟩, ?_, ?_⟩
    · rw [a, e₁, interval_indicator_equals_one_on_shifted_submodule hw, NNReal.coe_one]
      ring
    · rw [b, interval_indicator_equals_one_on_shifted_submodule hw, NNReal.coe_one,    mul_one]
  · have e₀ : γ μ = 0 := by simpa [density_vanishes_outside_support hw] using e μ
    simp [e₀, both_zero_at_gamma_zero (k     := k) e₀, density_vanishes_outside_support hw]

private theorem ratio_bounded_by_two (h : sieve_parameter_conditions p η l) {k : ℝ} (hk : 0 < k) (μ : ℝ) :
    |(μ / (k * lo η l) - k⁻¹) * interval_indicator_probabilistic_independence_bounds_2 η l μ| ≤ η / k * interval_indicator_probabilistic_independence_bounds_2 η l μ := by
  by_cases hw : μ ∈ shift_join η l
  · have extend_char_hom_integral := lo_positive_row_ops_weighted_comb h
    have up : μ ≤ lo η l * (1 + η) := (hw.2.trans_eq (equals_lo_times_exp h)).le.trans (by gcongr; exact h.le_eta.2.2)
    have e : μ / (k * lo η l) - k⁻¹ = (μ - lo η l) / lo η l / k := by field_simp
    rw [interval_indicator_equals_one_on_shifted_submodule hw, NNReal.coe_one, mul_one, mul_one, e,
      abs_of_nonneg (div_nonneg (div_nonneg (sub_nonneg.2 hw.1.le) extend_char_hom_integral.le) hk.le)]
    gcongr
    rw [div_le_iff₀ extend_char_hom_integral]
    linarith
  · simp [density_vanishes_outside_support hw]

private def truncated_gamma_indicator (η l : ℝ) (k : ℕ) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (teichmuller_product η l μ : ℝ)}.indicator (teichmuller_product η l)
private theorem truncated_gamma_satisfies_condition (k : ℕ) : measurable_bdd_above_condition p (truncated_gamma_indicator η l k) := (indicator_identity η l).admissible_indicator (measurableSet_le
  (measurable_id.const_mul 2) ((measurable_coe_nnreal_real.comp (indicator_identity (p := p) η l).1).const_mul _))
private theorem truncated_gamma_approximation_bounds (h : sieve_parameter_conditions p η l) (k : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (truncated_gamma_indicator η l k μ = 0 ∨ 2 * μ ≤ k * (truncated_gamma_indicator η l k μ : ℝ) ∧ (truncated_gamma_indicator η l k μ : ℝ) ≤ μ) ∧
      |(k * teichmuller_product η l μ : ℝ) - k * truncated_gamma_indicator η l k μ| ≤ 2 * hi_embedding η l * interval_indicator_probabilistic_independence_bounds_2 η l μ ∧
      |(scaled_gamma_minus_mu k (truncated_gamma_indicator η l k) μ : ℝ) - k * truncated_gamma_indicator η l k μ| ≤ hi_embedding η l * interval_indicator_probabilistic_independence_bounds_2 η l μ ∧
      |(gamma_support_indicator (truncated_gamma_indicator η l k) μ : ℝ) - 0| ≤ hi_embedding η l * interval_indicator_probabilistic_independence_bounds_2 η l μ := by
  have mu_is_nonzero : 0 < μ := zero_lt_one.trans_le hμ.1
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 ≤ hi_embedding η l := mul_nonneg (by linarith [h.q_times_H1_times_exp_le_H1_pi]) (by linarith [h.eta_pos])
  obtain ⟨small, supp⟩ := h.bounds_and_support μ
  by_cases sigma_tendsto_at_top : 2 * μ ≤ k * (teichmuller_product η l μ : ℝ)
  · have e : truncated_gamma_indicator η l k μ = teichmuller_product η l μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (teichmuller_product η l μ : ℝ)}) sigma_tendsto_at_top _
    have hw : μ ∈ shift_join η l := supp.1 (pos_of_ne_zero fun e₀ => by rw [e₀] at sigma_tendsto_at_top; simp at sigma_tendsto_at_top; linarith)
    obtain ⟨a, b⟩ := values_when_gamma_dominates (γ := truncated_gamma_indicator η l k) mu_is_nonzero (e ▸ sigma_tendsto_at_top)
    have low : η * l / 2 ≤ lo η l := by rw [lo]; nlinarith [h.q_times_H1_times_exp_le_H1_pi, h.eta_pos, h.eta_lt_quarter]
    rw [a, b, e, interval_indicator_equals_one_on_shifted_submodule hw]
    refine ⟨.inr ⟨sigma_tendsto_at_top, small.trans (low.trans hw.1.le)⟩, by simpa using kernel_preservation_bounded_height_polynomials_and_eigenform_exi, ?_, ?_⟩ <;>
      simpa [abs_of_pos mu_is_nonzero] using hw.2.le
  · have e : truncated_gamma_indicator η l k μ = 0 := Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (teichmuller_product η l μ : ℝ)}) sigma_tendsto_at_top _
    obtain ⟨a, b⟩ := both_zero_at_gamma_zero (k := k) e
    rw [a, b, e]
    refine ⟨.inl rfl, ?_, by simpa using mul_nonneg kernel_preservation_bounded_height_polynomials_and_eigenform_exi (NNReal.coe_nonneg _),
      by simpa using mul_nonneg kernel_preservation_bounded_height_polynomials_and_eigenform_exi (NNReal.coe_nonneg _)⟩
    rw [NNReal.coe_zero, mul_zero, sub_zero, abs_of_nonneg (by positivity)]
    by_cases hw : μ ∈ shift_join η l
    · rw [interval_indicator_equals_one_on_shifted_submodule hw, NNReal.coe_one]
      linarith [hw.2, not_le.1 sigma_tendsto_at_top]
    · simp [density_vanishes_outside_support hw, nonpos_iff_eq_zero.1 (not_lt.1 (mt supp.1 hw))]

variable [W.IsDense] {O : valuation_lift_structure D η l G} (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG
theorem convex_combination_preserves_lift {G' : reduction_structure_residue_map_module_structure W (j + 1)} (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_2 η l) G') {α : ℝ≥0} (hα : α ≤ 1) :
    O.Lift 1 (α • interval_indicator_probabilistic_independence_bounds_2 η l) (valuation_condition_at_variable G G' α) := by
  simpa [tsub_add_cancel_of_le hα] using ((O.lift_one_zero_succ h hG).smul h hG (1 - α)).box h hG (hG'.smul h hG α)

omit [W.IsDense] h hG in
private theorem conductor_as_sum_of_valuations {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) (g : transfer_structure_congruence p j) (C : Finset (OnePoint (ZMod p)))
    (e : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ = 0 ∨ 2 * μ ≤ C.card * (γ μ : ℝ) ∧ (γ μ : ℝ) ≤ μ) (s) :
    alg_hom_eval O γ g C s = O.Z.F (scaled_gamma_minus_mu C.card γ) (complex_linear_part_one g s) ⊞₂ O.Z.F (gamma_support_indicator γ) (complex_linear_part_one g (one_point_inversion s)) :=
  O.Z.cardinality_weighted_gamma_decomposition (finite_product_ghost_components g) hγ C e (one_point_ne_involution_orthogonal_lift_decomposition_2 s)

theorem lift_convex_combination_decomposition {G' : reduction_structure_residue_map_module_structure W (j + 1)} (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_2 η l) G') {α : ℝ≥0} (hα : α ≤ 1) (g : transfer_structure_congruence p j)
    (C : Finset (OnePoint (ZMod p))) (hk : 2 * Real.exp (eval_option_pl_u η) ≤ C.card * α) (s) :
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := map_to_w_mf (fun E => c • valuation_condition_at_variable G G' α E) (fun E => c • G.up (j + 1) E) g
    norm_from_origin (map_fiber_function p C x s) ^ 2 = C.card ^ 2 * norm_from_origin (x s) ^ 2 - 2 * C.card * α * lo η l * (hi_embedding η l - lo η l) +
      (hi_embedding η l ^ 2 - lo η l ^ 2) ∧
    dist (map_fiber_function p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = hi_embedding η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • map_fiber_function p C x s) (map_to_w_mf (valuation_condition_at_variable G G' (α - (C.card : ℝ≥0)⁻¹)) (valuation_condition_at_variable G G' (C.card : ℝ≥0)⁻¹) g s) ≤
      η * √(2 * eval_option_pl_u η) / C.card := by
  intro c x
  have extend_char_hom_integral := lo_positive_row_ops_weighted_comb h
  have hc : (c : ℝ) = lo η l := Real.coe_toNNReal _ extend_char_hom_integral.le
  have hq : O.Lift c (c • α • interval_indicator_probabilistic_independence_bounds_2 η l) fun E => c • valuation_condition_at_variable G G' α E := by
    simpa using (convex_combination_preserves_lift h hG hG' hα).smul h hG c
  set γ := c • α • interval_indicator_probabilistic_independence_bounds_2 η l
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * α * interval_indicator_probabilistic_independence_bounds_2 η l μ := fun μ => by simp [γ, hc, mul_assoc]
  have invariant_extends_to_all_levels := gamma_pointwise_bounds h hα hk eγ
  have to_multilinear_map := conductor_as_sum_of_valuations (O := O) hq.invariant_extends_to_all_levels g C (fun μ _ => (invariant_extends_to_all_levels μ).1) s
  have law := O.C_measure_equals h hG
  have d₀ := lifted_element_nonzero g s
  have d₁ := lifted_element_nonzero g (one_point_inversion s)
  have ind := linear_independent_pair_under_transform (finite_product_ghost_components g) s
  have on := scaled_gamma_satisfies_condition hq.invariant_extends_to_all_levels C.card
  have off := gamma_indicator_satisfies_condition hq.invariant_extends_to_all_levels
  have norm_sq_orthogonal := norm_squared_formula_orthogonal_lift_decomposition_2 O.Z law h d₁ off 0 1 fun μ _ => by rw [(invariant_extends_to_all_levels μ).2.2]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [lift_finset_norm_squared_formula h hG hq, pythagorean_norm_identity h hG hq, to_multilinear_map, norm_add_sq_x, O.Z.pairing_f_f_orthogonal on off ind, norm_sq_orthogonal,
      norm_squared_formula_orthogonal_lift_decomposition_2 O.Z law h d₀ on (C.card * α * lo η l) (-1) fun μ _ => by rw [(invariant_extends_to_all_levels μ).2.1]; ring,
      norm_squared_formula_orthogonal_lift_decomposition_2 O.Z law h d₀ hq.invariant_extends_to_all_levels (lo η l * α) 0 fun μ _ => by rw [eγ]; ring]
    ring
  · rw [lift_finset_distance_identity h hG hq, to_multilinear_map, ← infop_zero_right (O.Z.F (_ • γ) _), ← B_F_zero O.Z d₁,
      dist_B_F_product_orthogonal O.Z ind on off (hq.invariant_extends_to_all_levels.smul _) zero_orthogonal_lift_decomposition, B_F_zero O.Z d₁, ← norm_from_origin, norm_sq_orthogonal,
      dist_squared_formula O.Z law h d₀ on (hq.invariant_extends_to_all_levels.smul _) 0 (-1) fun μ _ => by simp [(invariant_extends_to_all_levels μ).2.1, eγ]; ring]
    ring
  have bounding_sequence : (2 : ℝ) ≤ C.card * α := le_trans (by linarith [Real.add_one_le_exp (eval_option_pl_u η), h.le_eta.1, h.eta_pos]) hk
  have degree_formula_local_embedding_approximation : (2 : ℝ) ≤ C.card := bounding_sequence.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hα)
  have drop_first_var_aeval : (0 : ℝ) < C.card := by linarith
  have inv : (C.card : ℝ≥0)⁻¹ ≤ α := by
    rw [← NNReal.coe_le_coe, NNReal.coe_inv, NNReal.coe_natCast, inv_le_iff_one_le_mul₀' drop_first_var_aeval]
    linarith
  have unit_ball_embedding : (C.card : ℝ≥0) * c ≠ 0 := by
    rw [← NNReal.coe_ne_zero, NNReal.coe_mul, hc]
    exact (mul_pos drop_first_var_aeval extend_char_hom_integral).ne'
  have l₀ := convex_combination_preserves_lift h hG hG' (tsub_le_self.trans hα : α - (C.card : ℝ≥0)⁻¹ ≤ 1)
  have l₁ := convex_combination_preserves_lift h hG hG' (inv.trans hα)
  obtain ⟨mem, A_is_normal⟩ := lift_finset_sum_evaluation h hG hq g C s
  obtain ⟨mem', full_step_window_eq⟩ := lift_decomposition_two_cocycles h hG l₀ l₁ g s
  have T := pair_satisfies O h hG g
  rw [← (map_preserves_dist_and_structure h hG O.T ((range_is_closed_set h hG g).1.smul _ _ mem) (eventually_approximation_probabilistic_independence_bounds.closure_subset_range mem')).1, O.T.limit_map_preserves_smul, ← valuation_lift_structure.A_is_normal, ← valuation_lift_structure.A_is_normal,
    A_is_normal, full_step_window_eq, smul_sup_x _ (alg_hom_eval O γ g C s), smul_smul, inv_mul_cancel₀ unit_ball_embedding, to_multilinear_map, smul_sup_x, ← O.Z.F_nnreal_smul on _ d₀,
    ← O.Z.F_nnreal_smul off _ d₁,
    T.shift_isometry (T.common_orthogonal_add (condition_holds_for_zf O h hG g (on.smul _) d₀) (condition_holds_for_zf O h hG g (off.smul _) d₁))
      (T.common_orthogonal_add (condition_holds_for_zf O h hG g l₀.invariant_extends_to_all_levels d₀) (condition_holds_for_zf O h hG g l₁.invariant_extends_to_all_levels d₁))]
  have eta_pos : 0 ≤ η / C.card := div_nonneg h.eta_pos.le drop_first_var_aeval.le
  have b₀ := dist_bound_via_meet O.Z law h d₀ (on.smul ((C.card : ℝ≥0) * c)⁻¹) l₀.invariant_extends_to_all_levels eta_pos fun μ _ => by
    refine (ratio_bounded_by_two h drop_first_var_aeval μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_sub inv, NNReal.coe_natCast,
      hc, (invariant_extends_to_all_levels μ).2.1]
    field_simp
    ring
  have b₁ := dist_bound_via_meet O.Z law h d₁ (off.smul ((C.card : ℝ≥0) * c)⁻¹) l₁.invariant_extends_to_all_levels eta_pos fun μ _ => by
    refine (ratio_bounded_by_two h drop_first_var_aeval μ).trans_eq' (congrArg _ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, hc, (invariant_extends_to_all_levels μ).2.2]
    ring
  have kronecker_delta_index : 0 ≤ eval_option_pl_u η := by linarith [h.le_eta.1, h.eta_pos]
  refine (sq_le_sq₀ dist_nonneg (div_nonneg (mul_nonneg h.eta_pos.le (Real.sqrt_nonneg _)) drop_first_var_aeval.le)).1 ?_
  rw [dist_B_F_product_orthogonal O.Z ind (on.smul _) (off.smul _) l₀.invariant_extends_to_all_levels l₁.invariant_extends_to_all_levels]
  refine (add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt kronecker_delta_index, Real.sq_sqrt (by linarith)]
  ring

theorem lift_phi_decomposition {q : reduction_structure_residue_map_module_structure W (j + 1)} (hq : O.Lift (residue_field_of_W η l) (teichmuller_product η l) q) (g : transfer_structure_congruence p j) (C : Finset (OnePoint (ZMod p))) (s) :
    let Φ := map_to_w_mf q (fun E => residue_field_of_W η l • G.up (j + 1) E) g
    dist (map_fiber_function p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(eval_option_pl_u η) := by
  intro Φ
  have law := O.C_measure_equals h hG
  have ψ' := truncated_gamma_satisfies_condition (p := p) (η := η) (l := l) C.card
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : 0 ≤ hi_embedding η l := mul_nonneg (by linarith [h.q_times_H1_times_exp_le_H1_pi]) (by linarith [h.eta_pos])
  have pass : ∀ v, dist (O.Z.F ((C.card : ℝ≥0) • teichmuller_product η l) (complex_linear_part_one g v))
      (O.Z.F ((C.card : ℝ≥0) • truncated_gamma_indicator η l C.card) (complex_linear_part_one g v)) ≤ 2 * hi_embedding η l * √(eval_option_pl_u η) := fun v => dist_bound_via_meet O.Z law h (lifted_element_nonzero g v) (hq.invariant_extends_to_all_levels.smul _) (ψ'.smul _)
    (by linarith) fun μ hμ => by simpa using (truncated_gamma_approximation_bounds h C.card hμ).2.1
  have forall_transfer : dist (alg_hom_eval O (teichmuller_product η l) g C s) (alg_hom_eval O (truncated_gamma_indicator η l C.card) g C s) ≤ 2 * hi_embedding η l * √(eval_option_pl_u η) := by
    rcases C.eq_empty_or_nonempty with rfl | ne
    · exact (distance_triangle_inequality_sum _ s).trans (by rw [Finset.sum_empty]; positivity)
    have drop_first_var_aeval : (0 : ℝ) < C.card := by exact_mod_cast ne.card_pos
    refine (distance_triangle_inequality_sum C s).trans ((Finset.sum_le_card_nsmul _ _ (2 * hi_embedding η l * √(eval_option_pl_u η) / C.card) fun v _ => ?_).trans_eq ?_)
    · have := pass v
      rw [O.Z.F_nnreal_smul hq.invariant_extends_to_all_levels _ (lifted_element_nonzero g v), O.Z.F_nnreal_smul ψ' _ (lifted_element_nonzero g v), normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure] at this
      rwa [le_div_iff₀' drop_first_var_aeval]
    · rw [nsmul_eq_mul, mul_div_cancel₀ _ drop_first_var_aeval.ne']
  have han : dist (alg_hom_eval O (truncated_gamma_indicator η l C.card) g C s) (O.Z.F ((C.card : ℝ≥0) • truncated_gamma_indicator η l C.card) (complex_linear_part_one g s)) ≤
      hi_embedding η l * √(eval_option_pl_u η) + hi_embedding η l * √(eval_option_pl_u η) := by
    rw [conductor_as_sum_of_valuations ψ' g C fun μ hμ => (truncated_gamma_approximation_bounds h C.card hμ).1, ← infop_zero_right (O.Z.F (_ • _) _),
      ← B_F_zero O.Z (lifted_element_nonzero g (one_point_inversion s))]
    exact (shift_isometry _ _ _ _).trans (add_le_add
      (dist_bound_via_meet O.Z law h (lifted_element_nonzero g s) (scaled_gamma_satisfies_condition ψ' _) (ψ'.smul _) kernel_preservation_bounded_height_polynomials_and_eigenform_exi fun μ hμ => by
        simpa using (truncated_gamma_approximation_bounds h C.card hμ).2.2.1)
      (dist_bound_via_meet O.Z law h (lifted_element_nonzero g _) (gamma_indicator_satisfies_condition ψ') zero_orthogonal_lift_decomposition kernel_preservation_bounded_height_polynomials_and_eigenform_exi fun μ hμ =>
        (truncated_gamma_approximation_bounds h C.card hμ).2.2.2))
  have base_case_implies_step : 6 * hi_embedding η l ≤ 7 * l := by rw [hi_embedding]; nlinarith [h.q_times_H1_times_exp_le_H1_pi, h.eta_lt_quarter]
  rw [lift_finset_distance_identity h hG hq]
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three forall_transfer han ((dist_comm _ _).trans_le (pass s))).trans ?_)
  linarith [mul_le_mul_of_nonneg_right base_case_implies_step (Real.sqrt_nonneg (eval_option_pl_u η))]

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_teichmuller_lift
