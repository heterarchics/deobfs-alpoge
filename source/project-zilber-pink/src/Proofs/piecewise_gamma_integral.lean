module

public import Proofs.butterfly_exchange_law

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (scaled_q_and_g_bound)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l : ℝ}

theorem piecewise_gamma_evaluation {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ holds_for_small_eta η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    piecewise_weight_coefficient η l j ϱ γ i μ = if i < j then ϱ * interval_indicator_probabilistic_independence_bounds_3 η l μ else if i = j then γ μ else 0 := by
  have h0 : γ μ * (1 - interval_indicator_probabilistic_independence_bounds_3 η l μ) = 0 := by
    by_cases hμ : μ ∈ holds_for_small_eta η l
    · simp [interval_indicator_probabilistic_independence_bounds_3, Set.indicator_of_mem hμ]
    · simp [hγ μ hμ]
  have h1 : γ μ * interval_indicator_probabilistic_independence_bounds_3 η l μ = γ μ := by
    by_cases hμ : μ ∈ holds_for_small_eta η l
    · simp [interval_indicator_probabilistic_independence_bounds_3, Set.indicator_of_mem hμ]
    · simp [hγ μ hμ]
  unfold piecewise_weight_coefficient
  split_ifs <;> simp [h0, h1] <;> omega
theorem infimum_constant_gamma {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ holds_for_small_eta η l, γ μ = 0) {c ϱ : ℝ≥0} (le : c ≤ ϱ) :
    (fun _ _ => c) ⊓ piecewise_weight_coefficient η l j ϱ γ = piecewise_weight_coefficient η l j c ((fun _ => c) ⊓ γ) := by
  have hγ' : ∀ μ ∉ holds_for_small_eta η l, ((fun _ => c) ⊓ γ) μ = 0 := fun μ hμ => by simp [hγ μ hμ]
  funext i μ
  show c ⊓ piecewise_weight_coefficient η l j ϱ γ i μ = piecewise_weight_coefficient η l j c ((fun _ => c) ⊓ γ) i μ
  rw [piecewise_gamma_evaluation hγ, piecewise_gamma_evaluation hγ']
  split_ifs
  · by_cases hμ : μ ∈ holds_for_small_eta η l
    · simp [interval_indicator_probabilistic_independence_bounds_3, Set.indicator_of_mem hμ, le]
    · simp [interval_indicator_probabilistic_independence_bounds_3, Set.indicator_of_notMem hμ]
  · rfl
  · simp
omit [Fact p.Prime] in
theorem integrability_of_gamma {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  rw [Real.norm_eq_abs, NNReal.abs_eq]
  exact_mod_cast hC ⟨μ, hμ, rfl⟩
theorem integral_squared_bound_multilinear_form_constructions_3 (h : valid_params_probabilistic_independence_bounds p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ => l.toNNReal) ⊓ ρ • min_gap_nnreal η l) μ : ℝ) - (l.toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) μ) ^ 2 ∂inverse_measure_on_Ico p
      ≤ l ^ 2 / ρ := by
  have hl : (0 : ℝ) < l := by linarith [h.height_one_inv_le_two]
  have hw : MeasurableSet (holds_for_small_eta η l) := measurableSet_Ioo
  calc _ = ∫ μ in holds_for_small_eta η l, (max (l - ρ * min_gap_nnreal η l μ) 0) ^ 2 ∂inverse_measure_on_Ico p := by
        rw [← integral_indicator hw]
        congr 1
        funext μ
        by_cases hμ : μ ∈ holds_for_small_eta η l
        · simp only [Set.indicator_of_mem hμ, interval_indicator_probabilistic_independence_bounds_3, Pi.inf_apply, Pi.smul_apply, smul_eq_mul,
            Pi.one_apply, NNReal.coe_min, NNReal.coe_mul, mul_one, Real.coe_toNNReal _ hl.le]
          rcases le_total l (ρ * min_gap_nnreal η l μ) with hle | hle
          · rw [min_eq_left hle, max_eq_right (by linarith)]
            ring
          · rw [min_eq_right hle, max_eq_left (by linarith)]
            ring
        · have hψ : min_gap_nnreal η l μ = 0 := by
            by_contra kernel_nonzero
            exact hμ ((h.le_smul_product_mmf_pairing μ).2.1 (pos_iff_ne_zero.2 kernel_nonzero))
          simp [Set.indicator_of_notMem hμ, interval_indicator_probabilistic_independence_bounds_3, hψ]
    _ ≤ _ := h.max_truncated_integral_bound (ρ := ρ) (by exact_mod_cast hρ)
variable [W.IsDense] {D : dense_data_structure W} {G : divisibility_structure W j} {O : valuation_lift_structure D η l G} (h : valid_params_probabilistic_independence_bounds p η l)
  (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {c ϱ : ℝ≥0} {β β' : ℝ → ℝ≥0} {x x' : divisibility_structure W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
theorem lift_distance_formula (hx' : O.Lift ϱ β' x') {L} (hL : proper_analytic_action_data L) :
    dist (x L) (x' L) ^ 2 = ∫ μ, ((β μ : ℝ) - β' μ) ^ 2 ∂inverse_measure_on_Ico p := by
  rw [hx.dist_low_eq_up h hG hx' hL]
  exact digit_extraction_teichmuller_units.sq_dist_integral hx.is_orthogonal_to_span_generalized hx'.is_orthogonal_to_span_generalized hL h
theorem lift_construction_multilinear_form_constructions (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ holds_for_small_eta η l, β μ = 0) :
    O.Lift c ((fun _ => c) ⊓ β) (meet_ladder W c x) := by
  have hp : 3 ≤ p := by have := h.prime_bound_3; omega
  have hδ : measurable_bdd_above_on_Ico p ((fun _ => c) ⊓ β) := (measurable_bdd_above_on_Ico.const c).min hx.is_orthogonal_to_span_generalized.1
  have h0 : proper_analytic_action_data (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 : localization_at_prime_derivation_existence_localization p j)) := nonzero_implies_independent (teichmuller_nonzero 0)
  have hm := transformed_map_is_equiv hx.Z_is_equivalence.eqv c
  set Q := meet_ladder W c x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) with hQ
  set ξ := c • O.G' (single_finsupp_probabilistic_independence_bounds 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1) with hξ
  have multidim_character_sum : fin_sum_inclusion (O.G' (single_finsupp_probabilistic_independence_bounds 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) = 0 :=
    ((O.Z_property_of_G_prime h hG (teichmuller_nonzero 0)).is_orthogonal_to_span_generalized hδ).1 _ (by simp)
  have h_norm_sq_3 : p_adic_norm_formula ξ ^ 2 =
      c * c * (j * log_ratio_expr η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m := by
    rw [norm_sq_expansion, inner_smul_left_nnreal, multidim_character_sum, norm_smul_nnreal, mul_pow, G_prime_squared_equals_j_times_eta h hG, ← norm_sq_eq_sq_norm,
      O.Z.f_f_inner_product hδ hδ (by simp)]
    ring
  have up := approximation_bound_with_error D c (weighted_function_satisfies_condition hx.is_orthogonal_to_span_generalized) hp (ϱ := ϱ)
    (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ => by
      rw [piecewise_gamma_evaluation supp]
      split_ifs
      · by_cases hμ : μ ∈ holds_for_small_eta η l <;> simp [interval_indicator_probabilistic_independence_bounds_3, hμ]
      · exact hβ μ
      · exact zero_le) hx.Z_is_equivalence.eqv hx.Z_satisfies_relation on_multilinear_form_constructions
  rw [infimum_constant_gamma supp le, ← hQ, ← digit_weighted_with_piecewise_gamma, ← norm_sq_eq_sq_norm (digit_weighted_with_piecewise_gamma ..), bilinear_form_formula_probabilistic_independence_bounds_3 h hδ hδ h0,
    ← O.measure_m_equals_opaque_constant h hG, ← h_norm_sq_3] at up
  have lim := (on_multilinear_form_constructions (p := p) (j := j)).tendsto_convolution_limit hx.Z_is_equivalence.eqv c
  have mem : ∀ i, convolution_like_def c x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds (i + 1))) ∈ closure_approximable_set G 1 := fun i =>
    subset_closure ⟨_, g_map_two_point_identity h hG hx i.succ_ne_zero hc le⟩
  have cone := box_is_closed_and_compact h hG (1 : transfer_structure_congruence p j)
  have barycenter_ineq := fun N => (weighted_average_properties _ N).2.2.2 _ (cone.1.closed_convex_cone_implies_closed_convex_nonempty cone.2) fun i _ => mem i
  have h_in_closure_approx : Q ∈ closure_approximable_set G 1 := cone.2.mem_of_tendsto lim (.of_forall barycenter_ineq)
  have low : p_adic_norm_formula ξ ^ 2 ≤ fin_sum_inclusion (O.to_onnf_abbrev Q) ξ := by
    have lim' : Tendsto (fun N => O.to_onnf_abbrev (conjugate_tau (fun i => convolution_like_def c x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds (i + 1)))) N))
        atTop (𝓝 (O.to_onnf_abbrev Q)) := tendsto_iff_dist_tendsto_zero.2
      ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun N => (box_map_isometry_preserves_structure h hG O.T (barycenter_ineq N) h_in_closure_approx).1.symm)
    refine ge_of_tendsto' ((continuous_inner_product_identities_2.tendsto (O.to_onnf_abbrev Q, ξ)).comp
      (lim'.prodMk_nhds tendsto_const_nhds)) fun N => ?_
    rw [Function.comp_apply, valuation_lift_structure.to_onnf_abbrev, transform_commutes_with_sequence_map h hG O.T mem]
    refine le_trans ?_ ((weighted_average_properties _ N).1 ξ)
    rw [le_div_iff₀' (by positivity)]
    simpa using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ =>
      h_norm_sq_3.trans_le (indicator_energy_bound h hG hx i.succ_ne_zero le)
  have h_size_bound_9 : p_adic_norm_formula (O.to_onnf_abbrev Q) = p_adic_norm_formula Q := (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ _ _ Q 0).2
  have seq_E4_toM : O.to_onnf_abbrev Q = ξ := norm_equality_from_bound ((sq_le_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)).1
    (by rw [h_size_bound_9]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans up)) low
  have witt_congruence_pair_4 : witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0))) Q (digit_weighted_with_piecewise_gamma D η l j c ((fun _ => c) ⊓ β) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0))) := by
    rw [← h_size_bound_9, seq_E4_toM, add_le_iff_nonpos_right] at up
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm up (sq_nonneg _))
  have fiber_norm_scaling : ∀ L, proper_analytic_action_data L →
      witt_congruence_pair (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) (meet_ladder W c x L) (digit_weighted_with_piecewise_gamma D η l j c ((fun _ => c) ⊓ β) L) := by
    intro L hL
    obtain ⟨g, rfl⟩ := equiv_basis_exists h0 hL
    rw [← weighted_sum_is_equidistributed _ g _ h0, ← hm g _ h0, digit_weighted_with_piecewise_gamma, ← (weight_family_is_admissible (weighted_function_satisfies_condition hδ)).eqv g _ h0, witt_congruence_pair,
      triple_product_group_action_invariant]
    exact witt_congruence_pair_4
  have l_sq_le_g := O.lift_one_zero_up_succ h hG
  refine ⟨hδ, ⟨hm, fun L hL => ?_⟩, scaled_q_and_g_bound hx.Z_is_equivalence.eqv c, fun L hL => ?_, seq_E4_toM, fiber_norm_scaling⟩
  · simpa using ((fiber_norm_scaling L hL).distribution_concentration_property hL hp (weighted_function_satisfies_condition hδ)).1 0
  · obtain ⟨g, rfl⟩ := equiv_basis_exists h0 hL
    rw [← hm g _ h0, ← l_sq_le_g.Z_is_equivalence.eqv g _ h0, smul_preserves_distance]
    refine (box_map_isometry_preserves_structure h hG O.T h_in_closure_approx (subset_closure ⟨_, l_sq_le_g.lift_eval_on_single h hG 1 0⟩)).2.2.symm.trans ?_
    rw [← valuation_lift_structure.to_onnf_abbrev, seq_E4_toM, hermitian_trace_form_symmetric]
    exact (quadratic_form_scaling_identity_multilinear_form_constructions (O.G' (single_finsupp_probabilistic_independence_bounds 0)) _ c).trans (by rw [multidim_character_sum, G_prime_squared_equals_j_times_eta h hG, add_zero])
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
