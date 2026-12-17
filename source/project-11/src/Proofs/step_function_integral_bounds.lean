module

public import Proofs.mod_p_linear_independence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {η l : ℝ}

theorem step_function_evaluation_multilinear_form_constructions {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ shift_join η l, γ μ = 0) (ϱ : ℝ≥0) (i : ℕ) (μ : ℝ) :
    piecewise_gamma_weight η l j ϱ γ i μ = if i < j then ϱ * interval_indicator_probabilistic_independence_bounds_2 η l μ else if i = j then γ μ else 0 := by
  have off : γ * (1 - interval_indicator_probabilistic_independence_bounds_2 η l) = 0 := funext fun μ => by
    by_cases h : μ ∈ shift_join η l <;> simp [interval_indicator_probabilistic_independence_bounds_2, h, hγ]
  have on : γ * interval_indicator_probabilistic_independence_bounds_2 η l = γ := funext fun μ => by
    by_cases h : μ ∈ shift_join η l <;> simp [interval_indicator_probabilistic_independence_bounds_2, h, hγ]
  rw [piecewise_gamma_weight, off, on, ite_self, add_zero]
  rcases lt_trichotomy i j with h | h | h <;> simp [h, ne_of_lt, ne_of_gt, not_lt_of_gt]
theorem step_function_inf_constant {γ : ℝ → ℝ≥0} (hγ : ∀ μ ∉ shift_join η l, γ μ = 0) {c ϱ : ℝ≥0} (le : c ≤ ϱ) :
    (fun _ _ => c) ⊓ piecewise_gamma_weight η l j ϱ γ = piecewise_gamma_weight η l j c ((fun _ => c) ⊓ γ) := by
  funext i μ
  rw [Pi.inf_apply, Pi.inf_apply, step_function_evaluation_multilinear_form_constructions hγ, step_function_evaluation_multilinear_form_constructions fun μ hμ => by simp [hγ μ hμ]]
  by_cases h : μ ∈ shift_join η l <;> split_ifs <;> simp [interval_indicator_probabilistic_independence_bounds_2, h, le]
omit [Fact p.Prime] in
theorem integrable_gamma {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {γ : ℝ → ℝ≥0}
    (hγ : measurable_bdd_above_condition p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
theorem squared_integral_bound (h : sieve_parameter_conditions p η l) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    ∫ μ, ((((fun _ => l.toNNReal) ⊓ ρ • constant_1 η l) μ : ℝ) - (l.toNNReal • interval_indicator_probabilistic_independence_bounds_2 η l) μ) ^ 2 ∂inverse_density_measure p ≤ l ^ 2 / ρ := by
  refine le_trans (le_of_eq ?_) (h.truncated_loss_integral_bound_probabilistic_independence_bounds_2 (ρ := ρ) hρ)
  rw [← integral_indicator (s := shift_join η l) measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  have hl : (l.toNNReal : ℝ) = l := Real.coe_toNNReal l (by linarith [h.q_times_H1_times_exp_le_H1_pi])
  by_cases hμ : μ ∈ shift_join η l
  · simp only [interval_indicator_probabilistic_independence_bounds_2, Set.indicator_of_mem hμ, Pi.inf_apply, Pi.smul_apply, smul_eq_mul, NNReal.coe_min,
      NNReal.coe_mul, hl, Pi.one_apply, mul_one]
    rcases le_total l (ρ * constant_1 η l μ) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonpos.2 h), sub_self]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.2 h)]
      ring
  · have : constant_1 η l μ = 0 := nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.bounds_and_support μ).2.1 e))
    simp [interval_indicator_probabilistic_independence_bounds_2, hμ, this]

variable [W.IsDense] {D : dense_data_structure W} {G : modular_function_space W j} {O : valuation_lift_structure D η l G} (h : sieve_parameter_conditions p η l)
  (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {c ϱ : ℝ≥0} {β β' : ℝ → ℝ≥0} {x x' : modular_function_space W (j + 1)} (hx : O.Lift ϱ β x)
include h hG hx
theorem lift_distance_as_integral (hx' : O.Lift ϱ β' x') {L} (hL : uniform_random_variable L) :
    dist (x L) (x' L) ^ 2 = ∫ μ, ((β μ : ℝ) - β' μ) ^ 2 ∂inverse_density_measure p := by
  have int : ∀ {γ γ' : ℝ → ℝ≥0}, measurable_bdd_above_condition p γ → measurable_bdd_above_condition p γ' → Integrable (fun μ => (γ μ * γ' μ : ℝ)) (inverse_density_measure p) :=
    fun hγ hγ' => O.C_measure_equals h hG ▸ integrable_gamma O.Z.complement_Ico_measure_zero (hγ.mul hγ')
  have sq : ∀ μ, ((β μ : ℝ) - β' μ) ^ 2 = (β μ * β μ + β' μ * β' μ) - 2 * (β μ * β' μ) := fun μ => by ring
  simp only [sq]
  rw [dist_sq_formula_geodesic_square_embedding, ← inner_self_eq_norm_sq_normed_cone_structure_2, ← inner_self_eq_norm_sq_normed_cone_structure_2, hx.up_n_eq_low_iff h hG hx hL, hx'.up_n_eq_low_iff h hG hx' hL, hx.up_n_eq_low_iff h hG hx' hL,
    integral_sub ((int hx.invariant_extends_to_all_levels hx.invariant_extends_to_all_levels).fun_add (int hx'.invariant_extends_to_all_levels hx'.invariant_extends_to_all_levels)) ((int hx.invariant_extends_to_all_levels hx'.invariant_extends_to_all_levels).const_mul 2),
    integral_add (int hx.invariant_extends_to_all_levels hx.invariant_extends_to_all_levels) (int hx'.invariant_extends_to_all_levels hx'.invariant_extends_to_all_levels), integral_const_mul]
  ring

theorem lift_construction_with_truncation (hc : c ≠ 0) (le : c ≤ ϱ) (hβ : ∀ μ, β μ ≤ ϱ) (supp : ∀ μ ∉ shift_join η l, β μ = 0) :
    O.Lift c ((fun _ => c) ⊓ β) (closed_under W c x) := by
  have hp : 3 ≤ p := le_trans (by norm_num) h.prime_bound
  have hδ : measurable_bdd_above_condition p ((fun _ => c) ⊓ β) := (measurable_bdd_above_condition.const c).min hx.invariant_extends_to_all_levels.1
  have hL : uniform_random_variable (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p j)) := nonzero_a_gives_independent (nonzero_on_basis 0)
  have eqv := is_equivariant hx.Z_equiv.eqv c
  set Q := closed_under W c x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) with hQ
  set index_map_x := c • O.G' (single_finsupp_probabilistic_independence_bounds 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1) with neg_varpi_le_xi
  have greedy_orthogonal_outside : inner_product_form (O.G' (single_finsupp_probabilistic_independence_bounds 0)) (O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) = 0 :=
    ((O.nonzero_elem_has_nonzero_measure h hG (nonzero_on_basis 0)).invariant_extends_to_all_levels hδ).1 _ (by simp)
  have h_norm_sq_3 : norm_from_origin index_map_x ^ 2 =
      c * c * (j * eval_option_pl_u η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m := by
    rw [norm_add_sq_x, bregman_smul_left, greedy_orthogonal_outside, norm_smul_normed_cone_structure, mul_pow, square_of_G_prime h hG, ← inner_self_eq_norm_sq_normed_cone_structure_2, O.Z.f_f_invariant_under_relation hδ hδ (by simp)]
    ring
  have up := digit_value D c (trunc_preserves_property_p hx.invariant_extends_to_all_levels) hp (ϱ := ϱ) (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
    (fun i μ => by
      rw [step_function_evaluation_multilinear_form_constructions supp]
      by_cases hμ : μ ∈ shift_join η l <;> split_ifs <;> simp [interval_indicator_probabilistic_independence_bounds_2, hμ, hβ]) hx.Z_equiv.eqv hx.of_target on_multilinear_form_constructions
  rw [step_function_inf_constant supp le, ← hQ, ← sup_value, ← inner_self_eq_norm_sq_normed_cone_structure_2 (sup_value ..), bilinear_form_formula_probabilistic_independence_bounds_2 h hδ hδ hL, ← O.C_measure_equals h hG, ← h_norm_sq_3] at up
  have lim := (on_multilinear_form_constructions (p := p) (j := j)).smoothed_sequence_convergence hx.Z_equiv.eqv c
  have mem : ∀ i, convolution_smoothing c x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds (i + 1))) ∈ closure_approximable_set G 1 := fun i =>
    subset_closure ⟨_, group_action_one_two_finsupp h hG hx i.succ_ne_zero hc le⟩
  have cone := range_is_closed_set h hG (1 : transfer_structure_congruence p j)
  have barycenter_ineq := fun N => (barycenter_inequalities _ N).2.2.2 _ (cone.1.cone_is_star_convex cone.2) fun i _ => mem i
  have h_in_closure_approx : Q ∈ closure_approximable_set G 1 := cone.2.mem_of_tendsto lim (.of_forall barycenter_ineq)
  have low : norm_from_origin index_map_x ^ 2 ≤ inner_product_form (O.full_step_window_sub Q) index_map_x := by
    have lim' : Tendsto (fun N => O.full_step_window_sub (map_stab (fun i => convolution_smoothing c x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds (i + 1)))) N)) atTop
        (𝓝 (O.full_step_window_sub Q)) := tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 lim).congr fun N =>
          (map_preserves_dist_and_structure h hG O.T (barycenter_ineq N) h_in_closure_approx).1.symm)
    refine ge_of_tendsto' ((inner_continuous_normed_cone_structure_2.tendsto (O.full_step_window_sub Q, index_map_x)).comp (lim'.prodMk_nhds tendsto_const_nhds))
      fun N => ?_
    rw [Function.comp_apply, valuation_lift_structure.full_step_window_sub, map_commutes_with_partial_sum_probabilistic_independence_bounds h hG O.T mem]
    refine le_trans ?_ ((barycenter_inequalities _ N).1 index_map_x)
    rw [le_div_iff₀' (by positivity)]
    simpa using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ =>
      h_norm_sq_3.trans_le (quadratic_integral_bound h hG hx i.succ_ne_zero le)
  have h_norm_preserved : norm_from_origin (O.full_step_window_sub Q) = norm_from_origin Q := (step_function_structure_entropy_decomposition_determinant.f_preserves_dist_and _ _ _ Q 0).2
  have full_step_window_sub : O.full_step_window_sub Q = index_map_x := norm_eq_of_inequality
    ((sq_le_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 (by rw [h_norm_preserved]; exact (le_add_of_nonneg_right (sq_nonneg _)).trans up))
    low
  have dist_bound_exact : witt_congruence_pair (taylor_expand_map W (j + 1) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0))) Q (sup_value D η l j c ((fun _ => c) ⊓ β) (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0))) := by
    rw [← h_norm_preserved, full_step_window_sub, add_le_iff_nonpos_right] at up
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm up (sq_nonneg _))
  have of_target : ∀ L, uniform_random_variable L → witt_congruence_pair (taylor_expand_map W (j + 1) L) (closed_under W c x L) (sup_value D η l j c ((fun _ => c) ⊓ β) L) := by
    intro L hL'
    obtain ⟨g, rfl⟩ := exists_equiv_of_measurable hL hL'
    rw [← base_is_equidistributed _ g _ hL, ← eqv g _ hL, sup_value, ← (weighted_measure_well_defined (trunc_preserves_property_p hδ)).eqv g _ hL, witt_congruence_pair, invariant_under_group_action_multilinear_form_constructions]
    exact dist_bound_exact
  have l_sq_le_g := O.lift_one_zero_succ h hG
  refine ⟨hδ, ⟨eqv, fun L hL' => ?_⟩, leq_linear_bound hx.Z_equiv.eqv c, fun L hL' => ?_, full_step_window_sub, of_target⟩
  · simpa using ((of_target L hL').zmod_digit_extraction hL' hp (trunc_preserves_property_p hδ)).1 0
  · obtain ⟨g, rfl⟩ := exists_equiv_of_measurable hL hL'
    rw [← eqv g _ hL, ← l_sq_le_g.Z_equiv.eqv g _ hL, smul_invariant_pairing]
    refine (map_preserves_dist_and_structure h hG O.T h_in_closure_approx (subset_closure ⟨_, l_sq_le_g.lift_finsupp_single h hG 1 0⟩)).2.2.symm.trans ?_
    rw [← valuation_lift_structure.full_step_window_sub, full_step_window_sub, dist_symm_normed_cone_structure]
    exact (dist_scaled_addition (O.G' (single_finsupp_probabilistic_independence_bounds 0)) _ c).trans (by rw [greedy_orthogonal_outside, square_of_G_prime h hG, add_zero])

end entropy_decomposition_determinant.probabilistic_independence_bounds.sc_butterfly_convolution
