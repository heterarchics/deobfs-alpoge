module
public import Proofs.exceptional_set_morphism
import all Proofs.orthogonality_sum_bounds
import all Proofs.gamma_convex_lift_bounds

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.teichmuller_lift_aggregation
open normed_smul_metric_space katet_metric_space probabilistic_independence_bounds sc_teichmuller_lift
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : modular_function_space W j} [W.IsDense]
  {O : valuation_lift_structure D η l G} (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {c : ℝ≥0} {γ : ℝ → ℝ≥0} {q : modular_function_space W (j + 1)}

abbrev teichmuller_lift_zero_teichmuller_lift_aggregation (p j : ℕ) : product_finite_type → ZMod (p ^ (j + 1)) := lift_to_zmod_p_pow (step_update (1 : transfer_structure_congruence p j) 0)
abbrev mv_polynomial_split_var_equiv (p j : ℕ) : product_finite_type → ZMod (p ^ (j + 1)) := lift_to_zmod_p_pow (step_update (1 : transfer_structure_congruence p j) 1)

theorem lift_at_zero_point_returns_X (X Y : product_finite_type → ZMod (p ^ (j + 1))) : one_point_linear_combination X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  simp [one_point_linear_combination]
theorem lift_at_one_point_returns_sum (X Y : product_finite_type → ZMod (p ^ (j + 1))) :
    one_point_linear_combination X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  simp [one_point_linear_combination, ZMod.val_one]
theorem lift_of_zero_point_eq_teichmuller_zero : lifted_point_value j ((0 : ZMod p) : OnePoint (ZMod p)) = reduce_mod_p_probabilistic_independence_bounds_2 (step_update (1 : transfer_structure_congruence p j) 0) := by simp [lifted_point_value, sc_teichmuller_lift.lifted_element_from_pair, one_point_linear_evaluation]

include h hG
theorem lift_property_under_lift_condition (hq : O.Lift c γ q) {s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (hs : s ∉ three_point_finset p ∨ ∃ t, onepoint_embedding_zmodp_to_k p t = s) :
    let z := one_point_case_split_module_map_teichmuller (q (teichmuller_lift_zero_teichmuller_lift_aggregation p j)) (q (fun ω => teichmuller_lift_zero_teichmuller_lift_aggregation p j ω + mv_polynomial_split_var_equiv p j ω) ⊞₂ c • G.up (j + 1) (mv_polynomial_split_var_equiv p j)) (q (mv_polynomial_split_var_equiv p j))
    limit_of_frobenius_twists p (three_point_finset p) z s ∈ closure_approximable_set G 1 ∧ O.full_step_window_sub (limit_of_frobenius_twists p (three_point_finset p) z s) = t_n_f_definition O γ s ⊞₂ (c + c) • V' O 1 := by
  have mid := lift_cocycle_at_infinity h hG hq (g := 1) rfl (1 : ZMod p)
  rw [map_to_w_mf, approximation_step_frobenius_approximation_convergence, lift_at_one_point_returns_sum] at mid
  exact to_multilinear_map h hG hq.invariant_extends_to_all_levels rfl (lift_of_zero_point_eq_teichmuller_zero (p := p) ▸ lift_implies_good_condition h hG hq 1) mid (lift_cocycle_evaluation h hG hq 1) (add_zero _)
    (by rw [zero_add]) hs

theorem lift_property_second_variant (hq : O.Lift c γ q) {s : OnePoint (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (hs : s ∉ three_point_finset p ∨ ∃ t, onepoint_embedding_zmodp_to_k p t = s) :
    let z := one_point_case_split_module_map_teichmuller (q (teichmuller_lift_zero_teichmuller_lift_aggregation p j) ⊞₂ c • G.up (j + 1) (mv_polynomial_split_var_equiv p j)) (q fun ω => teichmuller_lift_zero_teichmuller_lift_aggregation p j ω + mv_polynomial_split_var_equiv p j ω) (q (mv_polynomial_split_var_equiv p j))
    limit_of_frobenius_twists p (three_point_finset p) z s ∈ closure_approximable_set G 1 ∧ O.full_step_window_sub (limit_of_frobenius_twists p (three_point_finset p) z s) = t_n_f_definition O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, f⟩ := exists_related_frame (1 : transfer_structure_congruence p j) (1 : ZMod p)
  have mid := lift_cocycle_at_infinity h hG hq (g := g) f.span (0 : ZMod p)
  have fst := lift_implies_good_condition h hG hq g
  have snd := lift_cocycle_evaluation h hG hq g
  rw [map_to_w_mf, approximation_step_frobenius_approximation_convergence, lift_at_zero_point_returns_X] at mid
  rw [f.line, f.reduce_mod_p_eq_eval, lift_at_one_point_returns_sum] at fst
  rw [f.lift_swap_eq, f.h_cross_relation] at snd
  exact to_multilinear_map h hG hq.invariant_extends_to_all_levels f.span mid fst snd (add_zero _) (by rw [add_zero]) hs

theorem lift_c_gamma_q_construction (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (teichmuller_lift_zero_teichmuller_lift_aggregation p j) ⊞₂ q (mv_polynomial_split_var_equiv p j)) ⊞₂ map_to_w_mf q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ closure_approximable_set G 1 ∧
      O.full_step_window_sub u = O.Z.F (γ + γ) (lifted_point_value j s) ⊞₂ O.Z.F γ (lifted_point_value j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  have flat : map_to_w_mf q q 1 (s : OnePoint (ZMod p)) = q (teichmuller_lift_zero_teichmuller_lift_aggregation p j) ⊞₂ q (mv_polynomial_split_var_equiv p j) := by
    simpa only [nsmul_eq_mul, map_to_w_mf, approximation_step_frobenius_approximation_convergence, one_point_linear_combination, one_point_swap_projection] using
      (hq.mono h hG hq le_rfl fun _ _ => le_rfl).approx_nsmul hq.Z_equiv.eqv hq.Z_equiv.eqv s.val (zmod_pair_indep 1)
  obtain ⟨mem, full_step_window_sub⟩ := lift_decomposition_two_cocycles h hG hq hq 1 (s : OnePoint (ZMod p))
  obtain ⟨mem', full_step_window_eq⟩ := lift_decomposition_single_cocycle h hG hq 1 (s : OnePoint (ZMod p))
  have ind := linear_independent_pair_under_transform (finite_product_ghost_components (1 : transfer_structure_congruence p j)) (s : OnePoint (ZMod p))
  have d₀ := ind.ne_zero 0
  have d₁ := ind.ne_zero 1
  have F₀ := O.g_maps_to_scaled_zf_gamma_d h hG 1 hq.invariant_extends_to_all_levels d₀
  have filtration_yields_object := (orthogonal_decomposition_properties_probabilistic_independence_bounds (range_B_F_submodule O.Z d₀) (range_B_F_submodule O.Z d₁)
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact O.Z.pairing_f_f_orthogonal ha hb ind)
    ⟨γ, hq.invariant_extends_to_all_levels, rfl⟩ ⟨γ, hq.invariant_extends_to_all_levels, rfl⟩ ⟨γ, hq.invariant_extends_to_all_levels, rfl⟩ (range_B_F_submodule O.Z d₁).zero).2.2
  have prod := (O.closure_under_linear_combination h hG ((O.set_of_g_maps_is_nonempty h hG 1).box _ F₀ _ (O.g_maps_to_scaled_zf_gamma_d h hG 1 hq.invariant_extends_to_all_levels d₁)) F₀ c c c c).2
  rw [infop_zero_right, infop_zero_right, ← O.Z.indicator_add_union hq.invariant_extends_to_all_levels hq.invariant_extends_to_all_levels d₀] at filtration_yields_object
  rw [← smul_sup_x, midpoint_smul_add] at prod
  rw [← flat]
  refine ⟨eventually_approximation_probabilistic_independence_bounds.closure_subset_range (mem.box h hG mem'), ?_⟩
  rw [O.map_respects_addition h hG (eventually_approximation_probabilistic_independence_bounds.closure_subset_range mem) (eventually_approximation_probabilistic_independence_bounds.closure_subset_range mem'), full_step_window_sub, full_step_window_eq, add2_comm _ (c • V' O 1), add2_comm _ (c • V' O 1)]
  exact prod.trans ((add2_comm _ _).trans (congrArg (· ⊞₂ _) filtration_yields_object))

theorem map_lipschitz_bound (s : ZMod p) :
    let γ := (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_2 η l
    dist (finset_sum_zf O γ 1 (exceptional_set_three_points p) s) (O.Z.F (γ + γ) (lifted_point_value j s) ⊞₂ O.Z.F γ (lifted_point_value j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * eval_option_pl_u η := by
  intro γ
  have hγ : measurable_bdd_above_condition p γ := (satisfies_probabilistic_independence_bounds_3 η l).smul _
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * interval_indicator_probabilistic_independence_bounds_2 η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (lo_positive_row_ops_weighted_comb h).le]
  have three : 2 * Real.exp (eval_option_pl_u η) ≤ (exceptional_set_three_points p).card * ((1 : ℝ≥0) : ℝ) := by
    rw [exceptional_set_cardinality_three]
    push_cast
    linarith [h.le_eta.2.2, h.eta_lt_quarter]
  have invariant_extends_to_all_levels := gamma_pointwise_bounds h le_rfl three eγ
  have ind := linear_independent_pair_under_transform (finite_product_ghost_components (1 : transfer_structure_congruence p j)) (s : OnePoint (ZMod p))
  have on := scaled_gamma_satisfies_condition hγ (exceptional_set_three_points p).card
  have off := gamma_indicator_satisfies_condition hγ
  have size : 0 ≤ η * l := mul_nonneg h.eta_pos.le (by linarith [h.q_times_H1_times_exp_le_H1_pi])
  have kronecker_delta_index : 0 ≤ eval_option_pl_u η := by linarith [h.le_eta.1, h.eta_pos]
  have of_target : ∀ μ, |(μ - lo η l) * interval_indicator_probabilistic_independence_bounds_2 η l μ| ≤ η * l * interval_indicator_probabilistic_independence_bounds_2 η l μ := fun μ => by
    by_cases hw : μ ∈ shift_join η l
    · rw [interval_indicator_equals_one_on_shifted_submodule hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (sub_nonneg.2 hw.1.le)]
      have := hw.2
      rw [hi_embedding] at this
      rw [lo]
      linarith
    · simp [density_vanishes_outside_support hw]
  have b₀ := dist_bound_via_meet O.Z (O.C_measure_equals h hG) h (ind.ne_zero 0) on (hγ.add hγ) size fun μ _ => by
    refine (of_target μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    rw [(invariant_extends_to_all_levels μ).2.1, Pi.add_apply, NNReal.coe_add, eγ, exceptional_set_cardinality_three]
    push_cast
    ring
  have b₁ := dist_bound_via_meet O.Z (O.C_measure_equals h hG) h (ind.ne_zero 1) off hγ size fun μ _ => by
    refine (of_target μ).trans_eq' (congrArg _ ?_)
    rw [(invariant_extends_to_all_levels μ).2.2, eγ]
    push_cast
    ring
  rw [filtration_decomposition_formula hγ 1 _ (fun μ _ => (invariant_extends_to_all_levels μ).1)]
  refine (dist_B_F_product_orthogonal O.Z ind on off (hγ.add hγ) hγ).trans_le
    ((add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt kronecker_delta_index]
  ring

theorem lift_nnreal_smul_construction (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_2 η l) q) (s : ZMod p) :
    let y : modular_function_space W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (limit_of_frobenius_twists p (three_point_finset p) (one_point_case_split_module_map_teichmuller (q (teichmuller_lift_zero_teichmuller_lift_aggregation p j)) (q (fun ω => teichmuller_lift_zero_teichmuller_lift_aggregation p j ω + mv_polynomial_split_var_equiv p j ω) ⊞₂ y (mv_polynomial_split_var_equiv p j)) (q (mv_polynomial_split_var_equiv p j)))
      (onepoint_embedding_zmodp_to_k p s)) ((q (teichmuller_lift_zero_teichmuller_lift_aggregation p j) ⊞₂ q (mv_polynomial_split_var_equiv p j)) ⊞₂ map_to_w_mf q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * eval_option_pl_u η := by
  obtain ⟨mem, full_step_window_sub⟩ := lift_property_under_lift_condition h hG hq (.inr ⟨(s : OnePoint (ZMod p)), rfl⟩)
  obtain ⟨mem', full_step_window_eq⟩ := lift_c_gamma_q_construction h hG hq s
  have T := computable_binary_composition_computable_function_closure_5 O h hG 1
  intro y
  rw [← O.map_preserves_distance_spectral_lift_constructions h hG mem mem', full_step_window_sub, full_step_window_eq, t_n_f_at_one_point, T.shift_isometry (finset_sum_zf_in_target h hG hq.invariant_extends_to_all_levels 1 _ _)
    (T.common_orthogonal_add (condition_holds_for_zf O h hG 1 (hq.invariant_extends_to_all_levels.add hq.invariant_extends_to_all_levels) (lifted_element_nonzero _ _)) (condition_holds_for_zf O h hG 1 hq.invariant_extends_to_all_levels (lifted_element_nonzero _ _)))]
  exact map_lipschitz_bound h hG s

end entropy_decomposition_determinant.module_map_teichmuller.teichmuller_lift_aggregation
