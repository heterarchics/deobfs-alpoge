module

public import Proofs.probabilistic_independence_lift
public import Proofs.integral_distance_decomposition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : reduction_structure_residue_map_module_structure W j}

namespace digit_extraction_teichmuller_units
variable [W.IsDense] {ϱ bound_3 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_condition p γ) (hγ' : measurable_bdd_above_condition p γ')
  {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : proper_analytic_action_data L)
include hγ hL
theorem smul_second_arg (c : ℝ≥0) : bound_sum_involving_T6 D η l j (c * ϱ) (c • γ) L = c • bound_sum_involving_T6 D η l j ϱ γ L := by
  have invariant_extends_to_all_levels := trunc_preserves_property_p (η := η) (l := l) (j := j) (ϱ := ϱ) hγ
  rw [bound_sum_involving_T6, bound_sum_involving_T6, ← (weighted_measure_linearity invariant_extends_to_all_levels invariant_extends_to_all_levels c hL).2.1]
  congr 1
  funext i μ
  simp only [piecewise_gamma_weight, Pi.smul_apply, Pi.add_apply]
  split_ifs <;> simp [mul_add, mul_assoc]
include hγ'
theorem mvpoly_add_total_degree_bound : bound_sum_involving_T6 D η l j (ϱ + bound_3) (γ + γ') L = bound_sum_involving_T6 D η l j ϱ γ L ⊞₂ bound_sum_involving_T6 D η l j bound_3 γ' L := by
  rw [bound_sum_involving_T6, bound_sum_involving_T6, bound_sum_involving_T6, ← (weighted_measure_linearity (trunc_preserves_property_p hγ) (trunc_preserves_property_p hγ') 0 hL).1]
  congr 1
  funext i μ
  simp only [piecewise_gamma_weight, Pi.add_apply]
  split_ifs <;> simp <;> ring
theorem dist_sq_integral (h : sieve_parameter_conditions p η l) :
    dist (bound_sum_involving_T6 D η l j ϱ γ L) (bound_sum_involving_T6 D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂inverse_density_measure p := by
  have m := D.measure_properties_quadratic_form_energy_orthogonality_2
  rw [D.D_measure_eq_canonical (by have := h.prime_bound; omega)] at m
  have := m.1
  rw [hγ.integral_difference_squared m.2.1 hγ', dist_sq_formula_geodesic_square_embedding, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq, bilinear_form_formula_probabilistic_independence_bounds_2 h hγ hγ hL, bilinear_form_formula_probabilistic_independence_bounds_2 h hγ' hγ' hL,
    bilinear_form_formula_probabilistic_independence_bounds_2 h hγ hγ' hL]
  ring
end digit_extraction_teichmuller_units

private theorem integral_sq_eq_zero_ae {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 :=
  integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])

section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem tendsto_of_dist_sq_tendsto_zero_probabilistic_independence_bounds_2 {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [← hx] using hr.sqrt
variable [normed_smul_metric_space X]
private theorem inner_product_tendsto (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => inner_product_def (x n) b) atTop (𝓝 (inner_product_def a b)) := by
  simpa only [Function.comp_def] using (inner_continuous_normed_cone_structure_2.tendsto (a, b)).comp (hx.prodMk_nhds tendsto_const_nhds)
private theorem box2_op_continuous [katet_metric_space X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  simpa only [Function.comp_def] using (infop_continuous.tendsto (a, b)).comp (hx.prodMk_nhds hy)
private theorem relation_closed_under_limits_truncated_gauge_approximation_2 {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, witt_congruence_pair Ξ (x n) (y n)) : witt_congruence_pair Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n => dist (x n) a + dist (y n) b) ?_ fun n => ?_)
    (seminorm_nonneg_probabilistic_independence_bounds _ _ _)
  · simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)
  · have h₁ := seminorm_triangle_inequality_probabilistic_independence_bounds Ξ a (x n) b
    have h₂ := seminorm_triangle_inequality_probabilistic_independence_bounds Ξ (x n) (y n) b
    rw [h n] at h₂
    linarith [seminorm_le_dist Ξ a (x n), seminorm_le_dist Ξ (y n) b, dist_comm a (x n)]
end Limits

namespace valuation_lift_structure
open scaled_grid_lattice hiding smul_second_arg
open digit_extraction_teichmuller_units
variable [W.IsDense] (O : valuation_lift_structure D η l G) (h : sieve_parameter_conditions p η l) (hG : good_basis_data D η l j G)
include h hG
theorem lift_one_zero_succ : O.Lift 1 0 (G.up (j + 1)) where
  invariant_extends_to_all_levels := measurable_bdd_above_condition.const 0
  Z_equiv := (hG.G_up_n_properties h j.le_succ).1
  le := by simpa using (hG.G_up_n_properties h j.le_succ).2.2.1
  inner_prod_lift L hL := by simpa using up_self_pairing_formula h hG hL
  subring_of_pairs := by rw [O.Z.B_F_zero (by simp), one_smul, infop_zero_right]
  of_target L hL := (hG.W_truncation_structural_identities h hL).2
theorem lift_one_one_map : O.Lift 1 1 (lift_one_plus G) where
  invariant_extends_to_all_levels := measurable_bdd_above_condition.const 1
  Z_equiv := hG.lifted_G_satisfies_condition h
  le := by simpa using hG.lifted_G_le_W h
  inner_prod_lift L hL := by simpa using (hG.lifted_G_and_up_inner_products h hL).1
  subring_of_pairs := by rw [O.decomposition_of_mapped_elem h hG (nonzero_on_basis 0), single_image, one_smul]
  of_target L hL := (hG.W_truncation_structural_identities h hL).1
variable {O} {ϱ bound_3 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : reduction_structure_residue_map_module_structure W (j + 1)}
theorem Lift.lift_eval_nonzero (hq : O.Lift ϱ γ q) {a : localization_at_prime_derivation_existence_localization p j} (ha : reduce_mod_p_probabilistic_independence_bounds_2 a ≠ 0) :
    O.subring_of_pairs (q (lift_to_zmod_p_pow a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_2 a) := by
  obtain ⟨g, rfl⟩ := exists_endo_eval_zero_eq ha
  have move : ∀ {x : reduction_structure_residue_map_module_structure W (j + 1)}, Eqv x → O.T.b.to_module_map g (O.subring_of_pairs (x (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)))) = O.subring_of_pairs (x (lift_to_zmod_p_pow (adjugate_matrix_from_b g 0))) :=
    fun hx => by rw [O.T.action_commutes_with_limit, module_action_eq_smul, hx.smul_action_eq g (nonzero_on_basis 0)]
  rw [← move hq.Z_equiv.eqv, hq.subring_of_pairs, ← O.action_step_commute h hG hq.invariant_extends_to_all_levels g (nonzero_on_basis 0), single_image, G',  G',
    ← move (O.lift_one_zero_succ h hG).Z_equiv.eqv, group_action_on_matroid.to_module_map, isometry_preserves_addition_matroid_filtration_valuation, isometry_preserves_smul_matroid_filtration_valuation]
  rfl
theorem Lift.lift_finsupp_single (hq : O.Lift ϱ γ q) (g : transfer_structure_congruence p j) (i : ℕ) : eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single i ϱ) (q (lift_to_zmod_p_pow (adjugate_matrix_from_b g i))) :=
  single_index_box_relation h hG g i hq.Z_equiv.eqv hq.le hq.inner_prod_lift
theorem Lift.up_n_eq_low_iff (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_3 γ' q') {L} (hL : proper_analytic_action_data L) :
    inner_product_def (q L) (q' L) = ϱ * bound_3 * (j * eval_option_pl_u η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂inverse_density_measure p := by
  have d := eval_coeff_nonzero (1 : transfer_structure_congruence p j) 0
  rw [hq.Z_equiv.eqv.up_n_eq_low_iff hq'.Z_equiv.eqv (nonzero_a_gives_independent d) hL, ← O.map_preserves_pairing_spectral_lift_constructions h hG (hq.lift_finsupp_single h hG 1 0).mem_2 (hq'.lift_finsupp_single h hG 1 0).mem_2,
    hq.lift_eval_nonzero h hG d, hq'.lift_eval_nonzero h hG d,
    (O.bilinear_form_and_additivity_of_scaled_elements h hG (O.g_maps_to_scaled_zf_gamma_d h hG 1 hq.invariant_extends_to_all_levels d) (O.g_maps_to_scaled_zf_gamma_d h hG 1 hq'.invariant_extends_to_all_levels d) _ _).1,
    O.Z.f_f_invariant_under_relation hq.invariant_extends_to_all_levels hq'.invariant_extends_to_all_levels d, O.ad_equiv_t_scalar_action h hG]
theorem Lift.lift_dist_eq_dist (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : proper_analytic_action_data L) :
    dist (q L) (q' L) = dist (bound_sum_involving_T6 D η l j ϱ γ L) (bound_sum_involving_T6 D η l j ϱ γ' L) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_formula_geodesic_square_embedding, dist_sq_formula_geodesic_square_embedding, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq,
    hq.up_n_eq_low_iff h hG hq hL, hq'.up_n_eq_low_iff h hG hq' hL, hq.up_n_eq_low_iff h hG hq' hL, bilinear_form_formula_probabilistic_independence_bounds_2 h hq.invariant_extends_to_all_levels hq.invariant_extends_to_all_levels hL,
    bilinear_form_formula_probabilistic_independence_bounds_2 h hq'.invariant_extends_to_all_levels hq'.invariant_extends_to_all_levels hL, bilinear_form_formula_probabilistic_independence_bounds_2 h hq.invariant_extends_to_all_levels hq'.invariant_extends_to_all_levels hL]
theorem Lift.unique_2 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[inverse_density_measure p] γ') {L} (hL : proper_analytic_action_data L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.lift_dist_eq_dist h hG hq' hL, ← sq_eq_zero_iff, dist_sq_integral hq.invariant_extends_to_all_levels hq'.invariant_extends_to_all_levels hL h,
    integral_sq_eq_zero_ae e]
theorem Lift.mem_and_inv_mem_implies_reduction_nonzero (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : proper_analytic_action_data L) :
    q (fun ω => β * L ω) = q L := by
  have eqv : Eqv fun E : product_finite_type → ZMod (p ^ (j + 1)) => q (β.mulLeft ∘ E) := hq.Z_equiv.eqv.comp (equiv_preserves_independence_probabilistic_independence_bounds _)
  have d := eval_coeff_nonzero (1 : transfer_structure_congruence p j) 0
  obtain ⟨σ, rfl⟩ := (nonzero_a_gives_independent d).conj hL
  refine (eqv σ _ (nonzero_a_gives_independent d)).symm.trans (.trans (congrArg (σ • ·) ?_) (hq.Z_equiv.eqv σ _ (nonzero_a_gives_independent d)))
  have hβ : zmod_digit_extraction p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := (is_unit_iff_digit_zero_ne_zero _).1 β.isUnit
  have d' : reduce_mod_p_probabilistic_independence_bounds_2 ((β : ZMod (p ^ (j + 1))) • adjugate_matrix_from_b (1 : transfer_structure_congruence p j) 0) ≠ 0 := by
    rw [coeff_smul_compat]
    exact smul_ne_zero hβ d
  obtain ⟨g, hg⟩ := exists_endo_eval_zero_eq d'
  have form : lift_to_zmod_p_pow (adjugate_matrix_from_b g 0) = β.mulLeft ∘ lift_to_zmod_p_pow (adjugate_matrix_from_b 1 0) := by rw [hg]; exact vandermonde_smul_C _ _ _
  have theta : V_sum W even_embedding g (Finsupp.single 0 (ϱ : ℝ)) = V_sum W even_embedding (1 : transfer_structure_congruence p j) (Finsupp.single 0 (ϱ : ℝ)) := by
    rw [single_zero_zmod_telemetry_and_teichmuller_units_2, single_zero_zmod_telemetry_and_teichmuller_units_2, form]
    exact congrArg _ (invariant_under_mutual_refinement (fun _ _ e => congrArg β.mulLeft e) fun _ _ e => β.mulLeft.injective e)
  have unit : O.G' (adjugate_matrix_from_b g 0) = O.G' (adjugate_matrix_from_b 1 0) := by
    rw [G', form]
    exact congrArg O.subring_of_pairs ((hG.G_up_n_properties h j.le_succ).2.2.2.1 β _ (nonzero_a_gives_independent d))
  beta_reduce
  rw [← form]
  refine O.map_injective_spectral_lift_constructions h hG ((hq.lift_finsupp_single h hG g 0).congr h hG theta).mem_2 (hq.lift_finsupp_single h hG 1 0).mem_2 ?_
  rw [hq.lift_eval_nonzero h hG (eval_coeff_nonzero g 0), hq.lift_eval_nonzero h hG d, unit, hg, coeff_smul_compat, O.Z.F_zmod_smul_invariant hq.invariant_extends_to_all_levels hβ]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E where
  invariant_extends_to_all_levels := hq.invariant_extends_to_all_levels.smul c
  Z_equiv := ⟨hq.Z_equiv.eqv.smul c, fun E hE => (hq.Z_equiv.phi_satisfies_property E hE).smul c⟩
  le := by simpa only [mul_smul] using hq.le.smul c
  inner_prod_lift L hL := by rw [bregman_smul_left, hq.inner_prod_lift L hL, NNReal.coe_mul, mul_assoc]
  subring_of_pairs := by rw [O.limit_map_preserves_smul, hq.subring_of_pairs, smul_sup_2, mul_smul, O.Z.F_nnreal_smul hq.invariant_extends_to_all_levels c (by simp)]
  of_target L hL := by rw [smul_second_arg hq.invariant_extends_to_all_levels hL, witt_congruence_pair, seminorm_homogeneous, hq.of_target L hL, mul_zero]
private theorem Lift.lift_box_private_bound (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_3 γ' q') {L} (hL : proper_analytic_action_data L) :
    witt_congruence_pair (taylor_expand_map W (j + 1) L) (q L ⊞₂ q' L) (bound_sum_involving_T6 D η l j (ϱ + bound_3) (γ + γ') L) := by
  obtain ⟨B, hB⟩ := hL.indep_exists_basis
  obtain ⟨H_dominates_image, -, -, eval_with_bound, -⟩ := base_and_box_sum_properties (D := D) hL hB
  rw [mvpoly_add_total_degree_bound hq.invariant_extends_to_all_levels hq'.invariant_extends_to_all_levels hL]
  exact (approximate_congruence_biconditional H_dominates_image (eval_with_bound _ (trunc_preserves_property_p hq.invariant_extends_to_all_levels)) (eval_with_bound _ (trunc_preserves_property_p hq'.invariant_extends_to_all_levels)) (hq.of_target L hL)
    (hq'.of_target L hL)).2 (by rw [hq.up_n_eq_low_iff h hG hq' hL, ← bound_sum_involving_T6, ← bound_sum_involving_T6, bilinear_form_formula_probabilistic_independence_bounds_2 h hq.invariant_extends_to_all_levels hq'.invariant_extends_to_all_levels hL])
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_3 γ' q') : O.Lift (ϱ + bound_3) (γ + γ') fun E => q E ⊞₂ q' E := by
  have invariant_extends_to_all_levels := hq.invariant_extends_to_all_levels.add hq'.invariant_extends_to_all_levels
  have eqv := hq.Z_equiv.eqv.box hq'.Z_equiv.eqv
  have phi_satisfies_property : ∀ L, proper_analytic_action_data L → is_nonpositive_on_special_set (q L ⊞₂ q' L) := fun L hL => by
    simpa using (witt_congruence_pair.zmod_digit_extraction hL (by have := h.prime_bound; omega) (trunc_preserves_property_p invariant_extends_to_all_levels) (hq.lift_box_private_bound h hG hq' hL)).1 0
  have d := eval_coeff_nonzero (1 : transfer_structure_congruence p j) 0
  have subring_of_pairs : O.subring_of_pairs (q (lift_to_zmod_p_pow (adjugate_matrix_from_b 1 0)) ⊞₂ q' (lift_to_zmod_p_pow (adjugate_matrix_from_b 1 0))) =
      (ϱ + bound_3) • O.G' (adjugate_matrix_from_b 1 0) ⊞₂ O.Z.F (γ + γ') (reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b (1 : transfer_structure_congruence p j) 0)) := by
    rw [O.map_respects_addition h hG (hq.lift_finsupp_single h hG 1 0).mem_2 (hq'.lift_finsupp_single h hG 1 0).mem_2, hq.lift_eval_nonzero h hG d, hq'.lift_eval_nonzero h hG d,
      (O.bilinear_form_and_additivity_of_scaled_elements h hG (O.g_maps_to_scaled_zf_gamma_d h hG 1 hq.invariant_extends_to_all_levels d) (O.g_maps_to_scaled_zf_gamma_d h hG 1 hq'.invariant_extends_to_all_levels d) _ _).2,
      O.Z.indicator_add_union hq.invariant_extends_to_all_levels hq'.invariant_extends_to_all_levels d]
  refine ⟨invariant_extends_to_all_levels, ⟨eqv, phi_satisfies_property⟩, fun E E' hE => ?_, fun L hL => ?_, single_image (p := p) (j := j) 0 ▸ subring_of_pairs,
    fun L hL => hq.lift_box_private_bound h hG hq' hL⟩
  ·
    have split : ∀ L, proper_analytic_action_data (computable_pair_computable_function_closure_5_2 L E') → (q L ⊞₂ q' L) ⊞₂ (ϱ + bound_3) • algebraic_zeros_property W E' =
        (q L ⊞₂ ϱ • algebraic_zeros_property W E') ⊞₂ (q' L ⊞₂ bound_3 • algebraic_zeros_property W E') := fun L hL => by
      have fix : ∀ c : ℝ≥0, stabilizer_of_fixed_point E' (c • algebraic_zeros_property W E') := fun c => (config_range_nonempty_closed E').1.smul c _ (satisfies_probabilistic_independence_bounds_2 hL.snd.1)
      rw [(pythagorean_independent_families hL.indep_pair_indep (hq.Z_equiv.phi_satisfies_property L hL.computable_fst_computable_function_closure_5) (hq'.Z_equiv.phi_satisfies_property L hL.computable_fst_computable_function_closure_5) (phi_satisfies_property L hL.computable_fst_computable_function_closure_5) (hq.Z_equiv.eqv.holds_operator_norm_indicator_properties hL.computable_fst_computable_function_closure_5)
        (hq'.Z_equiv.eqv.holds_operator_norm_indicator_properties hL.computable_fst_computable_function_closure_5) (fix ϱ) (fix bound_3)).2.2, midpoint_smul_add]
    exact (split _ (hE.indep_pair_add_translation id)).trans
      ((congrArg₂ (· ⊞₂ ·) (hq.le E E' hE) (hq'.le E E' hE)).trans (split E hE).symm)
  · have mem := ((hq.lift_finsupp_single h hG 1 0).box h hG (hq'.lift_finsupp_single h hG 1 0)).mem_2
    have prod := (O.bilinear_form_and_additivity_of_scaled_elements h hG (O.g_maps_to_scaled_zf_gamma_d h hG 1 invariant_extends_to_all_levels d) (O.set_of_g_maps_is_nonempty h hG 1).zero (ϱ + bound_3) 1).1
    rw [eqv.up_n_eq_low_iff (O.lift_one_zero_succ h hG).Z_equiv.eqv (nonzero_a_gives_independent d) hL, ← O.map_preserves_pairing_spectral_lift_constructions h hG mem (single_i_maps_to_up_lift h hG 1 0).mem_2, subring_of_pairs]
    simpa using prod
theorem lift_existence_via_approximation {witness_4 : ℕ → ℝ → ℝ≥0} {qs : ℕ → reduction_structure_residue_map_module_structure W (j + 1)} (hq : ∀ n, O.Lift ϱ (witness_4 n) (qs n))
    (hγ : measurable_bdd_above_condition p γ) (e : Tendsto (fun n => ∫ μ, ((witness_4 n μ : ℝ) - γ μ) ^ 2 ∂inverse_density_measure p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have degree_eq_sum_over_support : ∀ L, proper_analytic_action_data L → Tendsto (fun n => bound_sum_involving_T6 D η l j ϱ (witness_4 n) L) atTop (𝓝 (bound_sum_involving_T6 D η l j ϱ γ L)) :=
    fun L hL => tendsto_of_dist_sq_tendsto_zero_probabilistic_independence_bounds_2 e fun n => dist_sq_integral (hq n).invariant_extends_to_all_levels hγ hL h
  obtain ⟨q, lim⟩ : ∃ q : reduction_structure_residue_map_module_structure W (j + 1), ∀ L, proper_analytic_action_data L → Tendsto (fun n => qs n L) atTop (𝓝 (q L)) := by
    refine ⟨fun L => limUnder atTop fun n => qs n L, fun L hL => CauchySeq.tendsto_limUnder ?_⟩
    have := (degree_eq_sum_over_support L hL).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [fun m n => (hq m).lift_dist_eq_dist h hG (hq n) hL] using this
  refine ⟨q, hγ, ⟨fun g E hE => ?_, fun E hE => ?_⟩, fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => ?_⟩
  · refine tendsto_nhds_unique ((lim E hE).const_smul g) ?_
    simpa only [fun n => (hq n).Z_equiv.eqv g E hE] using lim _ (hE.loc_rename g)
  · exact is_closed_probabilistic_independence_bounds.mem_of_tendsto (lim E hE) (.of_forall fun n => (hq n).Z_equiv.phi_satisfies_property E hE)
  · refine tendsto_nhds_unique (box2_op_continuous (lim _ (hE.indep_pair_add_translation id).computable_fst_computable_function_closure_5) tendsto_const_nhds) ?_
    exact (box2_op_continuous (lim E hE.computable_fst_computable_function_closure_5) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm
  · refine tendsto_nhds_unique (inner_product_tendsto (lim L hL) _) ?_
    exact tendsto_const_nhds.congr fun n => ((hq n).inner_prod_lift L hL).symm
  · refine tendsto_nhds_unique (((map_is_lipschitz_one_probabilistic_independence_bounds O.T.subring_of_pairs).continuous.tendsto _).comp (lim _ (zmod_nat_indep 0))) ?_
    refine (box2_op_continuous tendsto_const_nhds (tendsto_of_dist_sq_tendsto_zero_probabilistic_independence_bounds_2 e fun n => ?_)).congr fun n => (hq n).subring_of_pairs.symm
    rw [O.Z.dist_sq_equals_integral_sq_diff (hq n).invariant_extends_to_all_levels hγ (by simp), O.ad_equiv_t_scalar_action h hG]
  · exact relation_closed_under_limits_truncated_gauge_approximation_2 (lim L hL) (degree_eq_sum_over_support L hL) fun n => (hq n).of_target L hL
theorem Lift.top_val (hq : O.Lift ϱ γ q) {L} (hL : proper_analytic_action_data L) :
    inner_product_def (algebraic_zeros_property W L) (q L) = ϱ * (j * eval_option_pl_u η) + ∫ μ, (γ μ : ℝ) ∂inverse_density_measure p := by
  have d := eval_coeff_nonzero (1 : transfer_structure_congruence p j) 0
  have up := hG.G_up_n_properties h j.le_succ
  have is := truncation_is_of (1 : transfer_structure_congruence p j) 0
  have low : ∀ u ∈ closure_approximable_set G 1, ϱ * inner_product_def u (G.up (j + 1) (lift_to_zmod_p_pow (adjugate_matrix_from_b 1 0))) +
      inner_product_def (O.subring_of_pairs u) (O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_2 (adjugate_matrix_from_b (1 : transfer_structure_congruence p j) 0))) ≤ inner_product_def u (q (lift_to_zmod_p_pow (adjugate_matrix_from_b 1 0))) := fun u hu => by
    rw [← O.map_preserves_pairing_spectral_lift_constructions h hG hu (hq.lift_finsupp_single h hG 1 0).mem_2, ← O.map_preserves_pairing_spectral_lift_constructions h hG hu (single_i_maps_to_up_lift h hG 1 0).mem_2, hq.lift_eval_nonzero h hG d,
      ← bregman_smul_right]
    exact inner_add_le_right _ _ _
  have top := low _ (single_i_maps_to_W_lift h hG 1 0).mem_2
  have neg := low _ (single_neg_scalar_action (W := W) (1 : transfer_structure_congruence p j) 0 ▸ (is_probabilistic_independence_bounds_2 h hG 1 _).mem_2)
  have H_dominates_image := (mk_pair_via_embedding even_embedding (1 : transfer_structure_congruence p j) 0).H_dominates_image (W := W)
  have eval_with_bound := (H_dominates_image.step_decomposition_iff _).1 (partition_block.implies_top_relation ((up.1.eqv.holds_operator_norm_indicator_properties (nonzero_a_gives_independent d)).on is.ge))
  have le := H_dominates_image.mirror_inner_product_nonpos (q (lift_to_zmod_p_pow (adjugate_matrix_from_b 1 0)))
  obtain ⟨m₁, m₂⟩ := O.top_val h hG hq.invariant_extends_to_all_levels 1 0 0
  have mG := up.2.2.2.2.1 _ (nonzero_a_gives_independent d)
  rw [ite_eq_left rfl, O.ad_equiv_t_scalar_action h hG] at m₁ m₂
  rw [is.top] at m₁ eval_with_bound le
  rw [dist_symm_normed_cone_structure (G.up _ _), dist_symm_normed_cone_structure (G.up _ _), mG] at eval_with_bound
  rw [dist_symm_normed_cone_structure (q _), dist_symm_normed_cone_structure (q _)] at le
  rw [m₁, mG] at top
  rw [m₂, eq_neg_of_add_eq_zero_right eval_with_bound] at neg
  rw [gaussian_measure_finite_type_equivalence.up_n_eq_low_iff hq.Z_equiv.eqv (nonzero_a_gives_independent d) hL]
  linarith
end valuation_lift_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
