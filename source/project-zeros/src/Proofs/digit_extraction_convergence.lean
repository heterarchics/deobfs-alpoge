module

public import Proofs.lift_probabilistic_bounds
public import Proofs.smooth_integral_distance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : modular_function_space W j}

namespace digit_extraction_teichmuller_units
variable [W.IsDense] {ϱ bound_2 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bdd_above_on_Ico p γ) (hγ' : measurable_bdd_above_on_Ico p γ')
  {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable L)
include hγ hL
theorem diagonal_smul_linear (c : ℝ≥0) : sup_value D η l j (c * ϱ) (c • γ) L = c • sup_value D η l j ϱ γ L := by
  have e : piecewise_weight_coefficient η l j (c * ϱ) (c • γ) = c • piecewise_weight_coefficient η l j ϱ γ := by
    funext i μ; simp only [Pi.smul_apply, piecewise_weight_coefficient]; split_ifs <;> simp [mul_add] <;> ring
  rw [sup_value, sup_value, e]; exact (weight_family_linearity (weighted_function_satisfies_condition hγ) (fun _ => measurable_bdd_above_on_Ico.const 0) c hL).2.1
include hγ'
theorem additive_zmod_telemetry_and_teichmuller_units : sup_value D η l j (ϱ + bound_2) (γ + γ') L = sup_value D η l j ϱ γ L ⊞₂ sup_value D η l j bound_2 γ' L := by
  have e : piecewise_weight_coefficient η l j (ϱ + bound_2) (γ + γ') = piecewise_weight_coefficient η l j ϱ γ + piecewise_weight_coefficient η l j bound_2 γ' := by
    funext i μ; simp only [Pi.add_apply, piecewise_weight_coefficient]; split_ifs <;> simp [add_mul] <;> ring
  rw [sup_value, sup_value, sup_value, e]; exact (weight_family_linearity (weighted_function_satisfies_condition hγ) (weighted_function_satisfies_condition hγ') 0 hL).1
theorem sq_dist_integral (h : valid_params_probabilistic_independence_bounds p η l) :
    dist (sup_value D η l j ϱ γ L) (sup_value D η l j ϱ γ' L) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂inverse_measure_on_Ico p := by
  rw [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, bilinear_form_formula_probabilistic_independence_bounds_3 h hγ hγ hL, bilinear_form_formula_probabilistic_independence_bounds_3 h hγ' hγ' hL, bilinear_form_formula_probabilistic_independence_bounds_3 h hγ hγ' hL,
    ← (D.commutator_identity_algebraic_group_decomposition even_embedding).trans (D.dense_system_measure_is_canonical (by have := h.prime_bound_2; omega)), measurable_bdd_above_on_Ico.integral_difference_squared
        (D.B even_embedding).measure_complement_zero hγ hγ']
  ring
end digit_extraction_teichmuller_units

private theorem integral_sq_diff_ae_zero {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} (e : γ =ᵐ[m] γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m = 0 := by
  exact integral_eq_zero_of_ae (e.mono fun μ hμ => by simp [hμ])
section Limits
variable {X : Type} [MetricSpace X] {x y : ℕ → X} {a b : X}
private theorem tendsto_of_dist_sq_tendsto_zero_probabilistic_independence_bounds_3 {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hx : ∀ n, dist
    (x n) a ^ 2 = r n) :
    Tendsto x atTop (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]; simpa [← hx] using hr.sqrt
variable [normed_smul_metric_space X]
private theorem tendsto_midpoint (hx : Tendsto x atTop (𝓝 a)) (b : X) :
    Tendsto (fun n => inner_product_form (x n) b) atTop (𝓝 (inner_product_form a b)) := by
  exact (((normed_smul_metric_space.continuous_inner_product_identities_2 (X := X)).comp
      (continuous_id.prodMk continuous_const)).tendsto a).comp hx
private theorem tendsto_add_seq [katet_metric_space X] (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop
    (𝓝 b)) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (a ⊞₂ b)) := by
  exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => normed_smul_metric_space.op_lipschitz _ _ _ _)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hx).add (tendsto_iff_dist_tendsto_zero.1 hy)))
private theorem tendsto_preserves_relation {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {Ξ a b : M.F} {x y : ℕ → M.F}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ n, corner_distance_structure Ξ (x n)
        (y n)) : corner_distance_structure Ξ a b := by
  refine le_antisymm (ge_of_tendsto' (by
    simpa using ((tendsto_const_nhds (x := a)).dist hx).add (hy.dist (tendsto_const_nhds (x := b))))
    fun n => ?_) (busemann_nonneg _ _ _)
  linarith [busemann_triangle_ineq Ξ a (x n) b, busemann_triangle_ineq Ξ (x n) (y n) b, busemann_le_dist Ξ a (x n), busemann_le_dist Ξ
      (y n) b,
    show shifted_distance_infimum Ξ (x n) (y n) = 0 from h n]
end Limits

section Helpers
variable [W.IsDense] {L : product_finite_type → ZMod (p ^ (j + 1))} (hL : uniform_random_variable L)
private theorem finsupp_single_ne_zero : (Finsupp.single 0 1 : finsupp_zmod_p p) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
include hL
private theorem mem_implies_probabilistic_independence_bounds (h : valid_params_probabilistic_independence_bounds p η l) {ϱ γ} (hγ : measurable_bdd_above_on_Ico p γ) {x : W.M.F}
    (hx : corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) x (sup_value D η l j ϱ γ L)) : is_nonpositive_on_special_set x := by
  have := (corner_distance_structure.tensor_decomposition_constrained hL (by have := h.prime_bound_2; omega) (weighted_function_satisfies_condition hγ) hx).1 0
  rwa [normed_smul_metric_space.zero_smul', op_zero_right] at this
end Helpers

namespace valuation_lift_structure
open scaled_grid_lattice hiding diagonal_smul_linear
open digit_extraction_teichmuller_units
variable [W.IsDense] (O : valuation_lift_structure D η l G) (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
include h hG
theorem lift_one_zero_up_succ : O.Lift 1 0 (G.up (j + 1)) := by
  exact ⟨measurable_bdd_above_on_Ico.const 0, (hG.G_up_properties h j.le_succ).1, by simpa using (hG.G_up_properties h j.le_succ).2.2.1,
    fun L hL => by simp [G_up_self_dist h hG hL], by rw [O.Z.B_F_zero_is_zero finsupp_single_ne_zero, op_zero_right, one_smul],
    fun L hL => (hG.gauss_sum_W_pairing h hL).2⟩
theorem lift_one_one : O.Lift 1 1 (lift_one_plus G) := by
  exact ⟨measurable_bdd_above_on_Ico.const 1, hG.transform_G_has_property h, by simpa using hG.gauss_sum_le_W_bound h,
      fun L hL => by simp [(hG.gauss_sum_mixed_properties h hL).1],
    by rw [O.norm_eq_add_of_nonzero h hG (teichmuller_nonzero 0), coeff_of_single, one_smul], fun L hL => (hG.gauss_sum_W_pairing h hL).1⟩
variable {O} {ϱ bound_2 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : modular_function_space W (j + 1)}
theorem Lift.lift_eval_on_atom (hq : O.Lift ϱ γ q) {a : finsupp_zmod_p_pow p j} (ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0) :
    O.to_onnf_abbrev (q (lift_to_zmod_p_pow a)) = ϱ • O.G' a ⊞₂ O.Z.F γ (reduce_mod_p_probabilistic_independence_bounds_3 a) := by
  obtain ⟨g, rfl⟩ := exists_polynomial_evaluating_to_element ha
  have e := fun {x : modular_function_space W (j + 1)} (hx : Eqv x) => ((O.T.group_action_commutes_with_limit g _).trans (congrArg O.T.to_onnf_abbrev.to_module_map
    ((scalar_action_homomorphism_evaluation g _).trans (hx.equiv_action_on_titchmuller g (teichmuller_nonzero 0))))).symm
  exact (e hq.output_satisfies.eqv).trans ((congrArg _ hq.to_onnf_abbrev).trans ((map_preserves_addition_matroid_filtration_valuation _ _ _ _).trans (congrArg₂
      (· ⊞₂ ·) ((map_preserves_smul _ _ _ _).trans
    (congrArg _ (e (hG.G_up_properties h j.le_succ).1.eqv).symm))
    (by rw [← coeff_of_single (j := j) 0]; exact O.morphism_act_step_compat h hG hq.weighted_step_function g (teichmuller_nonzero 0)))))
theorem Lift.lift_eval_on_single (hq : O.Lift ϱ γ q) (g : transfer_structure_congruence p j) (i : ℕ) : eventually_approximation_probabilistic_independence_bounds G g (Finsupp.single i ϱ) (q (lift_to_zmod_p_pow
    (no_bad_pair_up_to_r g i))) := by
  exact single_weight_in_box h hG g i hq.output_satisfies.eqv hq.le hq.inner_prod_lift
private theorem Lift.above_mem_C (hq : O.Lift ϱ γ q) : q (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0)) ∈ closure_approximable_set G 1 := by
  simpa only [identity_coeff_at_index] using (hq.lift_eval_on_single h hG 1 0).above_mem_C
theorem Lift.invariant_x (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_2 γ' q') {L} (hL : uniform_random_variable L) :
    inner_product_form (q L) (q' L) = ϱ * bound_2 * (j * log_ratio_expr η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂inverse_measure_on_Ico p := by
  have pl := O.inner_product_and_addition_formula h hG (O.z_construction_satisfies_condition h hG 1 hq.weighted_step_function finsupp_single_ne_zero) (O.z_construction_satisfies_condition h hG 1 hq'.weighted_step_function finsupp_single_ne_zero) ϱ bound_2
  simp only [identity_coeff_at_index] at pl
  rw [Eqv.invariant_x hq.output_satisfies.eqv hq'.output_satisfies.eqv (v_d_is_independent_set 0) hL, ← O.O_preserves_dist h hG (hq.above_mem_C h hG) (hq'.above_mem_C h hG),
    hq.to_onnf_abbrev, hq'.to_onnf_abbrev, pl.1, O.Z.f_f_inner_product hq.weighted_step_function hq'.weighted_step_function finsupp_single_ne_zero, O.pushforward_measure h hG]
theorem Lift.dist_low_eq_up (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') {L} (hL : uniform_random_variable L) :
    dist (q L) (q' L) = dist (sup_value D η l j ϱ γ L) (sup_value D η l j ϱ γ' L) := by
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero]
  simp only [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, hq.invariant_x h hG hq hL, hq'.invariant_x h hG hq' hL,
      hq.invariant_x h hG hq' hL,
    bilinear_form_formula_probabilistic_independence_bounds_3 h hq.weighted_step_function hq.weighted_step_function hL, bilinear_form_formula_probabilistic_independence_bounds_3 h hq'.weighted_step_function hq'.weighted_step_function hL, bilinear_form_formula_probabilistic_independence_bounds_3 h hq.weighted_step_function hq'.weighted_step_function hL]
theorem Lift.unique_2 (hq : O.Lift ϱ γ q) (hq' : O.Lift ϱ γ' q') (e : γ =ᵐ[inverse_measure_on_Ico p] γ') {L}
    (hL : uniform_random_variable L) :
    q L = q' L := by
  rw [← dist_eq_zero, hq.dist_low_eq_up h hG hq' hL, ← pow_eq_zero_iff two_ne_zero,
    sq_dist_integral hq.weighted_step_function hq'.weighted_step_function hL h, integral_sq_diff_ae_zero e]
theorem Lift.stdBasis_x (hq : O.Lift ϱ γ q) (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : uniform_random_variable L) :
    q (fun ω => β * L ω) = q L := by
  have hd : tensor_decomposition_constrained p 0 (β : ZMod (p ^ (j + 1))) ≠ 0 := by
    rw [reduction_mod_p]; exact (β.isUnit.map (ZMod.castHom _ (ZMod p))).ne_zero
  set a : finsupp_zmod_p_pow p j := (β : ZMod (p ^ (j + 1))) • single_finsupp_probabilistic_independence_bounds 0 with idempotent_commutes_with_a
  have ha : reduce_mod_p_probabilistic_independence_bounds_3 a ≠ 0 := by rw [idempotent_commutes_with_a, coeff_map_smul_scaled_grid_lattice, coeff_of_single]; exact smul_ne_zero hd finsupp_single_ne_zero
  have fa : lift_to_zmod_p_pow a = fun ω => β * lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p j) ω := by rw [idempotent_commutes_with_a]; exact eval_smul_probabilistic_independence_bounds_3 (ι := even_embedding) _ _
  obtain ⟨g, hg⟩ := exists_polynomial_evaluating_to_element ha
  have upper_half_digit : q (lift_to_zmod_p_pow a) ∈ closure_approximable_set G 1 := hg ▸ (eventually_approximation_probabilistic_independence_bounds.congr h hG (hq.lift_eval_on_single h hG g 0) (by
    rw [single_zero_zmod_telemetry_and_teichmuller_units_3, single_zero_zmod_telemetry_and_teichmuller_units_3, hg, identity_coeff_at_index, fa, W_eq_of_mutual_equiv (fun _ _ e => congrArg (β.1 * ·) e)
      fun _ _ e => (Units.mul_right_inj β).1 e] : _ = V_sum W even_embedding 1 (Finsupp.single 0 ϱ))).above_mem_C
  obtain ⟨σ, rfl⟩ := uniform_random_variable.conj (v_d_is_independent_set (j := j) 0) hL
  rw [← hq.output_satisfies.eqv σ _ (v_d_is_independent_set 0), show (fun ω => β.1 * loc_action σ (lift_to_zmod_p_pow (single_finsupp_probabilistic_independence_bounds 0 : finsupp_zmod_p_pow p j)) ω) = loc_action σ
      (lift_to_zmod_p_pow a) by
    rw [fa]; rfl, ← hq.output_satisfies.eqv σ _ (nonzero_implies_independent ha), O.O_injective h hG upper_half_digit (hq.above_mem_C h hG) (by
    rw [hq.lift_eval_on_atom h hG ha, hq.to_onnf_abbrev, valuation_lift_structure.G', valuation_lift_structure.G', fa,
      (hG.G_up_properties h j.le_succ).2.2.2.1 β _ (v_d_is_independent_set 0), idempotent_commutes_with_a, coeff_map_smul_scaled_grid_lattice, coeff_of_single,
          O.Z.f_scalar_invariance hq.weighted_step_function hd])]
set_option linter.unusedSectionVars false in
theorem Lift.smul (hq : O.Lift ϱ γ q) (c : ℝ≥0) : O.Lift (c * ϱ) (c • γ) fun E => c • q E := by
  exact ⟨hq.weighted_step_function.smul c, ⟨hq.output_satisfies.eqv.smul c, fun E hE u hu =>
      (inner_smul_left_nnreal c _ _).trans_le (mul_nonpos_of_nonneg_of_nonpos c.2 (hq.output_satisfies.apply_satisfies E hE u hu))⟩,
    by simpa only [smul_smul] using hq.le.smul c,
    fun L hL => by rw [inner_smul_left_nnreal, hq.inner_prod_lift L hL]; push_cast; ring,
    by beta_reduce; rw [O.O_map_smul c, hq.to_onnf_abbrev, smul_dist_add, smul_smul, O.Z.f_map_smul hq.weighted_step_function c finsupp_single_ne_zero],
    fun L hL => by
      rw [diagonal_smul_linear hq.weighted_step_function hL c]
      exact (busemann_homogeneous _ _ _ c).trans (by rw [(hq.Z_satisfies_relation L hL : shifted_distance_infimum _ _ _ = 0), mul_zero])⟩
private theorem Lift.lift_additive_approximation (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_2 γ' q') {L} (hL : uniform_random_variable L) :
    corner_distance_structure (weighted_sum_construction_probabilistic_independence_bounds W (j + 1) L) (q L ⊞₂ q' L) (sup_value D η l j (ϱ + bound_2) (γ + γ') L) := by
  obtain ⟨_, hB⟩ := hL.exists_basis_x
  have k := main_decomposition_properties (D := D) hL hB
  rw [additive_zmod_telemetry_and_teichmuller_units hq.weighted_step_function hq'.weighted_step_function hL]
  exact (busemann_parallel_dist_comparison k.1 (k.2.2.2.1 _ (weighted_function_satisfies_condition hq.weighted_step_function)) (k.2.2.2.1 _
      (weighted_function_satisfies_condition hq'.weighted_step_function))
    (hq.Z_satisfies_relation L hL) (hq'.Z_satisfies_relation L hL)).2 ((bilinear_form_formula_probabilistic_independence_bounds_3 h hq.weighted_step_function hq'.weighted_step_function hL).trans
        (hq.invariant_x h hG hq' hL).symm).le
theorem Lift.box (hq : O.Lift ϱ γ q) (hq' : O.Lift bound_2 γ' q') : O.Lift (ϱ + bound_2)
    (γ + γ') fun E => q E ⊞₂ q' E := by
  have hN : ∀ L, uniform_random_variable L → is_nonpositive_on_special_set (q L ⊞₂ q' L) := fun L hL =>
    mem_implies_probabilistic_independence_bounds hL h (hq.weighted_step_function.add hq'.weighted_step_function) (hq.lift_additive_approximation h hG hq' hL)
  have pl := O.inner_product_and_addition_formula h hG (O.z_construction_satisfies_condition h hG 1 hq.weighted_step_function finsupp_single_ne_zero) (O.z_construction_satisfies_condition h hG 1 hq'.weighted_step_function finsupp_single_ne_zero) ϱ bound_2
  simp only [identity_coeff_at_index] at pl
  refine ⟨hq.weighted_step_function.add hq'.weighted_step_function, ⟨hq.output_satisfies.eqv.box hq'.output_satisfies.eqv, hN⟩, fun E E' hE => ?_, fun L hL => ?_,
    ?_, fun L hL => hq.lift_additive_approximation h hG hq' hL⟩
  · have hS : uniform_random_variable (shifted_pair (fun ω => E ω + E' ω) E') := hE.add_shift id
    have pr := fun {Z} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable (shifted_pair Z E')) => pythagorean_indep_families one_point_weighted_sum_probabilistic_independence_bounds.indep_2 (hq.output_satisfies.apply_satisfies _ one_point_weighted_sum_probabilistic_independence_bounds.fst_2)
      (hq'.output_satisfies.apply_satisfies _ one_point_weighted_sum_probabilistic_independence_bounds.fst_2) (hN _ one_point_weighted_sum_probabilistic_independence_bounds.fst_2) (hq.output_satisfies.eqv.span_implies one_point_weighted_sum_probabilistic_independence_bounds.fst_2) (hq'.output_satisfies.eqv.span_implies one_point_weighted_sum_probabilistic_independence_bounds.fst_2)
      ((W_is_equiv.smul ϱ).span_implies hE.snd) ((W_is_equiv.smul bound_2).span_implies hE.snd)
    beta_reduce
    rw [← op_smul_add, ← (pr hS).2.2, ← (pr hE).2.2, hq.le E E' hE, hq'.le E E' hE]
  · obtain ⟨_, hB⟩ := hL.exists_basis_x
    have k := main_decomposition_properties (D := D) hL hB
    have u := (busemann_parallel_dist_comparison k.1 (k.2.2.2.1 _ (weighted_function_satisfies_condition (hq.weighted_step_function.add hq'.weighted_step_function)))
      (k.2.2.2.1 _ (weighted_function_satisfies_condition (ϱ := 1) (measurable_bdd_above_on_Ico.const 0)))
      (hq.lift_additive_approximation h hG hq' hL) (hG.gauss_sum_W_pairing h hL).2).1.trans_eq
      (bilinear_form_formula_probabilistic_independence_bounds_3 (γ' := 0) h (hq.weighted_step_function.add hq'.weighted_step_function) (measurable_bdd_above_on_Ico.const 0) hL)
    have lo := additive_pairing (G.up (j + 1) L) (q L) (q' L)
    rw [inner_symm_normed_cone_structure (G.up _ L) (q L), inner_symm_normed_cone_structure (G.up _ L) (q' L), inner_symm_normed_cone_structure (G.up _ L), hq.inner_prod_lift L hL,
      hq'.inner_prod_lift L hL] at lo
    simp at u; push_cast; ring_nf at u lo ⊢; linarith
  · beta_reduce
    rw [O.O_map_add h hG (hq.above_mem_C h hG) (hq'.above_mem_C h hG), hq.to_onnf_abbrev, hq'.to_onnf_abbrev, pl.2,
        O.Z.f_map_add hq.weighted_step_function hq'.weighted_step_function finsupp_single_ne_zero]
theorem lift_existence_from_approximation {witness_2 : ℕ → ℝ → ℝ≥0} {qs : ℕ → modular_function_space W (j + 1)} (hq : ∀ n, O.Lift ϱ (witness_2 n)
    (qs n))
    (hγ : measurable_bdd_above_on_Ico p γ) (e : Tendsto (fun n => ∫ μ, ((witness_2 n μ : ℝ) - γ μ) ^ 2 ∂inverse_measure_on_Ico p) atTop (𝓝 0)) :
    ∃ q, O.Lift ϱ γ q := by
  have dl := fun {L} (hL : uniform_random_variable L) => tendsto_of_dist_sq_tendsto_zero_probabilistic_independence_bounds_3 e fun n => sq_dist_integral (D := D) (ϱ := ϱ)
      (j := j) (hq n).weighted_step_function hγ hL h
  have ql := fun {L} (hL : uniform_random_variable L) => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (Metric.cauchySeq_iff.2 fun ε hε => (Metric.cauchySeq_iff.1 (dl hL).cauchySeq ε hε).imp
      fun _ hN m hm n hn => ((hq m).dist_low_eq_up h hG (hq n) hL).trans_lt (hN m hm n hn)))
  have galois_topology_filter := fun {L} (hL : uniform_random_variable L) => tendsto_preserves_relation (ql hL) (dl hL) fun n => (hq n).Z_satisfies_relation _ hL
  refine ⟨fun L => limUnder atTop (qs · L), hγ, ⟨fun g E hE => ?_, fun E hE => mem_implies_probabilistic_independence_bounds hE h hγ
      (galois_topology_filter hE)⟩,
    fun E E' hE => ?_, fun L hL => ?_, ?_, fun L hL => galois_topology_filter hL⟩
  · exact ((((isometry_smul _ g).continuous.tendsto _).comp (ql hE)).congr
      fun n => (hq n).output_satisfies.eqv g E hE).limUnder_eq.symm
  · exact tendsto_nhds_unique (tendsto_add_seq (ql (hE.add_shift id).fst_2) tendsto_const_nhds)
      ((tendsto_add_seq (ql hE.fst_2) tendsto_const_nhds).congr fun n => ((hq n).le E E' hE).symm)
  · exact tendsto_nhds_unique (tendsto_midpoint (ql hL) _)
      (tendsto_const_nhds.congr fun n => ((hq n).inner_prod_lift L hL).symm)
  · exact tendsto_nhds_unique (O.T.to_onnf_abbrev.determinant_lipschitz_one.continuous.tendsto _ |>.comp (ql (v_d_is_independent_set 0)))
      ((tendsto_add_seq tendsto_const_nhds (tendsto_of_dist_sq_tendsto_zero_probabilistic_independence_bounds_3 e fun n => by
        rw [O.Z.dist_B_F_sq_equals_integral (hq n).weighted_step_function hγ finsupp_single_ne_zero, O.pushforward_measure h hG])).congr fun n => (hq n).to_onnf_abbrev.symm)
theorem Lift.top_val (hq : O.Lift ϱ γ q) {L} (hL : uniform_random_variable L) :
    inner_product_form (kernel_quotient_path_construction W L) (q L) = ϱ * (j * log_ratio_expr η) + ∫ μ, (γ μ : ℝ) ∂inverse_measure_on_Ico p := by
  have top := (is_property_of_construction (p := p) (j := j) 1 0).top (W := W)
  have image_in_domain := (W_lift h hG 1 0).above_mem_C
  have nilpotent_part_in_domain := (canonical_lift_is_in_box h hG 1 (Finsupp.single 0 (-1))).above_mem_C
  have mG := (G_up_lift h hG 1 0).above_mem_C
  have deg_lex_monomial_order := O.sub_unit_trivial h hG hq.weighted_step_function 0 0
  rw [cocycle_negation_conjugation] at nilpotent_part_in_domain
  simp only [identity_coeff_at_index] at top image_in_domain mG
  rw [← top] at image_in_domain
  have o := O.O_map_add h hG nilpotent_part_in_domain image_in_domain
  rw [lift_sum_eq_zero] at o
  rw [Eqv.invariant_x W_is_equiv hq.output_satisfies.eqv (v_d_is_independent_set 0) hL, ← top, ← O.O_preserves_dist h hG image_in_domain (hq.above_mem_C h hG), hq.to_onnf_abbrev,
    normed_smul_metric_space.valid_params_probabilistic_independence_bounds.weight_self_box_sum ((op_commutativity _ _).trans (o.symm.trans O.T.to_onnf_abbrev.determinant_zero))
        (normed_smul_metric_space.valid_params_probabilistic_independence_bounds.smul ?_ ϱ) ?_, inner_smul_right_normed_cone_structure,
    O.O_preserves_dist h hG image_in_domain mG, deg_lex_monomial_order.1, if_pos rfl, top, (hG.G_up_properties h j.le_succ).2.2.2.2.1 _ (v_d_is_independent_set 0),
        O.pushforward_measure h hG]
  · rw [normed_smul_metric_space.valid_params_probabilistic_independence_bounds, O.O_preserves_dist h hG mG image_in_domain, O.O_preserves_dist h hG mG nilpotent_part_in_domain, add_comm]
    exact complement_in_top (((hG.G_up_properties h j.le_succ).1.eqv.span_implies (v_d_is_independent_set 0)).on (le_of_eq
        (is_property_of_construction 1 0).symm))
  · rw [normed_smul_metric_space.valid_params_probabilistic_independence_bounds, inner_symm_normed_cone_structure, inner_symm_normed_cone_structure _ (O.to_onnf_abbrev _), deg_lex_monomial_order.1, deg_lex_monomial_order.2, add_neg_cancel]
end valuation_lift_structure

end entropy_decomposition_determinant.probabilistic_independence_bounds
