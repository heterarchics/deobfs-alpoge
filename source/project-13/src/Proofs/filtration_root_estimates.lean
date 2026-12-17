import Proofs.main_result_estimates
import Proofs.spectral_lift_constructions
import Proofs.zmod_gauss_sum_reduction

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

private theorem injective_nat_cast_in_char_p_ring_main_result_estimates {p : ℕ} (K : Type*) [Ring K] [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ) + 1 : ℤ) : K) := fun v w h => by
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, add_left_inj] at h
  exact Fin.ext (CharP.natCast_injOn_Iio K p (v.2.trans_le hk) (w.2.trans_le hk) h)

private theorem convex_combination_distance_bound_main_result_estimates_3 {X : Type} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (x y : X) : dist (metric_convex_combination α x y) x ≤ α * dist y x := by
  have one : (1 - α).toNNReal + α.toNNReal = 1 := by
    rw [← Real.toNNReal_add (by linarith [hα.2]) hα.1, sub_add_cancel, Real.toNNReal_one]
  calc dist (metric_convex_combination α x y) x
        = dist ((1 - α).toNNReal • x ⊞₂ α.toNNReal • y)
            ((1 - α).toNNReal • x ⊞₂ α.toNNReal • x) := by
        rw [midpoint_smul_add, one, one_smul, metric_convex_combination]
    _ ≤ dist ((1 - α).toNNReal • x) ((1 - α).toNNReal • x) + dist (α.toNNReal • y)
        (α.toNNReal • x) :=
        shift_isometry _ _ _ _
    _ = α * dist y x := by rw [dist_self, zero_add, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, Real.coe_toNNReal _ hα.1]

section Tower
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {n j : ℕ} {t l η : ℝ}
  (T : tower_data_probabilistic_independence_bounds W n l η) (hj : j < n)
  {E₁ E₂ : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable (shifted_pair E₁ E₂))
include hj hE

private theorem opaque_property_main_result_estimates (hl : 0 ≤ lo η l) (σ : ℤ) :
    norm_from_origin (span_single T j E₁ E₂ σ) = scaled_root_parameter η l j ∧ (span_single T j E₁ E₂ σ).step_mean = 0 := by
  have hL := symmetry_extension.combined_seq_pair_property hE σ
  have h₂ := (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1
  have sq := canonical_submodule_pair.pythagorean_norm_identity (T.S_G_is (j + 1) hj) (T.S_G_is j hj.le).eqv hE σ
  rw [(T.norm_moment_bound (j + 1) hj E₁ (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).1).1, (T.norm_moment_bound j hj.le E₂ h₂).1] at sq
  have hsq : norm_from_origin (T.G (j + 1) (span_scaled_element E₁ E₂ σ) ⊞₂ T.G j E₂) = √((2 * j + 1) * eval_option_pl_u η) := by
    rw [show (2 * j + 1) * eval_option_pl_u η = ((j + 1 : ℕ) : ℝ) * eval_option_pl_u η + j * eval_option_pl_u η by push_cast; ring, ← sq,
      Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _)]
  have almost_every : span_single T j E₁ E₂ σ = epsilon_bound_lo η l • (T.G (j + 1) (span_scaled_element E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [span_single, symmetry_extension.approximation_step_frobenius_approximation_convergence, symmetry_extension.T_at_one_equals_G]
  refine ⟨by rw [almost_every, norm_smul_normed_cone_structure, epsilon_bound_lo, Real.coe_toNNReal _ hl, hsq, scaled_root_parameter], ?_⟩
  rw [almost_every, step_function_structure_entropy_decomposition_determinant.mass_smul, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, vanishing_component ((T.S_G_is (j + 1) hj).top_and_satisfy _ hL),
    vanishing_component ((T.S_G_is j hj.le).top_and_satisfy _ h₂), add_zero, mul_zero]

private theorem index_option_from_mod (lemma_nat_inequality : parameter_constraints_main_result_estimates p n t η l) :
    lattice_approximation_condition W t η l (scaled_root_parameter η l j) (span_single T j E₁ E₂) := by
  have hw := symmetry_extension.shift_join lemma_nat_inequality.par.eta_pos lemma_nat_inequality.par.eta_lt_quarter (by linarith [lemma_nat_inequality.par.q_times_H1_times_exp_le_H1_pi])
  have extend_char_hom_integral : 0 < lo η l := by linarith [hw.lower_endpoint_bound, lemma_nat_inequality.par.q_times_H1_times_exp_le_H1_pi]
  have t1 : 1 ≤ t := by linarith [lemma_nat_inequality.lam_ge_100]
  have H1_pi_plus_terms_le_exp_T : (3 : ℝ) ≤ l := by
    have : t ≤ t ^ 20 := le_self_pow₀ t1 (by norm_num)
    linarith [lemma_nat_inequality.pow, lemma_nat_inequality.lam_ge_100]
  have unit_shift_lemma : 3 ≤ ⌈l⌉₊ := by
    have : (3 : ℝ) ≤ ⌈l⌉₊ := H1_pi_plus_terms_le_exp_T.trans (Nat.le_ceil l)
    exact_mod_cast this
  have derivation_value_valuation_bound : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [lemma_nat_inequality.par.lp, lemma_nat_inequality.par.q_times_H1_times_exp_le_H1_pi])
  have drop_first_var_aeval : (0 : ℝ) < ⌈l⌉₊ := by positivity
  intro σ
  obtain ⟨h_estimate, h_estimates⟩ := opaque_property_main_result_estimates T hj hE extend_char_hom_integral.le σ
  refine ⟨h_estimate, h_estimates, fun g hg => ?_⟩
  have hα : 2 * Real.exp (eval_option_pl_u η) / ⌈l⌉₊ ≤ 1 := by
    rw [div_le_one drop_first_var_aeval]
    have : (3 : ℝ) ≤ ⌈l⌉₊ := by exact_mod_cast unit_shift_lemma
    linarith [hw.exp_bound_from_log_inequality, hw.small]
  obtain ⟨norm, of_target⟩ := T.truncated_statement_alpha_bound j hj ⌈l⌉₊ (fun v => ((v : ℕ) : ℤ) + 1) σ 1 E₁ E₂ unit_shift_lemma
    (injective_nat_cast_in_char_p_ring_main_result_estimates (ZMod p) derivation_value_valuation_bound) hα le_rfl hE
  have h₁ : ∀ v : Fin ⌈l⌉₊, (⌈l⌉₊ * norm_from_origin (span_single T j E₁ E₂ (((v : ℕ) : ℤ) + 1))) ^ 2 - norm_from_origin g ^ 2 ≤
      2 * ⌈l⌉₊ * lo η l * (hi_embedding η l - lo η l) := by
    subst hg
    exact norm
  have h₂ : dist (((⌈l⌉₊ : ℝ≥0) * epsilon_bound_lo η l)⁻¹ • g)
      (T.interpolation j (1 - 1 / ⌈l⌉₊) (span_scaled_element E₁ E₂ σ) ⊞₂ T.interpolation j (1 / ⌈l⌉₊) E₂) ≤ η * √(2 * eval_option_pl_u η) / ⌈l⌉₊ := by
    subst hg
    exact of_target
  refine ⟨?_, ?_⟩
  · have := h₁ ⟨0, by omega⟩
    rw [(opaque_property_main_result_estimates T hj hE extend_char_hom_integral.le _).1] at this
    rw [gap_product]
    linarith
  have hL := symmetry_extension.combined_seq_pair_property hE σ
  have h_prob_indep_bound := (indep_pair_iff_probabilistic_independence_bounds_2.1 hE).2.1
  have inverse_det_in_subring : (1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one drop_first_var_aeval).2 (by exact_mod_cast (show 1 ≤ ⌈l⌉₊ by omega))⟩
  have one_minus_inv_ceil_in_unit_interval : (1 - 1 / ⌈l⌉₊ : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [inverse_det_in_subring.2], by linarith [inverse_det_in_subring.1]⟩
  have d₁ : dist (T.interpolation j (1 - 1 / ⌈l⌉₊) (span_scaled_element E₁ E₂ σ)) (T.interpolation j 1 (span_scaled_element E₁ E₂ σ)) =
      1 / ⌈l⌉₊ * √(eval_option_pl_u η) := by
    rw [symmetry_extension.T_at_one_equals_G, symmetry_extension.dist_T_G_equals_one_minus_alpha T hj one_minus_inv_ceil_in_unit_interval hL, sub_sub_cancel]
  have step : dist (T.G (j + 1) E₂) (T.G j E₂) = √(eval_option_pl_u η) := by
    have := symmetry_extension.dist_T_G_equals_one_minus_alpha T hj (α := 0) ⟨le_rfl, zero_le_one⟩ h_prob_indep_bound
    rwa [show T.interpolation j 0 E₂ = T.G j E₂ by simp [tower_data_probabilistic_independence_bounds.interpolation, metric_convex_combination], sub_zero, one_mul, dist_comm] at this
  have d₂ : dist (T.interpolation j (1 / ⌈l⌉₊) E₂) (T.G j E₂) ≤ 1 / ⌈l⌉₊ * √(eval_option_pl_u η) :=
    (convex_combination_distance_bound_main_result_estimates_3 inverse_det_in_subring _ _).trans_eq (by rw [step])
  set c : ℝ≥0 := (⌈l⌉₊ : ℝ≥0) * epsilon_bound_lo η l with hc
  have derivation_recursive_formula : (c : ℝ) = ⌈l⌉₊ * lo η l := by
    rw [hc, NNReal.coe_mul, epsilon_bound_lo, Real.coe_toNNReal _ extend_char_hom_integral.le]; rfl
  have c0 : c ≠ 0 := by
    intro h
    have := congrArg NNReal.toReal h
    rw [derivation_recursive_formula, NNReal.coe_zero] at this
    exact (mul_pos drop_first_var_aeval extend_char_hom_integral).ne' this
  have hq : (⌈l⌉₊ : ℝ≥0) • span_single T j E₁ E₂ σ = c • (T.interpolation j 1 (span_scaled_element E₁ E₂ σ) ⊞₂ T.G j E₂) := by
    rw [span_single, symmetry_extension.approximation_step_frobenius_approximation_convergence, smul_smul]
  have tail_span : dist (c⁻¹ • g) (T.interpolation j 1 (span_scaled_element E₁ E₂ σ) ⊞₂ T.G j E₂) ≤
      η * √(2 * eval_option_pl_u η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(eval_option_pl_u η) + 1 / ⌈l⌉₊ * √(eval_option_pl_u η)) :=
    (dist_triangle _ _ _).trans (add_le_add h₂ ((shift_isometry _ _ _ _).trans (add_le_add d₁.le d₂)))
  have swap_flag : √(eval_option_pl_u η) ≤ t⁻¹ := by
    rw [← Real.sqrt_sq (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ t)), ← lemma_nat_inequality.width]
    exact Real.sqrt_le_sqrt hw.le_eta
  have h_sqrt_nonneg : 0 ≤ √(eval_option_pl_u η) := Real.sqrt_nonneg _
  have r2 : √(2 * eval_option_pl_u η) = √2 * √(eval_option_pl_u η) := Real.sqrt_mul (by norm_num) _
  have s2 : √2 ≤ 2 := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have ηs : η * √2 ≤ 1 := by nlinarith [hw.small, hw.pos, Real.sqrt_nonneg 2]
  calc dist g ((⌈l⌉₊ : ℝ≥0) • span_single T j E₁ E₂ σ)
        = dist (c • (c⁻¹ • g)) (c • (T.interpolation j 1 (span_scaled_element E₁ E₂ σ) ⊞₂ T.G j E₂)) := by
        rw [hq, smul_smul, mul_inv_cancel₀ c0, one_smul]
    _ = c * dist (c⁻¹ • g) (T.interpolation j 1 (span_scaled_element E₁ E₂ σ) ⊞₂ T.G j E₂) := normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure _ _ _
    _ ≤ ⌈l⌉₊ * lo η l * (η * √(2 * eval_option_pl_u η) / ⌈l⌉₊ + (1 / ⌈l⌉₊ * √(eval_option_pl_u η) + 1 / ⌈l⌉₊ * √(eval_option_pl_u η))) := by
        rw [← derivation_recursive_formula]
        exact mul_le_mul_of_nonneg_left tail_span c.coe_nonneg
    _ = lo η l * ((η * √2 + 2) * √(eval_option_pl_u η)) := by
        rw [r2]
        field_simp
        ring
    _ ≤ l * (3 * t⁻¹) := by
        refine mul_le_mul hw.lo_le ?_ (mul_nonneg (by nlinarith [Real.sqrt_nonneg 2, hw.pos]) h_sqrt_nonneg)
          (by linarith [lemma_nat_inequality.par.q_times_H1_times_exp_le_H1_pi])
        nlinarith
    _ = 3 * l / t := by ring
end Tower

theorem tensor_balance_indicator_extended : approximation_property_from_pair := by
  intro p _ _ weight_bracket_coefficients n j t η l S E₁ E₂ lemma_nat_inequality hj hE
  have flat_case_split := index_option_from_mod S.T hj hE lemma_nat_inequality
  refine ⟨flat_case_split, fun σ => ?_⟩
  obtain ⟨h_estimate, h_estimates, def_X⟩ := flat_case_split σ
  refine ⟨by rw [(S.map_preserves_invariants _).2, h_estimate], by rw [(S.map_preserves_invariants _).1, h_estimates], fun g hg => ?_⟩
  have derivation_value_valuation_bound : ⌈l⌉₊ ≤ p := Nat.ceil_le.2 (by linarith [lemma_nat_inequality.par.lp, lemma_nat_inequality.par.q_times_H1_times_exp_le_H1_pi])
  obtain ⟨lam_ge_100, of_target⟩ := def_X _ rfl
  rw [hg, ← S.map_commutes_with_linear_combination (injective_nat_cast_in_char_p_ring_main_result_estimates _ derivation_value_valuation_bound), (S.map_preserves_invariants _).2, ← S.map_preserves_nnneg_smul, S.map_preserves_distance_core_morphism_isometry_2]
  exact ⟨lam_ge_100, of_target⟩

end bounded_height_framework.E.main_result_estimates

end

end

section

open scoped NNReal
noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds.lift_reduction_interpolation

namespace filtration_monotonicity
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {η l : ℝ}

theorem succ_construction (h : sieve_parameter_conditions p η l) (L : step_finite_decomposition D η l) (j : ℕ) :
    Le ((L.G j).up (j + 1)) (L.G (j + 1)) ∧ eqv_and_measurable_structure (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) ∧
      Le (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) fun E =>
          L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := valuation_lift_structure.Lift.box (O := O) h hG hG' (O.lift_one_zero_succ h hG)
  exact ⟨(O.lift_one_zero_succ h hG).mono h hG hG' le_rfl fun _ _ => zero_le, hb.Z_equiv,
    hb.mono h hG hb le_rfl fun _ _ => le_rfl⟩

end filtration_monotonicity

theorem filtration_construction : filtration_monotonicity := by
  intro p _ _ weight_bracket_coefficients n j η l S h ⟨D, L, hL⟩ hj
  have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, Z_equiv, flat⟩ := filtration_monotonicity.succ_construction h L j
  have key : (L.G j).up n = ((L.G j).up (j + 1)).up n := (up_transitivity j.le_succ hj' (L.G j)).symm
  rw [hL j, hL (j + 1), key]
  refine ⟨tower_G_monotone_up hj' le, ?_, ?_⟩
  · exact up_preserves_property_lift_interpolation_and_zmod_reduction_2 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' Z_equiv
  · exact tower_G_monotone_up (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E)
      (y := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' flat

end bounded_height_framework.E.main_result_estimates

end

end

noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

private theorem power_inequality_lower_bound {u L : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hL : 1 ≤ 2 * L * u ^ 40) :
    10 ^ 9 ≤ L * u ^ 30 := by
  by_contra h
  push Not at h
  have small : u ^ 10 ≤ (1 / 1000) ^ 10 := pow_le_pow_left₀ hu0.le hu 10
  have split : L * u ^ 40 = L * u ^ 30 * u ^ 10 := by ring
  have pos : 0 < u ^ 10 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h.le pos.le]

private theorem small_u_polynomial_bound {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) :
    u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 ≤ u := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have h3 : u ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hu0.le hu 3
  have reduction_coordinate_height_dichotomy : u ^ 6 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have eval_sum_result : u ^ 10 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have sum : u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10 ≤ 1 := by linarith
  have split : u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 = u * (u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10) := by ring
  rw [split]
  nlinarith [mul_le_mul_of_nonneg_left sum hu0.le]

private theorem ratio_bound_inequality_main_result_estimates {u M D X ν : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hM : 0 ≤ M)
    (hD0 : 0 ≤ D)
    (hD : D ≤ (1 + u ^ 4) * M) (h_main_3 : 0 < ν - 1) (ratio : X - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1)) :
    X * (D / (ν - 1)) ≤ (1 + u) * M := by
  have h1 : X / (ν - 1) ≤ 1 + 4 * u ^ 7 := by rw [div_le_iff₀ h_main_3]; linarith
  have h4 := mul_le_mul_of_nonneg_left (small_u_polynomial_bound hu0 hu) hM
  calc X * (D / (ν - 1)) = D * (X / (ν - 1)) := by ring
    _ ≤ D * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_left h1 hD0
    _ ≤ (1 + u ^ 4) * M * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = M + M * (u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11) := by ring
    _ ≤ (1 + u) * M := by linarith

private theorem error_term_bound_main_result_estimates {u L M X e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u)
    (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10) (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (4 * e) ≤
        u / 2 * M := by
  have h_inv_pow6_lower : u ^ 6 ≤ (1 / 1000) ^ 6 := pow_le_pow_left₀ hu0.le hu 6
  have h2 := mul_le_mul_of_nonneg_left h_inv_pow6_lower (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 2)
  calc X * (4 * e) ≤ 3 * L * u * (4 * (3 * L * u ^ 10)) :=
        mul_le_mul hX (by linarith) (by positivity) (by positivity)
    _ = 36 * (L ^ 2 * u ^ 5 * u ^ 6) := by ring
    _ ≤ u / 2 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 2 * M := h3

private theorem quadratic_error_bound_XKe2 {u L M X ν K e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (weight_bound_mul : 0 < ν)
    (hX : X ≤ 2 * ν) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (K * e ^ 2 / ν) ≤ u / 4 * M := by
  have h1 : X / ν ≤ 2 := by rw [div_le_iff₀ weight_bound_mul]; linarith
  have h2 : e ^ 2 ≤ (3 * L * u ^ 10) ^ 2 := pow_le_pow_left₀ he0 he 2
  have h3 : K * e ^ 2 ≤ 18 * L ^ 2 * u ^ 6 :=
    calc K * e ^ 2 ≤ K * (3 * L * u ^ 10) ^ 2 := mul_le_mul_of_nonneg_left h2 hK0
      _ = 9 * L ^ 2 * u ^ 6 * (K * u ^ 14) := by ring
      _ ≤ 9 * L ^ 2 * u ^ 6 * 2 := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 18 * L ^ 2 * u ^ 6 := by ring
  have h5 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4)
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  calc X * (K * e ^ 2 / ν) = X / ν * (K * e ^ 2) := by ring
    _ ≤ 2 * (18 * L ^ 2 * u ^ 6) := mul_le_mul h1 h3 (by positivity) (by norm_num)
    _ = 36 * (L ^ 2 * u ^ 5 * u) := by ring
    _ ≤ u / 4 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M := h5

private theorem kernel_correction_bound {u L M X K : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (lam_ge_100 : 864 ≤ L * u ^ 18)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (9 * (K + 2)) ≤ u / 4 * M := by
  have pos : 0 < u ^ 14 := by positivity
  refine le_of_mul_le_mul_right ?_ pos
  have h_pow_le_one : u ^ 14 ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4 * u ^ 14)
  have h4 : 864 * (L * u) ≤ L * u ^ 18 * (L * u) := mul_le_mul_of_nonneg_right lam_ge_100 (by positivity)
  calc X * (9 * (K + 2)) * u ^ 14 = 9 * X * (K * u ^ 14 + 2 * u ^ 14) := by ring
    _ ≤ 9 * (3 * L * u) * 4 := mul_le_mul (by linarith) (by linarith) (by positivity)
        (by positivity)
    _ ≤ u / 4 * u ^ 14 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M * u ^ 14 := by linarith

private theorem combined_estimate_main {u L w ν e K D : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000)
    (hL : 1 ≤ 2 * L * u ^ 40)
    (hw : u ^ 4 / 2 ≤ w) (hD0 : 0 ≤ D) (hD : D ≤ (1 + u ^ 4) * (L ^ 2 * w))
    (h_one_le_nu : L * u ^ 2 / 2 ≤ ν)
    (h_nu_bound_2 : ν ≤ 2 * L * u) (he0 : 0 ≤ e) (he : e ≤ 2 * L * u ^ 10 + 6) (hK0 : 0 ≤ K)
    (hK : K * u ^ 14 ≤ 2) :
    10 ≤ ν ∧ e ≤ ν / 5 ∧
      (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) ≤
          (1 + 3 * u) * (L ^ 2 * w) := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have lam_ge_100 := power_inequality_lower_bound hu0 hu hL
  have h_zero_smul : 0 ≤ L := by
    by_contra h
    have : L * u ^ 30 < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by positivity)
    linarith
  have lower (k : ℕ) (hk : k ≤ 30) : 10 ^ 9 ≤ L * u ^ k :=
    lam_ge_100.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0.le u1 hk) h_zero_smul)
  have shift (k m : ℕ) : L * u ^ (k + m) ≤ L * u ^ k * (1 / 1000) ^ m := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu m) (by positivity)
  have p1 := lower 1 (by norm_num)
  have p2 := lower 2 (by norm_num)
  have lower_bound_9 := lower 9 (by norm_num)
  have h_w_pos_2 := lower 10 (by norm_num)
  have h_lower_bound_5 := lower 18 (by norm_num)
  have s2 := shift 2 8
  have h_shift_result := shift 9 1
  have s1 := shift 1 9
  norm_num at s2 h_shift_result s1
  have eval_rename_sum_inr_eq_aeval_map : e ≤ 3 * L * u ^ 10 := by linarith
  have e1 : e + 14 ≤ ν := by linarith
  have hν : 10 ≤ ν := by linarith
  refine ⟨hν, by linarith, ?_⟩
  have M0 : L ^ 2 * u ^ 4 / 2 ≤ L ^ 2 * w := by
    have := mul_le_mul_of_nonneg_left hw (sq_nonneg L)
    linarith
  have nonneg_l_sq_w : 0 ≤ L ^ 2 * w := le_trans (by positivity) M0
  have outer_measure : 0 ≤ u * (L ^ 2 * w) := mul_nonneg hu0.le nonneg_l_sq_w
  have normalized_projection_continuity : ν + e + 14 ≤ 3 * L * u := by linarith
  have ratio : ν + e + 14 - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1) := by
    have h1 := mul_le_mul_of_nonneg_left h_one_le_nu (by positivity : (0 : ℝ) ≤ 4 * u ^ 7)
    have h_u_pow_7_le_one : u ^ 7 ≤ 1 := pow_le_one₀ hu0.le u1
    have h2 : 4 * u ^ 7 * (L * u ^ 2 / 2) = 2 * (L * u ^ 9) := by ring
    linarith
  have termA := ratio_bound_inequality_main_result_estimates hu0 hu nonneg_l_sq_w hD0 hD (by linarith) ratio
  have termB := error_term_bound_main_result_estimates hu0 hu h_zero_smul normalized_projection_continuity he0 eval_rename_sum_inr_eq_aeval_map M0
  have termC := quadratic_error_bound_XKe2 (ν := ν) (X := ν + e + 14) hu0 hu (by linarith)
      (by linarith) hK0 hK he0 eval_rename_sum_inr_eq_aeval_map M0
  have termD := kernel_correction_bound (X := ν + e + 14) hu0 hu h_zero_smul normalized_projection_continuity hK0 hK (by linarith) M0
  have split : (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) =
      (ν + e + 14) * (D / (ν - 1)) + (ν + e + 14) * (4 * e) + (ν + e + 14) * (K * e ^ 2 / ν) +
        (ν + e + 14) * (9 * (K + 2)) := by ring
  rw [split]
  linarith

private theorem eta_function_bounds_main_result_estimates_3 {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) : 3 * η / 4 ≤
    eval_option_pl_u η * (1 + η / 2) ∧ eval_option_pl_u η ≤ η := by
  have a0 : 0 < 1 + η / 2 := by linarith
  have index_three : 0 < 1 - η / 4 := by linarith
  have q0 : 0 < (1 + η / 2) / (1 - η / 4) := div_pos a0 index_three
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos q0
    rw [inv_div] at h
    have split : 1 - (1 - η / 4) / (1 + η / 2) = 3 * η / 4 / (1 + η / 2) := by field_simp; ring
    rw [split, div_le_iff₀ a0] at h
    exact h
  · have h := Real.log_le_sub_one_of_pos q0
    have h2 : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ index_three]; nlinarith
    unfold eval_option_pl_u
    linarith

private theorem eta_l_combined_bound {η l : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) (hl : 0 ≤ l) :
    gap_product η l ≤ (1 + η) * (lo η l ^ 2 * eval_option_pl_u η) := by
  have index_three : 0 < 1 - η / 4 := by linarith
  have hw := (eta_function_bounds_main_result_estimates_3 h0 h1).1
  refine le_of_mul_le_mul_right ?_ index_three
  have h_zero_smul : 0 ≤ lo η l := by unfold lo; positivity
  have h2 := mul_le_mul_of_nonneg_left hw (sq_nonneg (lo η l))
  have h3 : 0 ≤ lo η l ^ 2 * eval_option_pl_u η * (η / 4 - η ^ 2 / 4) := by
    have kronecker_delta_index : 0 ≤ eval_option_pl_u η := by nlinarith
    have : 0 ≤ η / 4 - η ^ 2 / 4 := by nlinarith
    positivity
  calc gap_product η l * (1 - η / 4) = lo η l ^ 2 * (3 * η / 4) := by unfold gap_product lo hi_embedding; ring
    _ ≤ lo η l ^ 2 * (eval_option_pl_u η * (1 + η / 2)) := h2
    _ ≤ (1 + η) * (lo η l ^ 2 * eval_option_pl_u η) * (1 - η / 4) := by nlinarith

theorem parameter_inequality_chain_instance : parameter_inequality_chain_main_result_estimates_3 := by
  intro p n j t η l ε lemma_nat_inequality hj ε0 h_radius
  have t0 : 0 < t := lt_of_lt_of_le (by norm_num) lemma_nat_inequality.lam_ge_100
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  have s2 : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt t0.le
  have s_lower_bound : 1000 ≤ s := by rw [hs, Real.le_sqrt (by norm_num) t0.le]; linarith [lemma_nat_inequality.lam_ge_100]
  have s0 : 0 < s := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have us : u * s = 1 := by rw [hu]; exact inv_mul_cancel₀ s0.ne'
  have h_u_le_threshold : u ≤ 1 / 1000 := by nlinarith [mul_le_mul_of_nonneg_left s_lower_bound u0.le]
  have hη : η = u ^ 4 := by rw [lemma_nat_inequality.width, ← s2, hu]; ring
  have eta_pos := lemma_nat_inequality.par.eta_pos
  have h_eta_ne_one := lemma_nat_inequality.par.eta_lt_quarter
  have hl : 0 ≤ l := by linarith [lemma_nat_inequality.par.q_times_H1_times_exp_le_H1_pi]
  have h_zero_smul : 0 ≤ lo η l := by unfold lo; nlinarith
  have L2 : l / 2 ≤ lo η l := by unfold lo; nlinarith
  have s_component_2 : t ^ 20 * u ^ 40 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
  have hL : 1 ≤ 2 * lo η l * u ^ 40 := by
    have := mul_le_mul_of_nonneg_right lemma_nat_inequality.pow (by positivity : (0 : ℝ) ≤ u ^ 40)
    nlinarith [mul_le_mul_of_nonneg_right L2 (by positivity : (0 : ℝ) ≤ u ^ 40)]
  obtain ⟨hw1, exists_lift_with_decomposition⟩ := eta_function_bounds_main_result_estimates_3 eta_pos h_eta_ne_one
  have hw : u ^ 4 / 2 ≤ eval_option_pl_u η := by rw [← hη]; nlinarith
  have hD := eta_l_combined_bound eta_pos h_eta_ne_one hl
  have bounded_rational_projection_from_linear_map : 1 + η = 1 + u ^ 4 := by rw [hη]
  rw [bounded_rational_projection_from_linear_map] at hD
  have hD0 : 0 ≤ gap_product η l := by
    have e : gap_product η l = lo η l * (l * (3 * η / 4)) := by unfold gap_product lo hi_embedding; ring
    rw [e]
    positivity
  have kronecker_delta_index : 0 ≤ eval_option_pl_u η := le_trans (by positivity) hw
  have pattern_combine_with_sequence : (j : ℝ) + 1 ≤ t := by
    have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    push_cast at this
    linarith [lemma_nat_inequality.order]
  have implies_surjectivity : u ^ 2 / 2 ≤ √((2 * j + 1) * eval_option_pl_u η) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : eval_option_pl_u η ≤ (2 * j + 1) * eval_option_pl_u η := le_mul_of_one_le_left kronecker_delta_index (by linarith)
    nlinarith
  have root_extension_with_independence : √((2 * j + 1) * eval_option_pl_u η) ≤ 2 * u := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : (2 * j + 1) * eval_option_pl_u η ≤ (2 * t) * η :=
      mul_le_mul (by linarith) exists_lift_with_decomposition (by linarith) (by positivity)
    have h3 : 2 * t * η = 2 * u ^ 2 := by
      have e : s ^ 2 * u ^ 4 = u ^ 2 * (u * s) ^ 2 := by ring
      rw [hη, ← s2, mul_assoc, e, us]
      ring
    nlinarith
  have h_one_le_nu : lo η l * u ^ 2 / 2 ≤ scaled_root_parameter η l j := by
    unfold scaled_root_parameter; nlinarith [mul_le_mul_of_nonneg_left implies_surjectivity h_zero_smul]
  have h_nu_bound_2 : scaled_root_parameter η l j ≤ 2 * lo η l * u := by
    unfold scaled_root_parameter; nlinarith [mul_le_mul_of_nonneg_left root_extension_with_independence h_zero_smul]
  have hε : ε ≤ 2 * u ^ 10 := by rw [← s2] at h_radius; rw [hu]; convert h_radius using 1; ring
  have he : lo η l * ε + 6 ≤ 2 * lo η l * u ^ 10 + 6 := by
    nlinarith [mul_le_mul_of_nonneg_left hε h_zero_smul]
  have hK : (exists_dyadic_partition t : ℝ) * u ^ 14 ≤ 2 := by
    have h1 : (exists_dyadic_partition t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : t ^ 7 * u ^ 14 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
    have h3 : u ^ 14 ≤ 1 := pow_le_one₀ u0.le (h_u_le_threshold.trans (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right h1.le (by positivity : (0 : ℝ) ≤ u ^ 14)]
  have key := combined_estimate_main u0 h_u_le_threshold hL hw hD0 hD h_one_le_nu h_nu_bound_2 (by positivity) he (by positivity) hK
  refine ⟨key.1, key.2.1, ?_⟩
  have h3 : 3 / √t = 3 * u := by rw [← hs, hu]; ring
  have nu_nonzero_parabolic : 0 < scaled_root_parameter η l j - 1 := by linarith [key.1]
  have valuation_bound_submodule : 0 ≤ gap_product η l / (scaled_root_parameter η l j - 1) + 4 * (lo η l * ε + 6) +
      (exists_dyadic_partition t : ℝ) * (lo η l * ε + 6) ^ 2 / scaled_root_parameter η l j + 9 * ((exists_dyadic_partition t : ℝ) + 2) := by
    have h1 := div_nonneg hD0 nu_nonzero_parabolic.le
    have h2 : 0 ≤ (exists_dyadic_partition t : ℝ) * (lo η l * ε + 6) ^ 2 / scaled_root_parameter η l j :=
      div_nonneg (by positivity) (by linarith [key.1])
    have h4 : 0 ≤ lo η l * ε := by positivity
    have h5 : 0 ≤ (exists_dyadic_partition t : ℝ) := by positivity
    linarith
  unfold error_bound_expression_main_result_estimates_3
  rw [h3, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) valuation_bound_submodule) key.2.2

end bounded_height_framework.E.main_result_estimates

end

noncomputable section
namespace bounded_height_framework.E.main_result_estimates
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem parameter_satisfaction_main_result_estimates_3 : prime_admissibility_condition := by
  intro K n s _ _ w p
  have ok := w.ok
  have ht : (10 : ℝ) ^ 6 ≤ bounded_height_framework.schanuel_constants_2.scale_param s := (bounded_height_framework.schanuel_constants_2.bound_by_million le_rfl).trans ok.1
  have main_result_with_hypotheses_padic_matrix_lie_algebra : bounded_height_framework.schanuel_constants_2.scale_param s ≤ s.lam := by
    simpa using ok.power_le_lambda (a := 1) (by have := w.exponent; omega)
  have h_compat : s.lam ≤ s.J := by simpa using ok.good_scale_lam_pow_le_J (a := 1) (by have := K.h_be_lower_bound; omega)
  have left_kernel_of_one_minus_eps : 2 ≤ s.J := by linarith
  have h_j_ge_nine : 2 * s.J ≤ s.J ^ 10 := by
    have : s.J ≤ s.J ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) := p.2.1
  have h0 : 0 < bounded_height_framework.schanuel_constants_2.scale_param s := by linarith
  refine ⟨⟨?_, by rw [bounded_height_framework.schanuel_constants_2.inv_sq]; positivity, ?_, by linarith, by linarith⟩, rfl, ht,
    (bounded_height_framework.schanuel_constants_2.x_le_schanuel_threshold (n : ℝ)).trans ok.1, ok.power_le_lambda w.exponent⟩
  · exact_mod_cast (show (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) by linarith)
  · rw [bounded_height_framework.schanuel_constants_2.inv_sq, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith

end bounded_height_framework.E.main_result_estimates

end
