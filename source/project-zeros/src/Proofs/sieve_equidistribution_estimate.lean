module

public import Proofs.locality_smoothed_measure
public import Proofs.sieve_weighted_indicator
public import Proofs.rational_approximation_sum
public import Proofs.closeness_decay_estimates
public import Proofs.dist_core_map_bound
public import Proofs.dist_bound_dependence
public import Proofs.solution_distance_bound
public import Proofs.distance_squared_bound
public import Proofs.norm_entropy_estimate
public import Proofs.embedding_height_approximation
public import Proofs.perm_group_action_commutes
public import Proofs.analytic_bounds_inequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_equidistribution

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data
open spectral_character_approximation.sieve_equidistribution.weighted_module_construction spectral_character_approximation.sieve_equidistribution.analytic_bounds_and_inequalities

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

def scaled_weight_family (ρ₀ : ℝ≥0) (g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (φ : Φ) : mono_data r :=
  fun i => (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)

def scaled_zmod_module {sc : sieve_parameter_context} (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (Q α) (g α)) :
    approximation_data_field_sieve_construction w (∀ α, ZMod (Q α)) :=
  approximation_data_field_sieve_construction.iInf_mem_x fun α => approximation_data_field_sieve_construction.smul (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction

def conditional_main_term (P : Nat.Primes) (n : ℕ) (a : Φ → mono_data r) (E : product_finite_type → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (v : option_int_type) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then span_of_finset_pairwise Finset.univ fun φ => cone_family_by_option_int (w.sys P h) n (a φ) (fun o l => E o (φ, l)) v
  else 0

theorem main_sieve_estimate_sieve_equidistribution {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) (boolean_component_weight : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0)
    (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.field_sieve_data sc (Q α) (g α))
    (hst : ∀ α, decreasing_truncated_sequence_prop sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1) (hQ : ∀ α β, 3 ^ r * (r + 1) * (Q' β : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (nonvanishing_log_representation : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    normalization_structure.approximation_condition_sieve_approximation sc (sc.τ / sc.T) (indicator_map Q' v ρ₀ (scaled_zmod_module ρ₀ J))
      (fun P E => conditional_main_term P sc.n (scaled_weight_family ρ₀ g) E v) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  show normalization_structure.approximation_condition_sieve_approximation sc (sc.τ / sc.T) (indicator_map Q' v ρ₀ (weighted_smul_module_construction ρ₀ J))
    (fun P E => conditional_system_evaluation P sc.n (scaled_weighted_family ρ₀ g) E v) (zmod_equidistribution_main.sieve_decay_power sc 5)
  obtain ⟨gram_det, h_ratio_bound_6, h_e_sq_le_iterate, hB, h_witt_vector_def⟩ := sc_field_bounds eval2_homogeneous_scaling_compatible_embedding_lifting
  have h_scaled_lambda_le : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by rw [h_e_sq_le_iterate]; exact (Real.exp_pos _).le
  have hε0 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by rw [h_ratio_bound_6]; exact (Real.exp_pos _).le
  have h_log_cubed_eq_2 : zmod_equidistribution_main.sieve_decay_power sc 5 / 2 + zmod_equidistribution_main.sieve_decay_power sc 5 / 8 ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by linarith only [h_scaled_lambda_le]
  intro X hX
  obtain ⟨iterated_bound_prop, hIX⟩ := hX.1
  obtain ⟨A₁, hA₁, h_indep_39⟩ := exists_independent_rename (∀ α, ZMod (Q α)) hX.1
  obtain ⟨image_submonoid, i_eq_map⟩ := hA₁.1
  have h₁ : uniform_random_variable (shifted_pair X A₁) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hA₁, h_indep_39.symm⟩
  have hI : DependsOn (shifted_pair X A₁) ((iterated_bound_prop ∪ image_submonoid : Finset pair_index_type_entropy_decomposition_determinant) : Set pair_index_type_entropy_decomposition_determinant) :=
    independent_family_measure.span_depends_on hIX i_eq_map
  obtain ⟨A₂, I₁, hd, hA₂, h_disjoint_surjective⟩ := exists_power_r_divisors (∀ α, ZMod (Q α)) (iterated_bound_prop ∪ image_submonoid)
  have hI₁ : DependsOn A₂ (I₁ : Set pair_index_type_entropy_decomposition_determinant) := independent_family_measure.is_implies_depends_on_independent_family_measure_3 h_disjoint_surjective
  have h₂ : uniform_random_variable (shifted_pair X A₂) :=
    indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hA₂, indep_of_disjoint_index_sets hIX hI₁ (Finset.disjoint_union_left.1 hd).1⟩
  have hG := distance_bound_two_solutions.max_identity_for_bounded_d eval2_homogeneous_scaling_compatible_embedding_lifting v boolean_component_weight ρ₀ hρ J hst hg hQ hQ' nonvanishing_log_representation hnm X A₁ A₂ h₁ h₂ hd hI hI₁
  have hPa := closeness_estimates.main_closeness_theorem eval2_homogeneous_scaling_compatible_embedding_lifting v boolean_component_weight ρ₀ hρ J hst hg hQ hQ' nonvanishing_log_representation hnm X A₁ h₁
  have h_push_eq := distance_bound_via_dependence.dist_bound_via_dependence v ρ₀ (weighted_smul_module_construction ρ₀ J) X A₁ A₂ h₁ h₂ hd hI hI₁
  have h_fixes_z := (indicator_map Q' v ρ₀ (weighted_smul_module_construction ρ₀ J)).fix X hX
  generalize (indicator_map Q' v ρ₀ (weighted_smul_module_construction ρ₀ J)).Y X = z at h_push_eq h_fixes_z ⊢
  generalize lifted_mean_field v ρ₀ (weighted_smul_module_construction ρ₀ J) (shifted_pair X A₁) = y₁ at h_push_eq hG hPa
  generalize lifted_mean_field v ρ₀ (weighted_smul_module_construction ρ₀ J) (shifted_pair X A₂) = y₂ at h_push_eq hG
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω hG hPa) h_log_cubed_eq_2 ?_
  rintro P h_weighted_homog_sum ⟨all_evals_vanish, h_pair_7⟩ E hE h_eval_ne_prob
  beta_reduce
  have sieve_nonzero_cond := all_evals_vanish E hE h_eval_ne_prob
  have hpa := h_pair_7 E hE h_eval_ne_prob
  have hpr := core_map_distance.dist_bound_under_core_map (w := w) eval2_homogeneous_scaling_compatible_embedding_lifting v boolean_component_weight ρ₀ hρ hst hg hQ' hnm X A₁ h₁ P h_weighted_homog_sum E hE h_eval_ne_prob
  obtain ⟨alternative_bound_from_bundle_holds, h_find_spec, hip⟩ :=
    norm_and_entropy_estimates.main_estimate_triple_bound (w := w) eval2_homogeneous_scaling_compatible_embedding_lifting v boolean_component_weight ρ₀ hρ hst hg hQ' nonvanishing_log_representation hnm X A₁ h₁ P h_weighted_homog_sum E hE h_eval_ne_prob
  clear all_evals_vanish h_pair_7 hG hPa
  generalize conditional_system_evaluation (w := w) P sc.n (scaled_weighted_family ρ₀ g) E v = t at hpa hpr alternative_bound_from_bundle_holds hip ⊢
  generalize weighted_sum_module_element (w := w) P ρ₀ A₁ = valuation_derivation_degree at sieve_nonzero_cond hpa hpr h_find_spec hip
  have h_red : ∀ u, norm_from_origin ((w.core P).core_morphism_map u) = norm_from_origin u := fun u => by
    show dist _ 0 = dist _ 0
    rw [← (w.core P).zero_probabilistic_independence_bounds, (w.core P).core_map_is_isometry.dist_eq]
  have hm0 : 0 ≤ norm_from_origin valuation_derivation_degree := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  have h_norm_nonneg_4 : 0 ≤ norm_from_origin ((w.core P).core_morphism_map t) := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  have stabilizer_of_map : stabilizer_of_coloring X (w.A.field_map P z) := fun g hg => by rw [← projection_commutes_with_smul_probabilistic_independence_bounds_3, h_fixes_z g hg]
  have hp : dist (preserves_truncation X ((w.core P).core_morphism_map (t ⊞₂ valuation_derivation_degree))) ((w.core P).core_morphism_map t) ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
    rw [← map_commutes_with_local_zeta (w.core P) hX.1]
    exact hpr
  have hyz : dist y₁ z ≤ norm_from_origin valuation_derivation_degree + 3 * zmod_equidistribution_main.sieve_decay_power sc 3 :=
    sqrt_error_bound_analytic_bounds_and_inequalities dist_nonneg dist_nonneg hm0 hε0 sieve_nonzero_cond h_push_eq
  have hx : dist ((w.core P).core_morphism_map (t ⊞₂ valuation_derivation_degree)) (w.A.field_map P z) ≤ norm_from_origin valuation_derivation_degree + 4 * zmod_equidistribution_main.sieve_decay_power sc 3 := by
    have h1 := dist_triangle ((w.core P).core_morphism_map (t ⊞₂ valuation_derivation_degree)) (w.A.field_map P y₁) (w.A.field_map P z)
    have h2 : dist ((w.core P).core_morphism_map (t ⊞₂ valuation_derivation_degree)) (w.A.field_map P y₁) ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
      rw [dist_comm]
      exact hpa
    have h3 := (restriction_is_contraction P y₁ z).trans hyz
    linarith only [h1, h2, h3]
  have hxn : norm_from_origin ((w.core P).core_morphism_map t) ^ 2 + norm_from_origin valuation_derivation_degree ^ 2 - 2 * zmod_equidistribution_main.sieve_decay_power sc 3 * norm_from_origin valuation_derivation_degree ≤
      norm_from_origin ((w.core P).core_morphism_map (t ⊞₂ valuation_derivation_degree)) ^ 2 := by
    rw [h_red, h_red, norm_sq_expansion]
    linarith only [hip]
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := distance_squared_bound_2.distance_squared_bound stabilizer_of_map hε0 h_witt_vector_def hm0 hp hx hxn
  have v_le_bound_expr := exponential_decay_bound_analytic_bounds_and_inequalities gram_det h_ratio_bound_6 h_e_sq_le_iterate hm0 h_norm_nonneg_4 (hB ▸ h_find_spec) (by rw [h_red, ← hB]; exact alternative_bound_from_bundle_holds)
  exact nonneg_square_le_implies_le dist_nonneg h_scaled_lambda_le (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.trans v_le_bound_expr)

theorem secondary_sieve_bound {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) (boolean_component_weight : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ c : ℝ≥0) (hρ : (c : ℝ) + r + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.field_sieve_data sc (Q α) (g α))
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (nonvanishing_log_representation : ∀ α, Real.log (Q α) + Real.log (Q' α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    approximable_by_ball (approximation_data_field_sieve_construction.smul c (indicator_map Q' v ρ₀ (scaled_zmod_module ρ₀ J))) (sc.G ^ 2) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  have field_descent_to_polynomial : (10 : ℝ) ^ 5000 ≤ sc.T := eval2_homogeneous_scaling_compatible_embedding_lifting.1
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by norm_num) field_descent_to_polynomial
  set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with a_norm_sq
  have ha0 : 0 < a := Real.rpow_pos_of_pos valuation_subring_integral _
  have h_18 : a ^ 1000 = sc.T := by
    rw [a_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have hb : sc.T ^ (1 / 100 : ℝ) = a ^ 10 := by
    rw [a_norm_sq, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have h_entropy_bound_11 : 10 ^ 5 ≤ a := by
    by_contra hlt
    push_neg at hlt
    have h : a ^ 1000 < (10 ^ 5) ^ 1000 := pow_lt_pow_left₀ hlt ha0.le (by norm_num)
    rw [h_18, ← pow_mul] at h
    exact absurd field_descent_to_polynomial (not_le.2 h)
  have imaginary_part_inequality : 1 ≤ a := le_trans (by norm_num) h_entropy_bound_11
  have h_ideal_gen_prop : a ^ 1000 ≤ sc.G := by rw [h_18]; exact sc.t_upper_bound
  have hc0 : (0 : ℝ) ≤ c := c.2
  have h_delta_bound_3 : (0 : ℝ) ≤ ρ₀ := ρ₀.2
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_one_le_rho_2 : (r : ℝ) + ρ₀ ≤ a := by linarith
  obtain ⟨h_integrally_closed, h_clearable_product⟩ := polynomial_log_inequalities (K := (r : ℝ) + ρ₀) h_entropy_bound_11 h_ideal_gen_prop (by positivity) hr0 (by linarith) h_one_le_rho_2
  set S₁ : ℝ := 2 * a ^ 10 * sc.G with hS₁
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := le_trans (one_le_pow₀ imaginary_part_inequality) h_ideal_gen_prop
  have eval_sum_result : (10 : ℝ) ^ 50 ≤ a ^ 10 := by
    calc (10 : ℝ) ^ 50 = (10 ^ 5) ^ 10 := by norm_num
      _ ≤ a ^ 10 := pow_le_pow_left₀ (by norm_num) h_entropy_bound_11 10
  have h_a_pow_le_s : a ^ 10 ≤ S₁ := by
    have h := mul_le_mul_of_nonneg_left wronskian_valuation_bounds_2 (pow_nonneg ha0.le 10)
    rw [hS₁]
    nlinarith [pow_nonneg ha0.le 10]
  have hS1 : 10 ^ 9 ≤ S₁ := le_trans (by norm_num) (le_trans eval_sum_result h_a_pow_le_s)
  have main_implication : 1 ≤ S₁ := le_trans (by norm_num) hS1
  obtain ⟨ω, hω⟩ := exists_omega_ge_M ((S₁ ^ 9) ^ 140)
  have sieve_card_bound : parameter_constraints_predicate_height_bounds (S₁ ^ 9) S₁ (a ^ 10)⁻¹ :=
    { s_lower_bound_2 := le_trans (by norm_num) (le_trans hS1 (le_self_pow₀ main_implication (by norm_num)))
      h_height_lower_bound_2 := hS1
      s_one_le_s := le_self_pow₀ main_implication (by norm_num)
      s1_pow_eight_le_s := pow_le_pow_right₀ main_implication (by norm_num)
      delta_lower_bound := by
        rw [one_div]
        exact inv_anti₀ (by positivity) h_a_pow_le_s
      delta_le_one_3 := inv_le_one_of_one_le₀ (one_le_pow₀ imaginary_part_inequality)
      leaf_x := ⟨ω, hω⟩ }
  have hH : Real.log (∏ α, (Q α : ℝ)) ≤ a ^ 2 := by
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
    have hle : ∀ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), Real.log (Q α) ≤ a := by
      intro α _
      have h1 := nonvanishing_log_representation α
      have h2 : 0 ≤ Real.log (Q' α : ℝ) := Real.log_natCast_nonneg _
      linarith
    calc ∑ α, Real.log (Q α : ℝ) ≤ ∑ _α : Φ × Fin (r + 1), a := Finset.sum_le_sum hle
      _ = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * a := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ a * a := mul_le_mul_of_nonneg_right hnm ha0.le
      _ = a ^ 2 := by ring
  have h_decomp_6 := spectral_character_approximation.sieve_equidistribution.rational_approximation_2.main_approximation_existence_rational_approximation_2 eval2_homogeneous_scaling_compatible_embedding_lifting ρ₀ h_one_le_rho_2 J hnm
  rw [hb] at h_decomp_6
  have h_ratio_le_one_3 : matrix_word_data.shift_invariance_bounds (scaled_zmod_module ρ₀ J) (a ^ 10 * sc.G) (a ^ 10 * sc.G ^ 2) (1 / sc.T) := h_decomp_6
  have haS : a ≤ S₁ := le_trans (le_self_pow₀ imaginary_part_inequality (by norm_num)) h_a_pow_le_s
  have log_height_rational_bound := transformed_Y_entropy_bound (q' := Q') sieve_card_bound v ρ₀ (by linarith) imaginary_part_inequality haS hH h_integrally_closed h_clearable_product h_ratio_le_one_3
  have hca : (c : ℝ) ≤ a := by linarith
  have hS0 : 0 ≤ S₁ := le_trans zero_le_one main_implication
  have hε0 : 0 < (a ^ 10)⁻¹ := inv_pos.2 (by positivity)
  have t_inv_span_singleton : 1 / sc.T ≤ (a ^ 10)⁻¹ := by
    rw [← h_18, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ imaginary_part_inequality (by norm_num))
  have h_deg : 2 * ((r : ℝ) + (ρ₀ : ℝ)) + r + 3 ≤ 4 * a := by linarith
  have ho' : 1 / sc.T + (2 * ((r : ℝ) + (ρ₀ : ℝ)) + r + 3) * (a ^ 10)⁻¹ ≤ 5 * a * (a ^ 10)⁻¹ := by
    have h1 : (a ^ 10)⁻¹ ≤ a * (a ^ 10)⁻¹ := le_mul_of_one_le_left hε0.le imaginary_part_inequality
    have h2 := mul_le_mul_of_nonneg_right h_deg hε0.le
    linarith
  have h_sum_bound_3 : (a ^ 5)⁻¹ ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [← h_18, ← Real.rpow_natCast a 1000, ← Real.rpow_mul ha0.le, ← Real.rpow_natCast a 5,
      ← Real.rpow_neg ha0.le]
    apply Real.rpow_le_rpow_of_exponent_le imaginary_part_inequality
    norm_num
  have h5 : 5 * a ^ 2 * (a ^ 10)⁻¹ ≤ (a ^ 5)⁻¹ := by
    have e : 5 * a ^ 2 * (a ^ 10)⁻¹ = (5 / a ^ 3) * (a ^ 5)⁻¹ := by
      field_simp
    rw [e]
    have analytic_equiv_property_implication : 5 ≤ a ^ 3 := le_trans (by linarith) (le_self_pow₀ imaginary_part_inequality (by norm_num))
    have hq : 5 / a ^ 3 ≤ 1 := (div_le_one (by positivity)).2 analytic_equiv_property_implication
    exact mul_le_of_le_one_left (inv_nonneg.2 (by positivity)) hq
  have hd_one_one : 2 * a ^ 11 ≤ sc.G := by
    have e : a ^ 1000 = a ^ 11 * a ^ 989 := by ring
    have h2 : 2 ≤ a ^ 989 := le_trans (by linarith) (le_self_pow₀ imaginary_part_inequality (by norm_num))
    have h3 : 0 ≤ a ^ 11 := by positivity
    nlinarith
  intro X hX
  obtain ⟨y, hy, h_directed⟩ := log_height_rational_bound X hX
  refine ⟨c • y, (hy.range.smul c).mono ?_, ?_⟩
  · calc (c : ℝ) * _ ≤ (c : ℝ) * S₁ := mul_le_mul_of_nonneg_left h_integrally_closed hc0
      _ ≤ a * S₁ := mul_le_mul_of_nonneg_right hca hS0
      _ = (2 * a ^ 11) * sc.G := by rw [hS₁]; ring
      _ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_right hd_one_one (le_trans zero_le_one wronskian_valuation_bounds_2)
      _ = sc.G ^ 2 := by ring
  · show dist (c • y) (c • (indicator_map Q' v ρ₀ (scaled_zmod_module ρ₀ J)).Y X) ≤ zmod_equidistribution_main.sieve_decay_power sc 5
    rw [normed_smul_metric_space.dist_smul_nnreal]
    calc (c : ℝ) * dist y _ ≤ a * (5 * a * (a ^ 10)⁻¹) :=
          mul_le_mul hca (h_directed.trans ho') dist_nonneg ha0.le
      _ = 5 * a ^ 2 * (a ^ 10)⁻¹ := by ring
      _ ≤ (a ^ 5)⁻¹ := h5
      _ ≤ zmod_equidistribution_main.sieve_decay_power sc 5 := h_sum_bound_3

end spectral_character_approximation.sieve_equidistribution
