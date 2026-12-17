module
public import Proofs.weighted_average_construction
public import Proofs.sieve_hypothesis_bundle
public import Proofs.sieve_equidistribution_estimate
public import Proofs.weighted_integral_cone
public import Proofs.product_barycenter_decomposition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.weighted_average_construction_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

theorem smul_scaling_weighted_integral_smul_bounds (n : ℕ) (c d : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    weighted_integral_sum_additive_combinatorics_sieve n (c • a) (d • b) = (c : ℝ) * d * weighted_integral_sum_additive_combinatorics_sieve n a b := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem smul_commutes_with (c : ℝ≥0) (P : grid_function_type) (h η : ℝ) : (c • P).iterative_join h η = c • P.iterative_join h η := by
  funext j μ
  by_cases hμ : 0 < μ <;> simp [grid_function_type.iterative_join, hμ]

theorem dist_scaled_Y_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc q a) (J' : w.field_sieve_data sc q b) (c d : ℝ≥0) (hcd : c • a = d • b) {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) :
    dist (c • J.Y X) (d • J'.Y X) ≤ ((c : ℝ) + d) * Real.sqrt (100 * sc.e * sc.T) := by
  have h1 := J.squared_norm_approx_error_bound w hX
  have h2 := J'.squared_norm_approx_error_bound w hX
  have h3 := J.cross_inner_product_approx w J' hX
  set E := 100 * sc.e * sc.T with hE
  have h_e_eq_zero : 0 ≤ E := by
    have := sc.chain_edge_lengths_positive
    have : (0 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
    positivity
  have hG : (c : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n a a + (d : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n b b -
      2 * (c * d * weighted_integral_sum_additive_combinatorics_sieve sc.n a b) = 0 := by
    have e1 : (c : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n a a = weighted_integral_sum_additive_combinatorics_sieve sc.n (c • a) (c • a) := by
      rw [smul_scaling_weighted_integral_smul_bounds]; ring
    have e2 : (d : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n b b = weighted_integral_sum_additive_combinatorics_sieve sc.n (d • b) (d • b) := by
      rw [smul_scaling_weighted_integral_smul_bounds]; ring
    have eval_rename_sum_inr_eq_aeval_map : (c : ℝ) * d * weighted_integral_sum_additive_combinatorics_sieve sc.n a b = weighted_integral_sum_additive_combinatorics_sieve sc.n (c • a) (d • b) := by
      rw [smul_scaling_weighted_integral_smul_bounds]
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map, hcd]
    ring
  have modular_difference_expression_derivative : dist (c • J.Y X) (d • J'.Y X) ^ 2 =
      (c : ℝ) ^ 2 * norm_from_origin (J.Y X) ^ 2 + (d : ℝ) ^ 2 * norm_from_origin (J'.Y X) ^ 2 - 2 * (c * d * inner_product_form (J.Y X) (J'.Y X)) := by
    have hip : inner_product_form (c • J.Y X) (d • J'.Y X) = c * d * inner_product_form (J.Y X) (J'.Y X) := by
      rw [smul_invariant_dist]
    rw [← hip]
    unfold inner_product_form
    rw [norm_smul_nnreal, norm_smul_nnreal]
    ring
  have hc0 : (0 : ℝ) ≤ c := c.2
  have moller_character_formula : (0 : ℝ) ≤ d := d.2
  have hb1 := abs_le.1 h1
  have hb2 := abs_le.1 h2
  have h_growth_bound_13 := abs_le.1 h3
  have hsq : dist (c • J.Y X) (d • J'.Y X) ^ 2 ≤ (((c : ℝ) + d) * Real.sqrt E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h_e_eq_zero, modular_difference_expression_derivative]
    have ceiling_quotient_formula : (c : ℝ) ^ 2 * norm_from_origin (J.Y X) ^ 2 ≤ (c : ℝ) ^ 2 * (weighted_integral_sum_additive_combinatorics_sieve sc.n a a + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have degree_formula_local_embedding_approximation : (d : ℝ) ^ 2 * norm_from_origin (J'.Y X) ^ 2 ≤ (d : ℝ) ^ 2 * (weighted_integral_sum_additive_combinatorics_sieve sc.n b b + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have unit_shift_lemma : (c : ℝ) * d * (weighted_integral_sum_additive_combinatorics_sieve sc.n a b - E) ≤ c * d * inner_product_form (J.Y X) (J'.Y X) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0 moller_character_formula)
    nlinarith [hG]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (add_nonneg hc0 moller_character_formula) (Real.sqrt_nonneg _))
    (by norm_num)).1 hsq

theorem main_approximation_existence_weighted_average_construction : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {Q : ℕ} [NeZero Q],
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    h_real_value ≤ Real.log Q → Real.log Q ≤ US →
    ∀ J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc Q ((compute_weighted_sum (β := β) h η k₀ x).iterative_join h η),
      ∃ h_approx_field : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc Q ((weighted_average_construction h η β r k₀ x).iterative_join h η),
        corner_distance_structure (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
          (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) h_approx_field)
          ((total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r))) := by
  refine ⟨3, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc Q _ hN hR hlo bound_monotone_exponent J
  have h_approx_field : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc Q ((weighted_average_construction h η β r k₀ x).iterative_join h η) := fun x =>
    Classical.choice ((hR.theorem_sieve_with_prime_q0 _ (weight_construction_from_element hN x)).1 Q hlo bound_monotone_exponent)
  refine ⟨h_approx_field, fun X hX => ?_⟩
  set ρ : ℝ≥0 := (total_step_count β r : ℝ≥0) with h_rho_def_2
  set tau_to_symplectic : integral_section_main Φ β r → ℝ≥0 := fun x => ((ceiling_step_count β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + (2 * r : ℝ≥0) with hcx
  have hX' : uniform_random_variable fun o (x : integral_section_main Φ β r) => (fun x o => X o x) x o := hX
  obtain ⟨hu, hI⟩ := indep_pi_iff.1 hX'
  have h_r_bound_le_qy : (approximation_data_field_sieve_construction.smul ρ (approximation_data_field_sieve_construction.iInf_mem_x fun x => (J x).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X =
      span_of_finset_pairwise Finset.univ fun x => ρ • (J x).Y fun o => X o x := by
    show ρ • span_of_finset_pairwise _ _ = _
    rw [convex_finset_sum_and_digit_independence.scalar_mul_sum_commutes]
    rfl
  have h_bound_plus_kappa : (sieve_equidistribution.scaled_zmod_module (2 * r : ℝ≥0) h_approx_field).Y X = span_of_finset_pairwise Finset.univ fun x => tau_to_symplectic x • (h_approx_field x).Y fun o => X o x := rfl
  rw [h_r_bound_le_qy, h_bound_plus_kappa]
  have hfx : ∀ (x : integral_section_main Φ β r) (t : ℝ≥0) (y : w.A.M.F), stabilizer_of_coloring (fun o => X o x) y → y.step_mean = 0 →
      stabilizer_of_coloring (fun o => X o x) (t • y) ∧ (t • y).step_mean = 0 := fun x t y hy hm =>
    ⟨(fixed_set_of_cocycle_nonempty_closed _).1.smul t _ hy, by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hm, mul_zero]⟩
  obtain ⟨hd, -, -⟩ := product_dist_and_barycenter w.A hI (x := fun x => ρ • (J x).Y fun o => X o x)
    (x' := fun x => tau_to_symplectic x • (h_approx_field x).Y fun o => X o x)
    (fun x => hfx x ρ _ ((J x).fix _ (hu x)) ((J x).mean _ (hu x)))
    (fun x => hfx x (tau_to_symplectic x) _ ((h_approx_field x).fix _ (hu x)) ((h_approx_field x).mean _ (hu x)))
  set E : ℝ := 100 * sc.e * sc.T with hE
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_e_eq_zero : 0 ≤ E := by have := sc.chain_edge_lengths_positive; positivity
  have h_delta_bound_3 : (0 : ℝ) ≤ ρ := ρ.2
  have tau_le_rho : ∀ x, (tau_to_symplectic x : ℝ) ≤ ρ := by
    intro x
    have hle : tau_to_symplectic x ≤ ρ := by
      rw [hcx, h_rho_def_2]
      dsimp only
      unfold total_step_count
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      gcongr
      exact_mod_cast Nat.sub_le _ _
    exact_mod_cast hle
  have bound_holds : ∀ x, dist (ρ • (J x).Y fun o => X o x) (tau_to_symplectic x • (h_approx_field x).Y fun o => X o x) ≤ 2 * ρ * Real.sqrt E := by
    intro x
    have hrel : ρ • (compute_weighted_sum (β := β) h η k₀ x).iterative_join h η = tau_to_symplectic x • (weighted_average_construction h η β r k₀ x).iterative_join h η := by
      rw [← smul_commutes_with, ← smul_commutes_with, scalar_multiple_identity hN x]
    refine (dist_scaled_Y_bound (J x) (h_approx_field x) ρ (tau_to_symplectic x) hrel (hu x)).trans ?_
    have := tau_le_rho x
    have := Real.sqrt_nonneg E
    nlinarith
  have hsum : ∑ x, dist (ρ • (J x).Y fun o => X o x) (tau_to_symplectic x • (h_approx_field x).Y fun o => X o x) ^ 2 ≤
      (Fintype.card (integral_section_main Φ β r) : ℝ) * (2 * ρ * Real.sqrt E) ^ 2 := by
    have : ∀ x ∈ (Finset.univ : Finset (integral_section_main Φ β r)),
        dist (ρ • (J x).Y fun o => X o x) (tau_to_symplectic x • (h_approx_field x).Y fun o => X o x) ^ 2 ≤ (2 * ρ * Real.sqrt E) ^ 2 :=
      fun x _ => pow_le_pow_left₀ dist_nonneg (bound_holds x) 2
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have he : sc.e ≤ (sc.T ^ 3)⁻¹ := by exact_mod_cast hR.env.linear_log_cubic_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_e_bounded : E ≤ 100 / sc.T ^ 2 := by
    rw [hE]
    have h1 : sc.e * sc.T ≤ (sc.T ^ 3)⁻¹ * sc.T := mul_le_mul_of_nonneg_right he valuation_subring_integral.le
    have h2 : (sc.T ^ 3)⁻¹ * sc.T = 1 / sc.T ^ 2 := by field_simp
    rw [h2] at h1
    have : 100 * sc.e * sc.T = 100 * (sc.e * sc.T) := by ring
    rw [this, div_eq_mul_one_div 100]
    linarith
  have h_witness_2 : Real.sqrt E ≤ 10 / sc.T := by
    rw [Real.sqrt_le_left (by positivity)]
    calc E ≤ 100 / sc.T ^ 2 := h_e_bounded
      _ = (10 / sc.T) ^ 2 := by ring
  set t := sc.T ^ (1 / 3 : ℝ) with ht
  have height_of_finite_family_nonneg : 0 < t := Real.rpow_pos_of_pos valuation_subring_integral _
  have max_coefficient_norm : t ^ 3 = sc.T := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    norm_num
  have t_lower_bound_6 : 20 ≤ t := by
    by_contra hlt
    push Not at hlt
    have : t ^ 3 < 20 ^ 3 := pow_lt_pow_left₀ hlt height_of_finite_family_nonneg.le (by norm_num)
    have h2 : (20 : ℝ) ^ 3 ≤ 10 ^ 5000 :=
      (show (20 : ℝ) ^ 3 ≤ 10 ^ 4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h1 : (20 : ℝ) ^ 3 ≤ sc.T := h2.trans hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
    linarith
  have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 1 = t⁻¹ := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [ht, ← Real.rpow_neg valuation_subring_integral.le]
    norm_num
  have h_one_le_pow_11 : 2 * Real.sqrt E ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by
    rw [h_sum_bound_3]
    have h1 : 2 * Real.sqrt E ≤ 20 / sc.T := by
      have : (20 : ℝ) / sc.T = 2 * (10 / sc.T) := by ring
      linarith
    refine h1.trans ?_
    rw [← max_coefficient_norm, div_le_iff₀ (by positivity)]
    have e : t⁻¹ * t ^ 3 = t ^ 2 := by field_simp
    rw [e]
    nlinarith
  have omega1_relation : (0 : ℝ) ≤ Fintype.card (integral_section_main Φ β r) := by positivity
  have hfin : dist (span_of_finset_pairwise Finset.univ fun x => ρ • (J x).Y fun o => X o x)
      (span_of_finset_pairwise Finset.univ fun x => tau_to_symplectic x • (h_approx_field x).Y fun o => X o x) ^ 2 ≤
      ((total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r))) ^ 2 := by
    rw [hd]
    refine hsum.trans ?_
    have hρr : (ρ : ℝ) = total_step_count β r := by simp [h_rho_def_2]
    have hk : (2 * ρ * Real.sqrt E) ^ 2 ≤ ((ρ : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1) ^ 2 := by
      have : 0 ≤ 2 * (ρ : ℝ) * Real.sqrt E := by positivity
      refine pow_le_pow_left₀ this ?_ 2
      nlinarith
    have e : ((total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r))) ^ 2 =
        (Fintype.card (integral_section_main Φ β r) : ℝ) * ((ρ : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt omega1_relation, hρr]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hk omega1_relation
  have hr0 : 0 ≤ (total_step_count β r : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 1 * Real.sqrt (Fintype.card (integral_section_main Φ β r)) := by
    have : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by rw [h_sum_bound_3]; positivity
    positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hr0 (by norm_num)).1 hfin

end spectral_character_approximation.main_sieve_estimate.weighted_average_construction_2
