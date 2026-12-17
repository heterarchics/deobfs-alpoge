module
public import Proofs.sl2_approximation
public import Proofs.weighted_prime_exception_bound
public import Proofs.divisor_degree_bound
public import Proofs.approximation_within_radius
public import Proofs.matrix_null_vector_bounds
public import Proofs.projection_orth_decomp
public import Proofs.lift_construction_height_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A}

set_option maxHeartbeats 800000 in
open Classical in
theorem rat_approximation_main (hA : d.good_curve_structure 2000) (ω : prime_weight_structure) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1)
    {k : ℕ} (hk : 1 ≤ k) (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v w => parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 ≠ 0) {Hn : ℕ} (term_odirzr : 1 ≤ Hn)
    (hH : ∀ v, matrix_max_abs_entry (parameterized_level_map v) ≤ Hn) (nonvanishing_log_representation : Real.log Hn ≤ S) (hoff : ∀ v, parameterized_level_map v 0 1 ≠ 0)
    {u : A.M.F} (triple_y_one_one_y_inv : A.finite_step_range_condition u) {residue_subfield : ℝ} (hu : step_function_threshold_probabilistic_independence_bounds u residue_subfield) {t ρ₀ : ℝ} (ht : 1 ≤ t) (h_q_pow_le_rho : 1 ≤ ρ₀)
    {y : Fin k → A.M.F} {R : ℝ} {B : Fin k → ℝ} (hy : ∀ v, IsRat d (y v) R (B v))
    (step_bound : ∀ v a, u.step (a / t + ρ₀) ≤ (y v).step a ∧ (y v).step a ≤ u.step (a / t - ρ₀))
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ w, IsRat d w (k * (R + 3) + 2 * k)
        (∑ v, B v + 240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
          80 * (k * t) * (residue_subfield + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1))) ∧
      ω.weight_exception_sum_bound δ fun P => ∀ nd : Fin k → OnePoint (algebraic_closure_zmod P), Function.Injective nd →
        (∀ v, matrix_linear_form_apply (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0) → ∀ s : OnePoint (algebraic_closure_zmod P), s ∉ Set.range nd →
        (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).1 = 0 → ∀ z : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F,
          dist (A.field_map P w) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (A.field_map P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).step_mean| := by
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  have r_nonneg : 0 ≤ R := matrix_null_vector_bounds.implies_nonneg_matrix_null_vector_bounds (submodule_index_one A) (hy ⟨0, hk⟩).range
  have h_nonneg_47 : 0 ≤ residue_subfield := matrix_null_vector_bounds.implies_nonneg_matrix_null_vector_bounds (submodule_index_one A) hu
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  set R' : ℕ := ⌈R⌉₊ + 2 with r'_def_2
  have h_fourth_component_6 : R + 2 * 1 ≤ (R' : ℝ) := by
    have := Nat.le_ceil R
    rw [r'_def_2]
    push_cast
    linarith
  have p_adic_bound : (R' : ℝ) ≤ R + 3 := by
    have := Nat.ceil_lt_add_one r_nonneg
    rw [r'_def_2]
    push_cast
    linarith
  choose z h_approx_15 h_unit_modulation_2 h_fixed_point_3 h_choose_prop h_unit_cond h_choose_witness using
    fun v => rational_approximation_nearby hA (hy v) one_pos h_fourth_component_6
  simp only [mul_one] at h_choose_prop h_unit_cond h_choose_witness
  unfold approximates_within_radius at h_choose_witness
  have hzint : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R' := fun v => matrix_null_vector_bounds.rat_nat_ceil_bound (h_unit_modulation_2 v)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set nd : Fin k → OnePoint ℚ := fun v => matrix_null_vector_bounds.onePoint_from_matrix (parameterized_level_map v) with h_nd_def
  have hnd : ∀ v, matrix_linear_form_apply (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0 := fun v => matrix_null_vector_bounds.matrix_to_one_point_is_null_vector (parameterized_level_map v)
  have h_nd_injective_3 : Function.Injective nd := matrix_null_vector_bounds.onePoint_from_matrix_injective hap
  set Z : OnePoint ℚ → A.M.F := fun s => z (Function.invFun nd s) with z_def_4
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ v, Z (nd v) = z v := fun v => by simp only [z_def_4, Function.leftInverse_invFun h_nd_injective_3 v]
  set s₀ : OnePoint ℚ := ((0 : ℚ) : OnePoint ℚ) with s_zero_def
  have embed_pair_eq : matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s₀ = (0, 1) := rfl
  have shifted_map_ne_zero : ∀ v, parameterized_level_map v 0 0 * (0, 1).1 + parameterized_level_map v 0 1 * (0, 1).2 ≠ 0 := fun v => by simpa using hoff v
  obtain ⟨h_fund_domain_finite, h_probabilistic_independence_bounds, step_mean_bound_2, energy_minus_max_def, h_approx_sieve, coeff_gap, h_decomposition_result⟩ :=
    main_approximation_and_sieve_bound (p := (0, 1)) hA parameterized_level_map det_bound_divisibility hap hH (by simp [isCoprime_zero_left]) shifted_map_ne_zero nd hnd Z
      (fun v => by rw [one_point_weighted_sum_probabilistic_independence_bounds]; exact h_approx_15 v) (fun v => by rw [one_point_weighted_sum_probabilistic_independence_bounds]; exact hzint v) s₀ (by simp [embed_pair_eq])
  set F := scaled_approximation nd Z R' s₀ with h_theta_zero_linear
  let E : A.bounded_matrix_family k :=
    { g := fun v => matrix_map_int_to_ring ℚ (parameterized_level_map v)
      det := fun v => by
        have h := det_bound_divisibility v
        rw [Matrix.det_fin_two] at h
        rw [Matrix.det_fin_two]
        change ((parameterized_level_map v 0 0 : ℚ) * parameterized_level_map v 1 1 - parameterized_level_map v 0 1 * parameterized_level_map v 1 0) ≠ 0
        exact_mod_cast h.symm ▸ one_ne_zero
      reduced_matrix_construction := fun v w hvw => by
        change ((parameterized_level_map v 0 0 : ℚ) * parameterized_level_map w 0 1) ≠ parameterized_level_map v 0 1 * parameterized_level_map w 0 0
        intro e
        exact hap hvw (by exact_mod_cast sub_eq_zero.2 e)
      z := z
      R := fun _ => R'
      int := hzint
      parameterized_level_map := parameterized_level_map
      cast := fun _ => rfl
      one := det_bound_divisibility
      fin := h_approx_15
      H := Hn
      bound := hH }
  have eval_linear_fiber_at_infinity : E.twisted_all_steps_in_complement (0, 1) := by
    refine ⟨by simp, fun v => ?_⟩
    change (parameterized_level_map v 0 0 : ℚ) * 0 + (parameterized_level_map v 0 1 : ℚ) * 1 ≠ 0
    simpa using hoff v
  have hFE : F = E.support_pair (0, 1) := by
    rw [h_theta_zero_linear]
    unfold scaled_approximation
    rw [weighted_sum_via_enumeration E.tomatrix_step_function_data_structure _ Z R' nd (fun x => by simp) (fun v => hnd v) (fun v => (one_point_weighted_sum_probabilistic_independence_bounds v).symm)
      (fun v => le_rfl) s₀, embed_pair_eq]
    exact E.tomatrix_step_function_data_structure.step_id_on_valid eval_linear_fiber_at_infinity
  set t' : ℝ≥0 := ⟨t, by linarith⟩ with h_t_def_3
  have h_t_prime_eq_t : (t' : ℝ) = t := rfl
  have h_t_prime_ne_zero : t' ≠ 0 := by
    intro h
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    simp only [h_t_prime_eq_t, NNReal.coe_zero] at this
    linarith
  have height_of_finite_family_nonneg : 0 < t := by linarith
  set n_threshold : ℕ := ⌈t * ρ₀⌉₊ + 2 with ceil_threshold
  have h_linear_bound : t * ρ₀ + 2 ≤ (n_threshold : ℝ) := by
    have := Nat.le_ceil (t * ρ₀)
    rw [ceil_threshold]
    push_cast
    linarith
  have h_scaled_bound_2 : (n_threshold : ℝ) ≤ 2 * t * (ρ₀ + 1) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ t * ρ₀)
    rw [ceil_threshold]
    push_cast
    have := one_le_mul_of_one_le_of_one_le ht h_q_pow_le_rho
    linarith
  have reduce_polynomial_identity_to_S : ∀ a, (t' • u).step a = u.step (a / t) := fun a => step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_t_prime_ne_zero u a
  have hlo : ∀ v a, ((t' • u).translate_step (-(n_threshold : ℝ))).step a ≤ (E.z v).step a := by
    intro v a
    rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, reduce_polynomial_identity_to_S]
    refine le_trans (u.anti ?_) (le_trans (step_bound v (a + 2)).1 ((h_choose_witness v) a).1)
    have e : (a + 2) / t + ρ₀ = (a + 2 + t * ρ₀) / t := by field_simp
    rw [e, sub_neg_eq_add]
    exact div_le_div_of_nonneg_right (by linarith) height_of_finite_family_nonneg.le
  have hhi : ∀ v a, (E.z v).step a ≤ ((t' • u).translate_step (n_threshold : ℝ)).step a := by
    intro v a
    rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, reduce_polynomial_identity_to_S]
    refine le_trans ((h_choose_witness v) a).2 (le_trans (step_bound v (a - 2)).2 (u.anti ?_))
    have e : (a - 2) / t - ρ₀ = (a - 2 - t * ρ₀) / t := by field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) height_of_finite_family_nonneg.le
  have intro_3 := field_energy_bound d hk E eval_linear_fiber_at_infinity (u := t' • u) (R := t * residue_subfield) (ρ := n_threshold) (by rw [ceil_threshold]; omega)
    (triple_y_one_one_y_inv.smul t') (hu.smul t') hlo hhi
  have hn_ge_one : (1 : ℝ) ≤ Hn := by exact_mod_cast term_odirzr
  have one_le_bound_2 : (1 : ℝ) ≤ n_threshold := by linarith [mul_pos height_of_finite_family_nonneg (by linarith : (0 : ℝ) < ρ₀)]
  have hDF : d.D F ≤ ∑ v, B v + 240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
      80 * (k * t) * (residue_subfield + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    rw [hFE]
    refine intro_3.trans ?_
    have h1 : ∑ v, d.D (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => h_fixed_point_3 v
    have h_ceil_bound_15 : (k : ℝ) * n_threshold ≤ 2 * (k * t * (ρ₀ + 1)) :=
      calc (k : ℝ) * n_threshold ≤ k * (2 * t * (ρ₀ + 1)) := mul_le_mul_of_nonneg_left h_scaled_bound_2 transition_matrix_existence.le
        _ = 2 * (k * t * (ρ₀ + 1)) := by ring
    have hL : 0 ≤ Real.log (2 * (Hn : ℝ)) := Real.log_nonneg (by linarith)
    have h2 : 60 * ((k : ℝ) * n_threshold) ^ 2 * Real.log (2 * (E.H : ℝ)) ≤
        240 * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) := by
      change 60 * ((k : ℝ) * n_threshold) ^ 2 * Real.log (2 * (Hn : ℝ)) ≤ _
      have hsq : ((k : ℝ) * n_threshold) ^ 2 ≤ 4 * (k * t * (ρ₀ + 1)) ^ 2 := by
        have h0 : 0 ≤ (k : ℝ) * n_threshold := by positivity
        calc ((k : ℝ) * n_threshold) ^ 2 ≤ (2 * (k * t * (ρ₀ + 1))) ^ 2 := pow_le_pow_left₀ h0 h_ceil_bound_15 2
          _ = 4 * (k * t * (ρ₀ + 1)) ^ 2 := by ring
      have := mul_le_mul_of_nonneg_right hsq hL
      linarith
    have h3 : 80 * (k : ℝ) * (t * residue_subfield + 4 * n_threshold) * Real.log (24 * k * n_threshold) ≤
        80 * (k * t) * (residue_subfield + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
      have hpos : (0 : ℝ) < 24 * k * n_threshold := by positivity
      have h_log_nonneg_26 : Real.log (24 * k * n_threshold) ≤ Real.log (48 * (k * t) * (ρ₀ + 1)) :=
        Real.log_le_log hpos (by linarith)
      have h_log_nonneg_59 : 0 ≤ Real.log (24 * k * n_threshold) := Real.log_nonneg (by
        have := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk : (1 : ℝ) ≤ k) one_le_bound_2
        linarith)
      have ha : 0 ≤ (k : ℝ) * (t * residue_subfield + 4 * n_threshold) := by positivity
      have hb : (k : ℝ) * (t * residue_subfield + 4 * n_threshold) ≤ k * t * (residue_subfield + 8 * (ρ₀ + 1)) := by linarith
      calc 80 * (k : ℝ) * (t * residue_subfield + 4 * n_threshold) * Real.log (24 * k * n_threshold)
          = 80 * ((k : ℝ) * (t * residue_subfield + 4 * n_threshold)) * Real.log (24 * k * n_threshold) := by ring
        _ ≤ 80 * (k * t * (residue_subfield + 8 * (ρ₀ + 1))) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
          apply mul_le_mul (by linarith) h_log_nonneg_26 h_log_nonneg_59 (by positivity)
        _ = 80 * (k * t) * (residue_subfield + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by ring
    linarith
  have h_mean_2 : |F.step_mean| ≤ 2 * k := by
    rw [step_mean_bound_2]
    calc |∑ v, (Z (nd v)).step_mean| ≤ ∑ v, |(Z (nd v)).step_mean| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by rw [one_point_weighted_sum_probabilistic_independence_bounds]; exact h_unit_cond v
      _ = 2 * k := by simp [mul_comm]
  have hmono : ∀ {x : A.M.F} {r r' : ℝ}, step_function_threshold_probabilistic_independence_bounds x r → r ≤ r' → step_function_threshold_probabilistic_independence_bounds x r' := fun {x r r'} h hr =>
    ⟨top_unique (by rw [← h.1]; exact x.anti (by linarith)), fun a ha => h.2 a (by linarith)⟩
  have h_k_le_d : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left p_adic_bound transition_matrix_existence.le
  refine ⟨F.is_rat_of, ⟨h_fund_domain_finite.translate_step _, step_function_structure_entropy_decomposition_determinant.step_function_component_is_zero (submodule_index_one A) F, ?_, ?_⟩, ?_⟩
  · refine hmono (h_probabilistic_independence_bounds.translate_step (-F.step_mean)) ?_
    rw [abs_neg]
    linarith
  · have hc : d.D F.is_rat_of = d.D F := by simpa [step_function_structure_entropy_decomposition_determinant.is_rat_of] using d.degree_smul_scaling_height_and_prime_bounds_3 1 (-F.step_mean) F
    rw [hc]
    exact hDF
  set pair_equality_indicator := (Finset.univ : Finset (Fin k × Fin k)).filter (fun valuation_power_set_bound => valuation_power_set_bound.1 ≠ valuation_power_set_bound.2) with h_complex_sign
  set cr : Fin k × Fin k → ℤ := fun valuation_power_set_bound => parameterized_level_map valuation_power_set_bound.1 0 0 * parameterized_level_map valuation_power_set_bound.2 0 1 - parameterized_level_map valuation_power_set_bound.1 0 1 * parameterized_level_map valuation_power_set_bound.2 0 0 with h_basis_ext
  have hm1 := prime_weight_structure.weight_condition_finset_sum ω pair_equality_indicator (fun valuation_power_set_bound => Real.log |(cr valuation_power_set_bound : ℝ)| / ω.Λ)
    (fun valuation_power_set_bound P => ¬ ((P : ℕ) : ℤ) ∣ cr valuation_power_set_bound)
    fun valuation_power_set_bound hvw => matrix_null_vector_bounds.nondivisibility_ae ω (hap (Finset.mem_filter.1 hvw).2)
  have exponential_inverse_for_level_two := prime_weight_structure.weight_condition_finset_sum ω Finset.univ (fun v => Real.log |(parameterized_level_map v 0 1 : ℝ)| / ω.Λ)
    (fun v P => ¬ ((P : ℕ) : ℤ) ∣ parameterized_level_map v 0 1) fun v _ => matrix_null_vector_bounds.nondivisibility_ae ω (hoff v)
  have h_r_ne_zero : (0 : ℝ) < R' := by linarith
  set K := δ ^ 2 / (4 * k * R') with h_k_def_2
  have hK : 0 < K := by positivity
  have m_ge_three := prime_weight_structure.from_weighted_log_bound ω energy_minus_max_def h_approx_sieve hK (coeff_gap ω.S)
  have hm := prime_weight_structure.weight_exception_sum_bound.and_complexity ω (prime_weight_structure.weight_exception_sum_bound.and_complexity ω hm1 exponential_inverse_for_level_two) m_ge_three
  refine prime_weight_structure.weight_exception_sum_bound.mono ω hm ?_ ?_
  · have h_local_property : (k : ℝ) ≤ S := by nlinarith [mul_nonneg transition_matrix_existence.le r_nonneg]
    have h_k_times_r_le_s : (k : ℝ) * R' ≤ S := by linarith
    have hS1 : (1 : ℝ) ≤ S := by linarith
    have h_pow_le_pow_35 : S ^ 2 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have pow_le_pow_16 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have e1 : ∑ valuation_power_set_bound ∈ pair_equality_indicator, Real.log |(cr valuation_power_set_bound : ℝ)| / ω.Λ ≤ δ / 3 := by
      rw [← Finset.sum_div]
      apply matrix_null_vector_bounds.ratio_bound_X_over_Lambda hS hδ hΛ
      have hcard : (pair_equality_indicator.card : ℝ) ≤ S ^ 2 := by
        have h1 : pair_equality_indicator.card ≤ k * k := (Finset.card_filter_le _ _).trans (by simp)
        have h2 : (pair_equality_indicator.card : ℝ) ≤ k * k := by exact_mod_cast h1
        nlinarith
      calc ∑ valuation_power_set_bound ∈ pair_equality_indicator, Real.log |(cr valuation_power_set_bound : ℝ)| ≤ ∑ valuation_power_set_bound ∈ pair_equality_indicator, (1 + 2 * S) :=
            Finset.sum_le_sum fun valuation_power_set_bound hvw =>
              (matrix_null_vector_bounds.determinant_log_bound_matrix_null_vector_bounds term_odirzr (hH _) (hH _) (hap (Finset.mem_filter.1 hvw).2)).trans
                (by linarith)
        _ = pair_equality_indicator.card * (1 + 2 * S) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ S ^ 2 * (1 + 2 * S) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = S ^ 2 + 2 * S ^ 3 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith
    have e2 : ∑ v, Real.log |(parameterized_level_map v 0 1 : ℝ)| / ω.Λ ≤ δ / 3 := by
      rw [← Finset.sum_div]
      apply matrix_null_vector_bounds.ratio_bound_X_over_Lambda hS hδ hΛ
      calc ∑ v, Real.log |(parameterized_level_map v 0 1 : ℝ)| ≤ ∑ _v : Fin k, S :=
            Finset.sum_le_sum fun v _ => (matrix_null_vector_bounds.matrix_entry_log_bound (hH v) (hoff v)).trans nonvanishing_log_representation
        _ = k * S := by simp
        _ ≤ S * S := mul_le_mul_of_nonneg_right h_local_property hS0.le
        _ = S ^ 2 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have hD : ∑ v, d.D (Z (nd v)) ≤ S := by
      simp only [one_point_weighted_sum_probabilistic_independence_bounds]
      exact (Finset.sum_le_sum fun v _ => h_fixed_point_3 v).trans hB
    have k_r_pos : (0 : ℝ) < k * R' := mul_pos transition_matrix_existence h_r_ne_zero
    have l_pos : 0 ≤ Real.log (2 * Hn * k * R') := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h2 : (1 : ℝ) ≤ R' := by linarith
      have := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith : (1 : ℝ) ≤ 2 * Hn) h1) h2
      linarith
    have hL : Real.log (2 * Hn * k * R') ≤ 2 * S + 1 := by
      rw [show (2 : ℝ) * Hn * k * R' = (2 * Hn) * (k * R') by ring,
        Real.log_mul (by positivity) k_r_pos.ne', Real.log_mul (by norm_num) (by positivity)]
      have := Real.log_le_sub_one_of_pos k_r_pos
      linarith [Real.log_two_lt_d9]
    have hX : ∑ v, d.D (Z (nd v)) + 2000 * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤
        5000 * S ^ 3 := by
      have hsq : ((k : ℝ) * R') ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ k_r_pos.le h_k_times_r_le_s 2
      have h1 : ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤ S ^ 2 * (2 * S + 1) :=
        mul_le_mul hsq hL l_pos (by positivity)
      have hS2 : 100 * S ^ 2 ≤ S ^ 3 := by
        calc 100 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg S)
          _ = S ^ 3 := by ring
      have h_kernel_nonzero_3 : 100 * S ≤ S ^ 2 := by
        calc 100 * S ≤ S * S := mul_le_mul_of_nonneg_right hS hS0.le
          _ = S ^ 2 := by ring
      linarith
    have eval_rename_sum_inr_eq_aeval_map := matrix_null_vector_bounds.scaled_ratio_bound hS hδ hΛ k_r_pos h_k_times_r_le_s hX
    linarith
  · rintro P - ⟨⟨hP1, hP2⟩, h_theta⟩ bilinear_form_nondegenerate_on_S hinj height_bound_bilinear s hs hs1 off_diagonal_block
    have h_q_plus_one_bound : Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ parameterized_level_map v 0 0 * parameterized_level_map w 0 1 - parameterized_level_map v 0 1 * parameterized_level_map w 0 0 :=
      fun v w hvw => hP1 (v, w) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hvw⟩)
    have card_lower_bound_5 : ∀ v, ¬ ((P : ℕ) : ℤ) ∣ parameterized_level_map v 0 0 * (0, 1).1 + parameterized_level_map v 0 1 * (0, 1).2 := fun v => by
      simpa using hP2 v (Finset.mem_univ v)
    set h_inductive_2 : OnePoint (algebraic_closure_zmod P) → (A.res P).M.F := fun x => A.field_map P (z (Function.invFun bilinear_form_nondegenerate_on_S x))
      with h_max_ord_2
    have h_trace_eq_3 : ∀ v, h_inductive_2 (bilinear_form_nondegenerate_on_S v) = A.field_map P (Z (nd v)) := fun v => by
      simp only [h_max_ord_2, Function.leftInverse_invFun hinj v, one_point_weighted_sum_probabilistic_independence_bounds]
    have construction_bound := h_decomposition_result P h_q_plus_one_bound card_lower_bound_5 bilinear_form_nondegenerate_on_S height_bound_bilinear h_inductive_2 h_trace_eq_3 s (by simp [hs1])
    have hint : limit_of_frobenius_twists (P : ℕ) (Finset.univ.image bilinear_form_nondegenerate_on_S) h_inductive_2 s = scaled_approximation bilinear_form_nondegenerate_on_S h_inductive_2 R' s := by
      unfold scaled_approximation
      refine zeta_equals_partial_zeta_bounded (P : ℕ) _ h_inductive_2 s fun x hx => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      rw [h_trace_eq_3, one_point_weighted_sum_probabilistic_independence_bounds]
      exact matroid_structure_entropy_decomposition_determinant_3.preserved_under_submodule_elimination_and_entropy_4 P (hzint v)
    have moller_column_decomposition : dist (A.field_map P F) (scaled_approximation bilinear_form_nondegenerate_on_S h_inductive_2 R' s) ≤ δ := by
      have hlt : 4 * k * R' * energy_minus_max_def P < δ ^ 2 := by
        have h := h_theta
        rw [h_k_def_2, lt_div_iff₀ (by positivity)] at h
        linarith
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt h_delta_nonneg_3.le two_ne_zero
      linarith
    set G := limit_of_frobenius_twists (P : ℕ) (Finset.univ.image bilinear_form_nondegenerate_on_S) off_diagonal_block s with h_zero_2
    have modular_difference_expression_derivative : dist (scaled_approximation bilinear_form_nondegenerate_on_S h_inductive_2 R' s) G ≤ ∑ v, dist (A.field_map P (y v)) (off_diagonal_block (bilinear_form_nondegenerate_on_S v)) + 2 * k := by
      rw [← hint]
      refine (sum_dist_le_sum_dist (P : ℕ) _ h_inductive_2 off_diagonal_block s).trans ?_
      rw [Finset.sum_image fun v _ w _ h => hinj h]
      calc ∑ v, dist (h_inductive_2 (bilinear_form_nondegenerate_on_S v)) (off_diagonal_block (bilinear_form_nondegenerate_on_S v)) ≤ ∑ v, (dist (A.field_map P (y v)) (off_diagonal_block (bilinear_form_nondegenerate_on_S v)) + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [h_trace_eq_3, one_point_weighted_sum_probabilistic_independence_bounds]
            have h1 := restriction_is_contraction P (z v) (y v)
            have h2 := dist_triangle (A.field_map P (z v)) (A.field_map P (y v)) (off_diagonal_block (bilinear_form_nondegenerate_on_S v))
            linarith [h_choose_prop v]
        _ = ∑ v, dist (A.field_map P (y v)) (off_diagonal_block (bilinear_form_nondegenerate_on_S v)) + 2 * k := by
            rw [Finset.sum_add_distrib]
            simp [mul_comm]
    have h_weight_lower_bnd : G.step_mean = ∑ v, (off_diagonal_block (bilinear_form_nondegenerate_on_S v)).step_mean := by
      rw [h_zero_2, sum_component, Finset.sum_image fun v _ w _ h => hinj h]
    have h_mul_le_mul_6 : top_val ((A.res P).M.Sub Unit) = 1 := (A.res P).mass
    rw [Lift.lift_proj_commutes]
    calc dist (A.field_map P F).is_rat_of G ≤ dist (A.field_map P F).is_rat_of G.is_rat_of + dist G.is_rat_of G := dist_triangle _ _ _
      _ ≤ dist (A.field_map P F) G + |G.step_mean| :=
          add_le_add (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist h_mul_le_mul_6 _ _) (le_of_eq (Lift.dist_eq_abs_val h_mul_le_mul_6 G))
      _ ≤ dist (A.field_map P F) (scaled_approximation bilinear_form_nondegenerate_on_S h_inductive_2 R' s) + dist (scaled_approximation bilinear_form_nondegenerate_on_S h_inductive_2 R' s) G + |G.step_mean| := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ _ := by
          rw [h_weight_lower_bnd]
          linarith

end additive_combinatorics_sieve
