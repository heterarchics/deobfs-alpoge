module
public import Proofs.field_galois_approx
public import Proofs.weighted_prime_exception_bound
public import Proofs.field_energy_bound
public import Proofs.rational_approx_nearby
public import Proofs.matrix_null_vector_bounds
public import Proofs.projection_orth_decomp
public import Proofs.lift_construction_height_bound
public import Proofs.projection_contraction_props
public import Proofs.reduction_modulo_prime_power
public import Proofs.one_point_injectivity
public import Proofs.house_determinant_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


set_option maxHeartbeats 800000 in
open Classical in
theorem rat_approximation_main (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) {S δ : ℝ} (hS : 100 ≤ S) (hω : w.tendsto_to_zero_transverse_tendsto ω)
    (hc : w.supported_by_K_only ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {k : ℕ} (hk : 1 ≤ k)
    (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) (𝓞 L)) (det_bound_divisibility : ∀ v, (parameterized_level_map v).det = 1)
    (hap : Pairwise fun v v' => parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0 ≠ 0) {Hn : ℕ} (term_odirzr : 1 ≤ Hn)
    (hH : ∀ v i j, NumberField.house ((parameterized_level_map v i j : 𝓞 L) : L) ≤ Hn) (nonvanishing_log_representation : Real.log Hn ≤ S)
    (hoff : ∀ v, parameterized_level_map v 0 1 ≠ 0) {u : w.W.M.F} (triple_y_one_one_y_inv : w.finite_step_range_condition u) {residue_subfield : ℝ} (hu : step_function_threshold_probabilistic_independence_bounds u residue_subfield) {t ρ₀ : ℝ}
    (ht : 1 ≤ t) (h_q_pow_le_rho : 1 ≤ ρ₀) {y : Fin k → w.W.M.F} {R : ℝ} {B : Fin k → ℝ}
    (hy : ∀ v, w.IsRat (y v) R (B v))
    (step_bound : ∀ v a, u.step (a / t + ρ₀) ≤ (y v).step a ∧ (y v).step a ≤ u.step (a / t - ρ₀))
    (hρ : (k : ℝ) * (R + 3) ≤ S) (hB : ∑ v, B v ≤ S) (hΛ : S ^ 20 ≤ ω.Λ) :
    ∃ x, w.IsRat x (k * (R + 3) + 2 * k)
        (∑ v, B v + 4 * w.supported_by_K_only * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
          w.supported_by_K_only * (k * t) * (residue_subfield + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1))) ∧
      ω.weight_exception_sum_bound δ fun P => ∀ hP : P ∈ w.multiplicative_submultiplicative, ∀ nd : Fin k → OnePoint (algebraic_closure_zmod P), Function.Injective nd →
        (∀ v, linear_form_apply_field_galois_approximation (w.ι P hP) (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0) → ∀ s : OnePoint (algebraic_closure_zmod P),
        s ∉ Set.range nd → (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).1 = 0 → ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F,
          dist (w.residual_map P x) (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ≤
            ∑ v, dist (w.residual_map P (y v)) (z (nd v)) + 2 * k + δ + |∑ v, (z (nd v)).step_mean| := by
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  have threshold_bound_2 : top_val (w.W.M.Sub Unit) = 1 := by rw [finite_strict_complete_distance.val_eq_M_val]; exact w.W.mass
  have r_nonneg : 0 ≤ R := matrix_null_vector_bounds.implies_nonneg_matrix_null_vector_bounds threshold_bound_2 (hy ⟨0, hk⟩).range
  have h_nonneg_47 : 0 ≤ residue_subfield := matrix_null_vector_bounds.implies_nonneg_matrix_null_vector_bounds threshold_bound_2 hu
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have spec_map_comp_eq : 0 ≤ w.supported_by_K_only := by linarith [w.entropy_admissible.hundred]
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card w.D := by positivity
  have h_sum_in_span : (Fintype.card w.D : ℝ) ≤ S := w.card_D_le_bound.trans hc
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
    fun v => rational_approximation_nearby w (hy v) one_pos h_fourth_component_6
  simp only [mul_one] at h_choose_prop h_unit_cond h_choose_witness
  unfold approximates_within_radius at h_choose_witness
  have hzint : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (z v) R' := fun v => matrix_null_vector_bounds.rat_nat_ceil_bound (h_unit_modulation_2 v)
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  set nd : Fin k → OnePoint L := fun v => one_point_from_matrix.onePoint_from_matrix (algebraMap (𝓞 L) L) (parameterized_level_map v) with h_nd_def
  have hnd : ∀ v, linear_form_apply_field_galois_approximation (algebraMap (𝓞 L) L) (parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0 := fun v =>
    one_point_from_matrix.onePoint_from_matrix_kills_row _ (parameterized_level_map v)
  have h_nd_injective_3 : Function.Injective nd := one_point_from_matrix.onePoint_from_matrix_injective hap
  set Z : OnePoint L → w.W.M.F := fun s => z (Function.invFun nd s) with z_def_4
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ v, Z (nd v) = z v := fun v => by simp only [z_def_4, Function.leftInverse_invFun h_nd_injective_3 v]
  set s₀ : OnePoint L := ((0 : L) : OnePoint L) with s_zero_def
  have embed_pair_eq : matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s₀ = (0, 1) := rfl
  have shifted_map_ne_zero : ∀ v, parameterized_level_map v 0 0 * (0, 1).1 + parameterized_level_map v 0 1 * (0, 1).2 ≠ 0 := fun v => by simpa using hoff v
  have hn_ge_one : (1 : ℝ) ≤ Hn := by exact_mod_cast term_odirzr
  have height_bound_with_discriminant_height_and_lattice_definitions : NumberField.house (((0 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp only [map_zero, ZeroMemClass.coe_zero, this]
    positivity
  have norm_le_one_2 : NumberField.house (((1 : 𝓞 L) : L)) ≤ Hn := by
    have := NumberField.house_intCast (K := L) 1
    simp only [Int.cast_one, abs_one] at this
    have e1 : ((1 : 𝓞 L) : L) = 1 := map_one (algebraMap (𝓞 L) L)
    rw [e1, this]
    exact_mod_cast term_odirzr
  have hcop : IsCoprime ((0, 1) : 𝓞 L × 𝓞 L).1 ((0, 1) : 𝓞 L × 𝓞 L).2 := isCoprime_zero_left.2 isUnit_one
  obtain ⟨h_fund_domain_finite, h_probabilistic_independence_bounds, step_mean_bound_2, energy_minus_max_def, h_approx_sieve, coeff_gap, h_decomposition_result⟩ :=
    main_approximation_and_sieve_bound w (p := (0, 1)) parameterized_level_map det_bound_divisibility hap term_odirzr hH hcop height_bound_with_discriminant_height_and_lattice_definitions norm_le_one_2 shifted_map_ne_zero nd hnd Z
      (fun v => by rw [one_point_weighted_sum_probabilistic_independence_bounds]; exact h_approx_15 v) (fun v => by rw [one_point_weighted_sum_probabilistic_independence_bounds]; exact hzint v) s₀ (by simp [embed_pair_eq])
  set F := scaled_approximation nd Z R' s₀ with h_theta_zero_linear
  let E : w.matrix_family_structure k :=
    { build_diophantine_approx_data w parameterized_level_map det_bound_divisibility hap z R' hzint with
      parameterized_level_map := parameterized_level_map
      cast := fun _ => rfl
      one := det_bound_divisibility
      fin := h_approx_15
      H := Hn
      one_le := term_odirzr
      bound := hH }
  have eval_linear_fiber_at_infinity : E.twisted_all_steps_in_complement (0, 1) := by
    have h := coprime_pair_in_kernel w det_bound_divisibility hap hcop shifted_map_ne_zero z R' hzint
    simpa using h
  have hFE : F = E.support_pair (0, 1) := by
    have h := fibonacci_eval_on_kernel_vector w det_bound_divisibility hap hcop shifted_map_ne_zero (nd := nd) (fun v => hnd v) (N := Finset.univ.image nd)
      (fun u => by simp) Z (R := R') (fun v => by rw [one_point_weighted_sum_probabilistic_independence_bounds]; exact hzint v) (s := s₀) (by simp [embed_pair_eq])
    rw [h_theta_zero_linear]
    unfold scaled_approximation
    rw [h]
    have key : ∀ (y₁ : Fin k → w.W.M.F) (h₁ : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y₁ v) R'), y₁ = z →
        (build_diophantine_approx_data w parameterized_level_map det_bound_divisibility hap y₁ R' h₁).support_pair (((0 : 𝓞 L) : L), ((1 : 𝓞 L) : L)) = E.support_pair (0, 1) := by
      rintro y₁ h₁ rfl
      simp only [map_zero, map_one, ZeroMemClass.coe_zero, OneMemClass.coe_one]
      rfl
    exact key _ _ (funext one_point_weighted_sum_probabilistic_independence_bounds)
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
  have finite_step_range : w.finite_step_range_condition (t' • u) := by
    refine ⟨triple_y_one_one_y_inv.1.subset ?_, fun a => ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨a / t, (reduce_polynomial_identity_to_S a).symm⟩
    · rw [reduce_polynomial_identity_to_S]
      exact triple_y_one_one_y_inv.2 _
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
  have intro_3 := field_energy_bound w hk E eval_linear_fiber_at_infinity (u := t' • u) (R := t * residue_subfield) (ρ := n_threshold) (by rw [ceil_threshold]; omega)
    finite_step_range (hu.smul t') hlo hhi
  have hDF : w.rat_integral_def F ≤ ∑ v, B v + 4 * w.supported_by_K_only * (k * t * (ρ₀ + 1)) ^ 2 * Real.log (2 * Hn) +
      w.supported_by_K_only * (k * t) * (residue_subfield + 8 * (ρ₀ + 1)) * Real.log (48 * (k * t) * (ρ₀ + 1)) := by
    rw [hFE]
    refine intro_3.trans ?_
    have h1 : ∑ v, w.rat_integral_def (E.z v) ≤ ∑ v, B v := Finset.sum_le_sum fun v _ => h_fixed_point_3 v
    have h2 := house_determinant_bounds.log_bound_inequality_house_determinant_bounds (c := w.supported_by_K_only) (k := (k : ℝ)) (residue_subfield := residue_subfield) (Hn := (Hn : ℝ)) spec_map_comp_eq
      (by exact_mod_cast hk) ht h_q_pow_le_rho h_nonneg_47 hn_ge_one h_linear_bound h_scaled_bound_2
    change _ + w.supported_by_K_only * ((k : ℝ) * n_threshold) ^ 2 * Real.log (2 * (Hn : ℝ)) +
      w.supported_by_K_only * k * (t * residue_subfield + 4 * n_threshold) * Real.log (24 * k * n_threshold) ≤ _
    linarith
  have h_mean_2 : |F.step_mean| ≤ 2 * k := by
    rw [step_mean_bound_2]
    calc |∑ v, (Z (nd v)).step_mean| ≤ ∑ v, |(Z (nd v)).step_mean| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 : ℝ) := Finset.sum_le_sum fun v _ => by rw [one_point_weighted_sum_probabilistic_independence_bounds]; exact h_unit_cond v
      _ = 2 * k := by simp [mul_comm]
  have h_k_le_d : (k : ℝ) * R' ≤ k * (R + 3) := mul_le_mul_of_nonneg_left p_adic_bound transition_matrix_existence.le
  refine ⟨F.is_rat_of, (Ext.IsRat.is_rat_of h_fund_domain_finite h_probabilistic_independence_bounds).mono (by linarith) hDF, ?_⟩
  set pair_equality_indicator := (Finset.univ : Finset (Fin k × Fin k)).filter (fun valuation_power_set_bound => valuation_power_set_bound.1 ≠ valuation_power_set_bound.2) with h_complex_sign
  set cr : Fin k × Fin k → 𝓞 L := fun valuation_power_set_bound => parameterized_level_map valuation_power_set_bound.1 0 0 * parameterized_level_map valuation_power_set_bound.2 0 1 - parameterized_level_map valuation_power_set_bound.1 0 1 * parameterized_level_map valuation_power_set_bound.2 0 0 with h_basis_ext
  have h_one_le_two_hn_sq : (1 : ℝ) ≤ 2 * (Hn : ℝ) ^ 2 := by nlinarith
  have hm1 := prime_weight_structure.weight_condition_finset_sum ω pair_equality_indicator (fun _ => (Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2) / ω.Λ)
    (fun valuation_power_set_bound P => ∀ hP : P ∈ w.multiplicative_submultiplicative, w.ι P hP (cr valuation_power_set_bound) ≠ 0)
    fun valuation_power_set_bound hvw => w.nonvanishing_bound_field_sieve_construction hω (hap (Finset.mem_filter.1 hvw).2)
      (house_determinant_bounds.house_2x2_determinant_bound (hH valuation_power_set_bound.1) (hH valuation_power_set_bound.2)) h_one_le_two_hn_sq
  have exponential_inverse_for_level_two := prime_weight_structure.weight_condition_finset_sum ω Finset.univ (fun _ => (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ)
    (fun v P => ∀ hP : P ∈ w.multiplicative_submultiplicative, w.ι P hP (parameterized_level_map v 0 1) ≠ 0) fun v _ => w.nonvanishing_bound_field_sieve_construction hω (hoff v) (hH v 0 1) hn_ge_one
  have h_r_ne_zero : (0 : ℝ) < R' := by linarith
  set K := δ ^ 2 / (4 * k * R') with h_k_def_2
  have hK : 0 < K := by positivity
  have m_ge_three := w.counting_bound_main hω energy_minus_max_def h_approx_sieve coeff_gap hK
  have hm := prime_weight_structure.weight_exception_sum_bound.and_complexity ω (prime_weight_structure.weight_exception_sum_bound.and_complexity ω hm1 exponential_inverse_for_level_two) m_ge_three
  refine prime_weight_structure.weight_exception_sum_bound.mono ω hm ?_ ?_
  · have h_local_property : (k : ℝ) ≤ S := by nlinarith [mul_nonneg transition_matrix_existence.le r_nonneg]
    have h_k_times_r_le_s : (k : ℝ) * R' ≤ S := by linarith
    have hS1 : (1 : ℝ) ≤ S := by linarith
    have h_pow_le_pow_35 : S ^ 2 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have pow_le_pow_16 : S ^ 3 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_pow_nonneg_12 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    have h_log_nonneg_66 : 0 ≤ Real.log (Hn   : ℝ) := Real.log_nonneg hn_ge_one
    have h_log_two_nonneg : Real.log (2 * (Hn  : ℝ) ^ 2) ≤ 1 + 2 * S := by
      rw [Real.log_mul (by norm_num)  (by positivity), Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have log_two_nonneg_2 : 0 ≤ Real.log (2    * (Hn : ℝ) ^ 2) := Real.log_nonneg h_one_le_two_hn_sq
    have e1 : ∑ h_sum_bound_28 ∈ pair_equality_indicator, (Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2) / ω.Λ ≤ δ / 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply matrix_null_vector_bounds.ratio_bound_X_over_Lambda hS hδ hΛ
      have hcard : (pair_equality_indicator.card : ℝ) ≤ S ^ 2 := by
        have h1 : pair_equality_indicator.card ≤ k * k := (Finset.card_filter_le _ _).trans (by simp)
        have h2 : (pair_equality_indicator.card : ℝ) ≤ k * k := by exact_mod_cast h1
        nlinarith
      calc (pair_equality_indicator.card : ℝ) * ((Fintype.card w.D : ℝ) * Real.log (2 * (Hn : ℝ) ^ 2))
          ≤ S ^ 2 * (S * (1 + 2 * S)) :=
            mul_le_mul hcard (mul_le_mul h_sum_in_span h_log_two_nonneg log_two_nonneg_2 hS0.le) (by positivity) (by positivity)
        _ = S ^ 3 + 2 * S ^ 4 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have e2 : ∑ _v : Fin k, (Fintype.card w.D : ℝ) * Real.log Hn / ω.Λ ≤ δ / 3 := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc]
      apply matrix_null_vector_bounds.ratio_bound_X_over_Lambda hS hδ hΛ
      rw [Finset.card_univ, Fintype.card_fin]
      calc (k : ℝ) * ((Fintype.card w.D : ℝ) * Real.log Hn) ≤ S * (S * S) :=
            mul_le_mul h_local_property (mul_le_mul h_sum_in_span nonvanishing_log_representation h_log_nonneg_66 hS0.le) (by positivity) hS0.le
        _ = S ^ 3 := by ring
        _ ≤ 10 ^ 5 * S ^ 7 := by linarith [pow_pos hS0 7]
    have hD : ∑ v, w.rat_integral_def (Z (nd v)) ≤ S := by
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
    have hX : ∑ v, w.rat_integral_def (Z (nd v)) + w.supported_by_K_only * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤
        5 * S ^ 4 := by
      have hsq : ((k : ℝ) * R') ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ k_r_pos.le h_k_times_r_le_s 2
      have h1 : ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') ≤ S ^ 2 * (2 * S + 1) :=
        mul_le_mul hsq hL l_pos (by positivity)
      have h2 : w.supported_by_K_only * (((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R')) ≤ S * (S ^ 2 * (2 * S + 1)) :=
        mul_le_mul hc h1 (by positivity) hS0.le
      have h_s_le_pow4 : S ≤ S ^ 4 := by
        calc S = S ^ 1 := (pow_one S).symm
          _ ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
      have h_section_18 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
      have e : S * (S ^ 2 * (2 * S + 1)) = 2 * S ^ 4 + S ^ 3 := by ring
      have e' : w.supported_by_K_only * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R') =
          w.supported_by_K_only * (((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R')) := by ring
      linarith
    have eval_rename_sum_inr_eq_aeval_map := house_determinant_bounds.scaled_ratio_bound hS hδ hΛ k_r_pos h_k_times_r_le_s moller_character_formula h_sum_in_span hX
    have final_cond : (Fintype.card w.D : ℝ) * (2 * k * R' * (∑ v, w.rat_integral_def (Z (nd v)) +
        w.supported_by_K_only * ((k : ℝ) * R') ^ 2 * Real.log (2 * Hn * k * R'))) / (K * ω.Λ) ≤ δ / 3 := by
      rw [h_k_def_2]
      have partial_diag_product : (4 : ℝ) * k * R' = 4 * (k * R') := by ring
      rw [partial_diag_product]
      have ee' : (2 : ℝ) * k * R' = 2 * (k * R') := by ring
      rw [ee']
      exact eval_rename_sum_inr_eq_aeval_map
    linarith
  · rintro P - ⟨⟨hP1, hP2⟩, h_theta⟩ hP bilinear_form_nondegenerate_on_S hinj height_bound_bilinear s hs hs1 off_diagonal_block
    have h_q_plus_one_bound : Pairwise fun v v' => (w.prime_index_pair P hP).1.ι (parameterized_level_map v 0 0 * parameterized_level_map v' 0 1 - parameterized_level_map v 0 1 * parameterized_level_map v' 0 0) ≠ 0 :=
      fun v v' h_mul_self_sqrt => hP1 (v, v') (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_mul_self_sqrt⟩) hP
    have card_lower_bound_5 : ∀ v, (w.prime_index_pair P hP).1.ι (parameterized_level_map v 0 0 * (0, 1).1 + parameterized_level_map v 0 1 * (0, 1).2) ≠ 0 := fun v => by
      show w.ι P hP (parameterized_level_map v 0 0 * (0, 1).1 + parameterized_level_map v 0 1 * (0, 1).2) ≠ 0
      simpa using hP2 v (Finset.mem_univ v) hP
    set h_inductive_2 : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun x => w.residual_map P (z (Function.invFun bilinear_form_nondegenerate_on_S x))
      with h_max_ord_2
    have h_transfer_eq : ∀ v, h_inductive_2 (bilinear_form_nondegenerate_on_S v) = w.residual_map P (z v) := fun v => by
      simp only [h_max_ord_2, Function.leftInverse_invFun hinj v]
    have h_trace_eq_3 : ∀ v, h_inductive_2 (bilinear_form_nondegenerate_on_S v) = w.field_map (w.prime_index_pair P hP) (Z (nd v)) := fun v => by
      rw [h_transfer_eq, one_point_weighted_sum_probabilistic_independence_bounds, w.prime_indexed_map_coincides hP]
    have construction_bound := h_decomposition_result (w.prime_index_pair P hP) h_q_plus_one_bound card_lower_bound_5 bilinear_form_nondegenerate_on_S height_bound_bilinear h_inductive_2 h_trace_eq_3 s
      (by show (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).1 * w.ι P hP 1 = (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 s).2 * w.ι P hP 0; rw [hs1]; simp)
    have valuation_cond : dist (w.field_map (w.prime_index_pair P hP) F) (scaled_approximation bilinear_form_nondegenerate_on_S h_inductive_2 R' s) ^ 2 ≤
        4 * k * R' * energy_minus_max_def (w.prime_index_pair P hP) := construction_bound
    have hint : limit_of_frobenius_twists (P : ℕ) (Finset.univ.image bilinear_form_nondegenerate_on_S) h_inductive_2 s = scaled_approximation bilinear_form_nondegenerate_on_S h_inductive_2 R' s := by
      unfold scaled_approximation
      refine zeta_equals_partial_zeta_bounded (P : ℕ) _ h_inductive_2 s fun x hx => ?_
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
      rw [h_transfer_eq]
      exact w.projection_preserves_integrality hP (hzint v)
    have h_mul_le_mul_18 : dist (w.field_map (w.prime_index_pair P hP) F) (scaled_approximation bilinear_form_nondegenerate_on_S h_inductive_2 R' s) ≤ δ := by
      have hlt : 4 * k * R' * energy_minus_max_def (w.prime_index_pair P hP) < δ ^ 2 := by
        have h := h_theta hP
        rw [h_k_def_2, lt_div_iff₀ (by positivity)] at h
        linarith
      by_contra hgt
      push Not at hgt
      have := pow_lt_pow_left₀ hgt h_delta_nonneg_3.le two_ne_zero
      linarith
    have moller_column_decomposition : dist (w.residual_map P F) (scaled_approximation bilinear_form_nondegenerate_on_S h_inductive_2 R' s) ≤ δ := by
      rw [w.prime_indexed_map_coincides hP]
      exact h_mul_le_mul_18
    set G := limit_of_frobenius_twists (P : ℕ) (Finset.univ.image bilinear_form_nondegenerate_on_S) off_diagonal_block s with h_zero_2
    have modular_difference_expression_derivative : dist (scaled_approximation bilinear_form_nondegenerate_on_S h_inductive_2 R' s) G ≤ ∑ v, dist (w.residual_map P (y v)) (off_diagonal_block (bilinear_form_nondegenerate_on_S v)) + 2 * k := by
      rw [← hint]
      refine (sum_dist_le_sum_dist (P : ℕ) _ h_inductive_2 off_diagonal_block s).trans ?_
      rw [Finset.sum_image fun v _ v' _ h => hinj h]
      calc ∑ v, dist (h_inductive_2 (bilinear_form_nondegenerate_on_S v)) (off_diagonal_block (bilinear_form_nondegenerate_on_S v)) ≤ ∑ v, (dist (w.residual_map P (y v)) (off_diagonal_block (bilinear_form_nondegenerate_on_S v)) + 2) := by
            refine Finset.sum_le_sum fun v _ => ?_
            rw [h_transfer_eq]
            have h1 := w.projection_is_contraction_field_sieve_construction_3 P (z v) (y v)
            have h2 := dist_triangle (w.residual_map P (z v)) (w.residual_map P (y v)) (off_diagonal_block (bilinear_form_nondegenerate_on_S v))
            linarith [h_choose_prop v]
        _ = ∑ v, dist (w.residual_map P (y v)) (off_diagonal_block (bilinear_form_nondegenerate_on_S v)) + 2 * k := by
            rw [Finset.sum_add_distrib]
            simp [mul_comm]
    have h_weight_lower_bnd : G.step_mean = ∑ v, (off_diagonal_block (bilinear_form_nondegenerate_on_S v)).step_mean := by
      rw [h_zero_2, sum_component, Finset.sum_image fun v _ v' _ h => hinj h]
    have h_mul_le_mul_6 : top_val ((w.A.res P).M.Sub Unit) = 1 := (w.A.res P).mass
    rw [w.norm_eq_on_zero_vector P]
    calc dist (w.residual_map P F).is_rat_of G ≤ dist (w.residual_map P F).is_rat_of G.is_rat_of + dist G.is_rat_of G := dist_triangle _ _ _
      _ ≤ dist (w.residual_map P F) G + |G.step_mean| :=
          add_le_add (step_function_structure_entropy_decomposition_determinant.proj_dist_le_dist h_mul_le_mul_6 _ _) (le_of_eq (Lift.dist_eq_abs_val h_mul_le_mul_6 G))
      _ ≤ dist (w.residual_map P F) (scaled_approximation bilinear_form_nondegenerate_on_S h_inductive_2 R' s) + dist (scaled_approximation bilinear_form_nondegenerate_on_S h_inductive_2 R' s) G + |G.step_mean| := by
          gcongr
          exact dist_triangle _ _ _
      _ ≤ _ := by
          rw [h_weight_lower_bnd]
          linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
