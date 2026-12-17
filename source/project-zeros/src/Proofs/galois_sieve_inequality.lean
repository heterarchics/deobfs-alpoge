module
public import Proofs.galois_field_measurable_bound
public import Proofs.log_bound_regularity
public import Proofs.iterate_error_bounds
public import Proofs.ceil_bound_inequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

private theorem ceil_four_L_upper_bound {AuxiliaryDataStructure : ℝ} (hL : 0 ≤ AuxiliaryDataStructure) : (ceil_four_L AuxiliaryDataStructure : ℝ) ≤ 4 * AuxiliaryDataStructure + 1 := by
  unfold ceil_four_L
  have := Nat.ceil_lt_add_one (show 0 ≤ 4 * AuxiliaryDataStructure by linarith)
  linarith

private theorem ceil_four_L_lower_bound {AuxiliaryDataStructure : ℝ} : 4 * AuxiliaryDataStructure ≤ ceil_four_L AuxiliaryDataStructure := Nat.le_ceil _

private theorem twenty_ceil_at_least_three {AuxiliaryDataStructure : ℝ} (hL : 100 ≤ AuxiliaryDataStructure) : 3 ≤ twenty_times_ceil_four_L AuxiliaryDataStructure := by
  unfold twenty_times_ceil_four_L ceil_four_L
  have : 1 ≤ ⌈4 * AuxiliaryDataStructure⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  omega

private theorem twenty_ceil_le_L_squared {AuxiliaryDataStructure : ℝ} (hL : 100 ≤ AuxiliaryDataStructure) : (twenty_times_ceil_four_L AuxiliaryDataStructure : ℝ) ≤ AuxiliaryDataStructure ^ 2 := by
  unfold twenty_times_ceil_four_L
  push_cast
  have := ceil_four_L_upper_bound (show 0 ≤ AuxiliaryDataStructure by linarith)
  nlinarith

private theorem power_bound_for_large_L {AuxiliaryDataStructure : ℝ} (hL : 100 ≤ AuxiliaryDataStructure) {c₀ sigma_embedding_s_component : ℕ} {N : ℕ} (hN : (N : ℝ) ≤ 4 * AuxiliaryDataStructure + 1) :
    AuxiliaryDataStructure ^ c₀ + (2 * N + 1) * (360 * AuxiliaryDataStructure + 2 + AuxiliaryDataStructure ^ sigma_embedding_s_component) ≤ AuxiliaryDataStructure ^ (max c₀ sigma_embedding_s_component + 5) ∧
      AuxiliaryDataStructure ^ c₀ + (12 * N + 2) ≤ AuxiliaryDataStructure ^ (max c₀ sigma_embedding_s_component + 5) := by
  have complexification_tensor_lift : (1 : ℝ) ≤ AuxiliaryDataStructure := by linarith
  set M := max c₀ sigma_embedding_s_component
  set A := AuxiliaryDataStructure ^ (M + 2) with hA
  have hA1 : 1 ≤ A := one_le_pow₀ complexification_tensor_lift
  have h_witness_48 : AuxiliaryDataStructure ≤ A := by
    calc AuxiliaryDataStructure = AuxiliaryDataStructure ^ 1 := (pow_one AuxiliaryDataStructure).symm
      _ ≤ A := pow_le_pow_right₀ complexification_tensor_lift (by omega)
  have h_sq_le_6 : AuxiliaryDataStructure ^ 2 ≤ A := pow_le_pow_right₀ complexification_tensor_lift (by omega)
  have h_pow_le_bound_5 : AuxiliaryDataStructure ^ c₀ ≤ A := pow_le_pow_right₀ complexification_tensor_lift (by omega)
  have h_pow_le_7 : AuxiliaryDataStructure ^ sigma_embedding_s_component ≤ A := pow_le_pow_right₀ complexification_tensor_lift (by omega)
  have l_sq_le_a : AuxiliaryDataStructure * AuxiliaryDataStructure ^ sigma_embedding_s_component ≤ A := by
    calc AuxiliaryDataStructure * AuxiliaryDataStructure ^ sigma_embedding_s_component = AuxiliaryDataStructure ^ (sigma_embedding_s_component + 1) := by ring
      _ ≤ A := pow_le_pow_right₀ complexification_tensor_lift (by omega)
  have pade_approx_main : (10 : ℝ) ^ 6 ≤ AuxiliaryDataStructure ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ AuxiliaryDataStructure ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hsplit : AuxiliaryDataStructure ^ (M + 5) = A * AuxiliaryDataStructure ^ 3 := by rw [hA, ← pow_add]
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_l_nonneg : (0 : ℝ) ≤ AuxiliaryDataStructure ^ sigma_embedding_s_component := by positivity
  have commutator_in_r : (0 : ℝ) ≤ 360 * AuxiliaryDataStructure + 2 + AuxiliaryDataStructure ^ sigma_embedding_s_component := by positivity
  have h1 : (2 * N + 1) * (360 * AuxiliaryDataStructure + 2 + AuxiliaryDataStructure ^ sigma_embedding_s_component) ≤ (8 * AuxiliaryDataStructure + 3) * (360 * AuxiliaryDataStructure + 2 + AuxiliaryDataStructure ^ sigma_embedding_s_component) :=
    mul_le_mul_of_nonneg_right (by linarith) commutator_in_r
  have fourk_le_al3 : 4000 * A ≤ A * AuxiliaryDataStructure ^ 3 := by nlinarith
  constructor
  · rw [hsplit]; nlinarith
  · rw [hsplit]; nlinarith

theorem main_inevitable_flavours (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (S G AuxiliaryDataStructure l : ℝ) (b : ℕ) [NeZero b]
    (e₀ : ℝ → ℝ≥0),
    w.ultrafilter_growth_data ω S G → w.supported_by_K_only ≤ AuxiliaryDataStructure → 100 ≤ AuxiliaryDataStructure → Real.log S ≤ AuxiliaryDataStructure → (∀ P ∈ ω.S, Real.log P ≤ AuxiliaryDataStructure) →
    AuxiliaryDataStructure ^ c ≤ S ^ (1 / 4 : ℝ) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → (∀ P ∈ ω.S, l ^ 2 ≤ P) →
    Measurable e₀ → (∀ x, e₀ x ≤ 1) → (∀ x, 0 ≤ x → (e₀ x : ℝ) ≤ x) → (∀ x, e₀ x ≠ 0 → x ∈ Set.Icc (1 / l) 2) →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * AuxiliaryDataStructure →
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => e₀ (μ / l)) β (fun _ => b ^ 6)
      (l * AuxiliaryDataStructure ^ c₀) (AuxiliaryDataStructure ^ c₀ / S) →
    ∀ (q : ℕ) [NeZero q], w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
      w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => iterate_operator AuxiliaryDataStructure e₀ (μ / l)) β
        (fun _ => q) (l * (∫ x, (iterate_operator AuxiliaryDataStructure e₀ x : ℝ)) * Real.log q + l * AuxiliaryDataStructure ^ c) (AuxiliaryDataStructure ^ c / S) := by
  obtain ⟨sigma_embedding_s_component, hD⟩ := filtration_data_field_galois_approximation.galois_counting_iteration_step L
  refine ⟨max c₀ sigma_embedding_s_component + 5, ?_⟩
  intro w ω β S G AuxiliaryDataStructure l b _ e₀ hreg supported_by_k_3 hL h_finrank_le_s log_witness_bound hLc hl rat_smul_apply h_root_subfield hem he1 hex transcendence_linear_dependence_from_unique_derivation h_bounded_height_3n hbL hbase q _ h_good_regime hbq hq
  set c := max c₀ sigma_embedding_s_component + 5 with hc
  have complexification_tensor_lift : (1 : ℝ) ≤ AuxiliaryDataStructure := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) < S := by linarith
  have alg_dep_matroid_closure : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_le_self_pow_6 : AuxiliaryDataStructure ≤ AuxiliaryDataStructure ^ c := le_self_pow₀ complexification_tensor_lift (by omega)
  have power_le_s : AuxiliaryDataStructure ^ sigma_embedding_s_component ≤ S := le_trans (pow_le_pow_right₀ complexification_tensor_lift (by omega)) (hLc.trans alg_dep_matroid_closure)
  have log_primes_bound : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => by linarith [log_witness_bound P hP]
  have hs : filtration_data_field_galois_approximation.diophantine_approximation_triple w ω S G AuxiliaryDataStructure l b sigma_embedding_s_component (twenty_times_ceil_four_L AuxiliaryDataStructure) :=
    { reg := hreg, supported_by_k := supported_by_k_3, valuation_bounds := twenty_ceil_at_least_three hL, transcendence_and_degree_bounds := twenty_ceil_le_L_squared hL, min_level := hL, finite_rel_sublattice := h_finrank_le_s,
      log_bound_13 := log_witness_bound, h_le_bound_3 := power_le_s, h_sixty_pow_bound := hl, l_sq_le_g := rat_smul_apply, linear_poly_t := h_root_subfield, prime_bound := h_bounded_height_3n, bL := hbL, step := hD,
      shrink := filtration_data_field_galois_approximation.davenport_regularized_bound hreg log_primes_bound }
  clear hD
  have he₀ : filtration_data_field_galois_approximation.error_function_conditions l e₀ := ⟨hem, he1, hex, transcendence_linear_dependence_from_unique_derivation⟩
  have h_last_bound_3 := hs.l_positive
  have log_bound_result := hs.log_b_at_least_one
  have h_last_component_35 : (1 : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (NeZero.ne b))
  have h0 : filtration_data_field_galois_approximation.bounded_error_existence w ω S l e₀ β (b ^ 6) (l * AuxiliaryDataStructure ^ c₀) (AuxiliaryDataStructure ^ c₀ / S) :=
    ⟨_, _, hbase, by nlinarith [filtration_data_field_galois_approximation.integral_weighted_nonneg h_last_bound_3.le e₀, Real.log_nonneg h_last_component_35], le_rfl⟩
  set N := ceil_four_L AuxiliaryDataStructure with card_def_x
  have h_intro_8 : (N : ℝ) ≤ 4 * AuxiliaryDataStructure + 1 := ceil_four_L_upper_bound (by linarith)
  have ideal_power_membership_2 : 4 * AuxiliaryDataStructure ≤ N := ceil_four_L_lower_bound
  have galois_descent_main_group_action_analytic_chart_data : S ^ (1 / 4 : ℝ) ≤ Real.exp (AuxiliaryDataStructure / 4) := by
    rw [Real.rpow_def_of_pos hS0]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_divisibility_3 : Real.exp (AuxiliaryDataStructure / 4) ≤ (2 : ℝ) ^ N := by
    have : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9])
  have h_val_power_is_int_pow : (0 : ℝ) < 2 ^ N := by positivity
  have h_log_le_transfer : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b := by nlinarith
  obtain ⟨coefficients_realizable_as_mvpolynomials, polynomial_eval_vanishes⟩ := power_bound_for_large_L hL (c₀ := c₀) (sigma_embedding_s_component := sigma_embedding_s_component) h_intro_8
  have h_case_eq : 180 * AuxiliaryDataStructure ≤ AuxiliaryDataStructure ^ c := by
    have norm_bound_7 : AuxiliaryDataStructure ^ 3 ≤ AuxiliaryDataStructure ^ c := pow_le_pow_right₀ complexification_tensor_lift (by omega)
    have h2 : 180 ≤ AuxiliaryDataStructure * AuxiliaryDataStructure := by nlinarith
    have : 180 * AuxiliaryDataStructure ≤ AuxiliaryDataStructure ^ 3 := by
      calc 180 * AuxiliaryDataStructure ≤ (AuxiliaryDataStructure * AuxiliaryDataStructure) * AuxiliaryDataStructure := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = AuxiliaryDataStructure ^ 3 := by ring
    linarith
  have h_minkowski_approx : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ) := by linarith
  have hU : hs.U = l * (360 * AuxiliaryDataStructure + 2 + AuxiliaryDataStructure ^ sigma_embedding_s_component) := rfl
  have h_witness_59 : 2 * l * S ^ (1 / 4 : ℝ) + (l * AuxiliaryDataStructure ^ c₀ + (2 * N + 1) * hs.U) ≤ l * S := by
    rw [hU]
    have : l * AuxiliaryDataStructure ^ c₀ + (2 * N + 1) * (l * (360 * AuxiliaryDataStructure + 2 + AuxiliaryDataStructure ^ sigma_embedding_s_component)) =
        l * (AuxiliaryDataStructure ^ c₀ + (2 * N + 1) * (360 * AuxiliaryDataStructure + 2 + AuxiliaryDataStructure ^ sigma_embedding_s_component)) := by ring
    rw [this]
    have t_ge_hundred : 100 ≤ S ^ (1 / 4 : ℝ) := by linarith
    have hSt : S = (S ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS0.le]; norm_num
    have h_div_le_one_2 : 3 * S ^ (1 / 4 : ℝ) ≤ S := by
      have h_poly_ineq_5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) t_ge_hundred 3
      have bounded_rational_projection_from_linear_map : (S ^ (1 / 4 : ℝ)) ^ 4 = S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by ring
      calc 3 * S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by nlinarith
        _ = S := by rw [← bounded_rational_projection_from_linear_map, ← hSt]
    nlinarith [mul_le_mul_of_nonneg_left coefficients_realizable_as_mvpolynomials h_last_bound_3.le, mul_le_mul_of_nonneg_left hLc h_last_bound_3.le]
  have half_r_s_eq : S ^ (-(1 / 2) : ℝ) * S = S ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hS0.ne']; norm_num
  have h_div_le_4 : S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have h_k_exists_2 : AuxiliaryDataStructure ^ c₀ / S + (12 * N + 2) / S ≤ AuxiliaryDataStructure ^ c / S := by
    rw [← add_div]; exact div_le_div_of_nonneg_right polynomial_eval_vanishes hS0.le
  have h_sum_elim_comp : AuxiliaryDataStructure ^ c₀ / S + (12 * N + 2) / S ≤ S ^ (-(1 / 2) : ℝ) := by
    refine h_k_exists_2.trans ?_
    rw [div_le_iff₀ hS0, half_r_s_eq]
    exact hLc.trans h_div_le_4
  have fourier_parity : S ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  obtain ⟨B, err, hH, hB, h_sum_bound_3⟩ := hs.fold_list he₀ h0 q hbq hq h_log_le_transfer h_minkowski_approx alg_dep_matroid_closure h_witness_59 h_sum_elim_comp fourier_parity
  refine filtration_data_field_galois_approximation.monotone_sieve_error_approximation w hH ?_ (h_sum_bound_3.trans h_k_exists_2)
  rw [hU] at hB
  unfold filtration_data_field_galois_approximation.integral_weighted_by_length at hB
  have : l * AuxiliaryDataStructure ^ c₀ + (2 * N + 1) * (l * (360 * AuxiliaryDataStructure + 2 + AuxiliaryDataStructure ^ sigma_embedding_s_component)) ≤ l * AuxiliaryDataStructure ^ c := by
    have e1 : l * AuxiliaryDataStructure ^ c₀ + (2 * N + 1) * (l * (360 * AuxiliaryDataStructure + 2 + AuxiliaryDataStructure ^ sigma_embedding_s_component)) =
        l * (AuxiliaryDataStructure ^ c₀ + (2 * N + 1) * (360 * AuxiliaryDataStructure + 2 + AuxiliaryDataStructure ^ sigma_embedding_s_component)) := by ring
    rw [e1]; exact mul_le_mul_of_nonneg_left coefficients_realizable_as_mvpolynomials h_last_bound_3.le
  have e2 : l * (∫ x, (iterate_operator AuxiliaryDataStructure e₀ x : ℝ)) * Real.log q =
      l * (∫ x, ((upper_bound_function_additive_combinatorics_sieve (twenty_times_ceil_four_L AuxiliaryDataStructure))^[N] e₀ x : ℝ)) * Real.log q := rfl
  rw [e2]
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
