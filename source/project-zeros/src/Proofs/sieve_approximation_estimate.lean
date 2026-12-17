module

public import Proofs.zmod_tuple_bijections
public import Proofs.three_point_sieve
public import Proofs.truncation_error_bounds
public import Proofs.filter_approximation_existence
public import Proofs.smul_bound_transfer
public import Proofs.filter_product_smul_bounds
public import Proofs.sieve_auxiliary_monotone
public import Proofs.gaussian_factor_invariance
public import Proofs.binomial_matrix_inverse

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem filter_condition_monotone_decreasing {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : modulus_growth_condition_sieve_constructions K Q) (hK : K' ≤ K) :
    modulus_growth_condition_sieve_constructions K' Q := by
  intro i
  refine le_trans ?_ (h i)
  apply Finset.sum_le_sum
  intro l _
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem bound_ratio_of {sc : sieve_parameter_context} (hT : (100 : ℝ) ^ 27 ≤ sc.T) : 45 * zmod_equidistribution_main.sieve_decay_power sc 2 ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h1 : ((100 : ℝ) ^ 27) ^ ((2 : ℝ) / 27) = 100 ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : ((100 : ℝ) ^ 27) ^ ((2 : ℝ) / 27) ≤ sc.T ^ ((2 : ℝ) / 27) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : (42 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 27) := by rw [h1] at h2; linarith
  unfold zmod_equidistribution_main.sieve_decay_power
  have e2 : -((1 / 3 : ℝ) ^ 3) = -((1 / 3 : ℝ) ^ 2) + 2 / 27 := by norm_num
  rw [e2, Real.rpow_add valuation_subring_integral]
  have h4 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 2)) := by positivity
  nlinarith

open Classical in
theorem main_approximation_estimate_sieve_constructions : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.field_sieve_data sc (Q i) a) (B : product_finite_type → ultrametric_germ_davenport (κ := κ) Q), uniform_random_variable B →
      sc.ω.weight_exception_sum_bound (1 / 8) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : is_norm_on_R2 κ m → product_finite_type → ZMod ((P : ℕ) ^ sc.n)),
        valid_modular_assignment sc.τ E (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.field_map P ((scaled_combination_filter ϖ R fun v => filter_construction_from_bijective (κ := κ) J v).Y B))
          ((w.core P).core_morphism_map (ϖ⁻¹ • fibonacci_map_zmod_p (P : ℕ) (three_point_set_sieve_constructions P) (fun x => (ϖ * mk_renaming_perm (Q_to_B (three_point_index P x))) •
            span_of_finset_pairwise Finset.univ fun k : Fin κ =>
              cone_family_by_option_int (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (Q_to_B (three_point_index P x))) (option_int_type.mk_word P (some 0)))) ≤ zmod_equidistribution_main.sieve_decay_power sc 3 := by
  obtain ⟨combined_param, hA⟩ := filter_approximation_existence.main_filter_existence_filter_approximation_existence
  obtain ⟨tower_height_base, hB⟩ := triangle_inequality_error.triangle_inequality_with_error_bound
  obtain ⟨mod_Mprime_lift, hC⟩ := smul_bounds.uniform_exponent_existence_smul_bounds
  obtain ⟨sigma_embedding_s_component, norm_quotient_ge_one⟩ := filter_product_and_smul_bounds.main_filter_existence_filter_product_and_smul_bounds
  refine ⟨0, max (max combined_param tower_height_base) (max (max mod_Mprime_lift sigma_embedding_s_component) 30), ?_⟩
  intro w sc g h_infimum_bound_2 Θ hΘ h_third_3 κ m hm1 h_m_le_theta kappa_le_theta ϖ R h_open_condition le_bound_x h_extra_param h_smul_collinear Q _ h_main_result_4 nonvanishing_log_representation a J B h_bounded_2
  have hermitian_matrix_eq : combined_param ≤ max (max combined_param tower_height_base) (max (max mod_Mprime_lift sigma_embedding_s_component) 30) := le_trans (le_max_left _ _) (le_max_left _ _)
  have h_nonvanishing_5 : tower_height_base ≤ max (max combined_param tower_height_base) (max (max mod_Mprime_lift sigma_embedding_s_component) 30) := le_trans (le_max_right _ _) (le_max_left _ _)
  have h_witness_62 : mod_Mprime_lift ≤ max (max combined_param tower_height_base) (max (max mod_Mprime_lift sigma_embedding_s_component) 30) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have h_entropy_bound_8 : sigma_embedding_s_component ≤ max (max combined_param tower_height_base) (max (max mod_Mprime_lift sigma_embedding_s_component) 30) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have c_ge_thirty : 30 ≤ max (max combined_param tower_height_base) (max (max mod_Mprime_lift sigma_embedding_s_component) 30) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_defect_lower_bound : 1 ≤ Θ := by linarith
  have pow_le_sc : ∀ c' ≤ max (max combined_param tower_height_base) (max (max mod_Mprime_lift sigma_embedding_s_component) 30), Θ ^ c' ≤ sc.T := fun c' h =>
    (pow_le_pow_right₀ h_defect_lower_bound h).trans h_third_3
  have hβ : sc.T ^ (max (max combined_param tower_height_base) (max (max mod_Mprime_lift sigma_embedding_s_component) 30)) ≤ g.β := h_infimum_bound_2.beta_T_bounds.2.2.2.1
  have h_product_ge_one : 1 ≤ g.β * sc.T := by
    have h1 : 1 ≤ sc.T ^ (max (max combined_param tower_height_base) (max (max mod_Mprime_lift sigma_embedding_s_component) 30)) := one_le_pow₀ (by linarith)
    nlinarith
  have h_modulus_growth_2 : ∀ c' ≤ max (max combined_param tower_height_base) (max (max mod_Mprime_lift sigma_embedding_s_component) 30), modulus_growth_condition_sieve_constructions ((g.β * sc.T) ^ c') Q := fun c' h =>
    filter_condition_monotone_decreasing h_main_result_4 (pow_le_pow_right₀ h_product_ge_one h)
  have h_linear_map := hA w sc g (h_infimum_bound_2.mono hermitian_matrix_eq) Θ hΘ (pow_le_sc combined_param hermitian_matrix_eq) κ m hm1 h_m_le_theta kappa_le_theta Q (h_modulus_growth_2 combined_param hermitian_matrix_eq) nonvanishing_log_representation a J B h_bounded_2
  have h_kronecker : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have weight_product_bound : zmod_equidistribution_main.sieve_decay_power sc 2 ≤ 1 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h_b_applied := hB w sc g (h_infimum_bound_2.mono h_nonvanishing_5) ϖ R h_open_condition le_bound_x h_extra_param h_smul_collinear
    (fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (filter_construction_from_bijective (κ := κ) J (example_values i))) h_kronecker weight_product_bound
    (fun i => hC w sc g (h_infimum_bound_2.mono h_witness_62) Θ hΘ (pow_le_sc mod_Mprime_lift h_witness_62) κ m hm1 h_m_le_theta kappa_le_theta ϖ R h_open_condition h_extra_param Q a J (example_values i))
    (fun i => norm_quotient_ge_one w sc g (h_infimum_bound_2.mono h_entropy_bound_8) Θ hΘ (pow_le_sc sigma_embedding_s_component h_entropy_bound_8) κ m hm1 h_m_le_theta kappa_le_theta ϖ R h_open_condition le_bound_x h_extra_param h_smul_collinear Q
      (h_modulus_growth_2 sigma_embedding_s_component h_entropy_bound_8) nonvanishing_log_representation a J (example_values i)) le_rfl B h_bounded_2
  have t_pow_bound_3 : (100 : ℝ) ^ 27 ≤ sc.T :=
    le_trans (pow_le_pow_left₀ (by norm_num) hΘ 27) (pow_le_sc 27 (by omega))
  refine prime_weight_structure.weight_exception_sum_bound.mono _ (prime_weight_structure.weight_exception_sum_bound.and_complexity _ h_linear_map h_b_applied) (by norm_num) fun P _ hP => ?_
  obtain ⟨hL, hC'⟩ := hP
  intro h7 E hE
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have kernel_nonzero_2 : ∀ k : ℕ, 0 < k → k < (P : ℕ) → ((k : ℕ) : (ZMod (P : ℕ))) ≠ 0 := fun k hk build_W_prime_M_F_from_E h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk h) (by omega)
  have eval_sum_result : (1 : (ZMod (P : ℕ))) ≠ 0 := by exact_mod_cast kernel_nonzero_2 1 (by norm_num) (by omega)
  have h_pow_le_pow_48 : (2 : (ZMod (P : ℕ))) ≠ 0 := by exact_mod_cast kernel_nonzero_2 2 (by norm_num) (by omega)
  have h21 : (2 : (ZMod (P : ℕ))) ≠ 1 := fun h => eval_sum_result (by linear_combination h)
  have h_le_one_2 : (-2 : (ZMod (P : ℕ))) ≠ -1 := fun h => eval_sum_result (by linear_combination -h)
  let bounded_function_finset : option_int_type → (w.core P).W'.M.F := fun v => span_of_finset_pairwise Finset.univ fun k : Fin κ =>
    cone_family_by_option_int (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) v
  let y : Fin 3 → (w.core P).W'.M.F := fun i => mk_renaming_perm (example_values i) • bounded_function_finset (example_values i)
  let is_admissible_algebraic_number : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F := fun x => (ϖ * mk_renaming_perm (Q_to_B (three_point_index (P : ℕ) x))) • bounded_function_finset (Q_to_B (three_point_index (P : ℕ) x))
  let z' : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F := fun u =>
    if u = ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) then ϖ • y 0 else if u = ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) then ϖ • y 1 else ϖ • y 2
  have hbase : ∀ i : Fin 3, example_values i = Q_to_B (![2, 1, 0] i) := by
    intro i
    fin_cases i <;> rfl
  have h_aeval_eq_submodule : ∀ v : option_int_type, (mk_renaming_perm v : ℝ) ≤ 4 := by
    intro v
    cases v <;> norm_num [mk_renaming_perm]
  have hy0 : ∀ i, (y i).step_mean = 0 := by
    intro i
    show (mk_renaming_perm (example_values i) • bounded_function_finset (example_values i)).step_mean = 0
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, hbase i,
      show (bounded_function_finset (Q_to_B (![2, 1, 0] i))).step_mean = 0 from (hL h7 E hE (![2, 1, 0] i)).2, mul_zero]
  have norm_nonneg_z : z' ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 0 := by simp [z']
  have coordinate_satisfies_H : z' ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 1 := by simp [z', eval_sum_result]
  have hz2 : z' ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 2 := by simp [z', h_pow_le_pow_48, h21]
  have hc := hC' h7 y z' hy0 norm_nonneg_z coordinate_satisfies_H hz2
  have h_reindexed_neg : three_point_index (P : ℕ) ((-1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = 0 := by simp [three_point_index, Q_to_B, option_int_type.mk_word]
  have h_lower_bound_5 : three_point_index (P : ℕ) ((-2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = 1 := by simp [three_point_index, Q_to_B, option_int_type.mk_word, h_le_one_2]
  have h_three_point_infty : three_point_index (P : ℕ) OnePoint.infty = 2 := by simp [three_point_index, Q_to_B, option_int_type.mk_word]
  have symplectic_eta_identity := spectral_character_approximation.sieve_equidistribution.specific_point_invariance (P : ℕ) hP2 is_admissible_algebraic_number z'
    (by rw [hz2]; simp only [is_admissible_algebraic_number, h_reindexed_neg, y, mul_smul]; rfl)
    (by rw [coordinate_satisfies_H]; simp only [is_admissible_algebraic_number, h_lower_bound_5, y, mul_smul]; rfl)
    (by rw [norm_nonneg_z]; simp only [is_admissible_algebraic_number, h_three_point_infty, y, mul_smul]; rfl)
  have h_scaled_bound_8 : three_point_set_sieve_constructions (P : ℕ) = {((-1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), ((-2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), OnePoint.infty} := by
    ext x
    simp only [three_point_set_sieve_constructions, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      fin_cases v <;> simp [Q_to_B, option_int_type.mk_word]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [Q_to_B, option_int_type.mk_word]⟩
      · exact ⟨1, by simp [Q_to_B, option_int_type.mk_word]⟩
      · exact ⟨2, by simp [Q_to_B, option_int_type.mk_word]⟩
  have mk_word_zero : option_int_type.mk_word (P : ℕ) (some 0) = ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) := by simp [option_int_type.mk_word]
  have h_varpi_ne_zero : (ϖ : ℝ≥0) ≠ 0 := by
    intro h
    have : (ϖ : ℝ) = 0 := by rw [h]; rfl
    linarith
  have hinv : ϖ⁻¹ = (3 : ℝ≥0) * (3 * ϖ)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
  show dist (w.A.field_map P ((3 : ℝ≥0) • (matrix_word_data.to_multilinear_map fin3_embedding_injective (1, 0) ϖ R
      fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (filter_construction_from_bijective (κ := κ) J (example_values i))).Y B))
    ((w.core P).core_morphism_map (ϖ⁻¹ • fibonacci_map_zmod_p (P : ℕ) (three_point_set_sieve_constructions (P : ℕ)) is_admissible_algebraic_number (option_int_type.mk_word (P : ℕ) (some 0)))) ≤ zmod_equidistribution_main.sieve_decay_power sc 3
  rw [h_scaled_bound_8, mk_word_zero, ← symplectic_eta_identity, hinv, mul_smul, Core.nnonneg_smul, matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties.dist_smul_same_inner_product_identities_2_3]
  have almost_every : ∀ i : Fin 3, dist (w.A.field_map P ((approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (filter_construction_from_bijective (κ := κ) J (example_values i))).Y B))
      ((w.core P).core_morphism_map (y i)) ≤ 4 * zmod_equidistribution_main.sieve_decay_power sc 2 := by
    intro i
    show dist (w.A.field_map P (mk_renaming_perm (example_values i) • (filter_construction_from_bijective (κ := κ) J (example_values i)).Y B))
      ((w.core P).core_morphism_map (mk_renaming_perm (example_values i) • bounded_function_finset (example_values i))) ≤ 4 * zmod_equidistribution_main.sieve_decay_power sc 2
    rw [matroid_structure_entropy_decomposition_determinant_3.commutes_with_smul, Core.nnonneg_smul, spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.binomial_matrix_interpolation_properties.dist_smul_same_inner_product_identities_2_3, hbase i]
    have h := (hL h7 E hE (![2, 1, 0] i)).1
    exact mul_le_mul (h_aeval_eq_submodule _) h dist_nonneg (by norm_num)
  rw [Fin.sum_univ_three] at hc
  have h_radical_pos := bound_ratio_of t_pow_bound_3
  have h_last_bound_3 := almost_every 0
  have l_ne_one := almost_every 1
  have linear_le_tower := almost_every 2
  push_cast
  linarith

end spectral_character_approximation.Filter
