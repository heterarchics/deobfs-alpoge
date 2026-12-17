module
public import Proofs.interpolation_swap_structure
public import Proofs.low_rank_approximate_existence
public import Proofs.binary_valued_weight
public import Proofs.weight_function_bounds
public import Proofs.constant_poly_map
public import Proofs.valuation_basis_isolation

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.swap_decomposition_construction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace weight_evaluation_and_degree_bounds

theorem eval_of_mapped_weight_equals_extend (sc : sieve_parameter_context) {κ ν : Type} (pos : κ → ν) (σ : L ≃ₐ[ℚ] L) (ad_invariant_set : κ → ℕ → ℝ → ℝ≥0)
    (γ : ν) : main_construction_data_additive_combinatorics_sieve.sum_local_weights sc (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ ad_invariant_set) γ = single_weight_integral_sum sc.n (Function.extend pos ad_invariant_set 0 γ) := by
  unfold main_construction_data_additive_combinatorics_sieve.sum_local_weights
  rw [Finset.sum_eq_single σ]
  · simp [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset]
  · intro τ' _ h
    simp [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset, h, single_weight_integral_sum]
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem eval_of_zero_weight_is_zero (n : ℕ) : single_weight_integral_sum n (0 : ℕ → ℝ → ℝ≥0) = 0 := by
  simp [single_weight_integral_sum]

theorem sum_mapped_weights_equals_sum_original (sc : sieve_parameter_context) {κ ν : Type} [Fintype κ] [Fintype ν] [DecidableEq ν] {pos : κ → ν}
    (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L) (ad_invariant_set : κ → ℕ → ℝ → ℝ≥0) :
    ∑ γ, main_construction_data_additive_combinatorics_sieve.sum_local_weights sc (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ ad_invariant_set) γ = ∑ α, single_weight_integral_sum sc.n (ad_invariant_set α) := by
  simp only [eval_of_mapped_weight_equals_extend]
  have hz : ∀ γ ∈ (Finset.univ : Finset ν), γ ∉ Finset.univ.image pos →
      single_weight_integral_sum sc.n (Function.extend pos ad_invariant_set 0 γ) = 0 := by
    intro γ _ hγ
    have h : ¬ ∃ α, pos α = γ := by simpa using hγ
    rw [Function.extend_apply' _ _ _ h]
    exact eval_of_zero_weight_is_zero sc.n
  rw [← Finset.sum_subset (Finset.subset_univ _) hz, Finset.sum_image fun a _ b _ h => hpos h]
  simp [hpos.extend_apply]

theorem eval_is_zero_or_one {κ ν : Type} {pos : κ → ν} (hpos : Function.Injective pos) (σ : L ≃ₐ[ℚ] L)
    (g : Parameters) (iA : κ → ℕ) (Q : ℝ) (i : ν × (L ≃ₐ[ℚ] L)) (m : ℕ) (μ : ℝ) :
    main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (fun α => auxiliary_nonneg_function g (iA α) Q) i m μ = 0 ∨
      main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (fun α => auxiliary_nonneg_function g (iA α) Q) i m μ = 1 := by
  unfold main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset
  split_ifs
  · by_cases h : ∃ α, pos α = i.1
    · obtain ⟨α, hα⟩ := h
      rw [← hα, hpos.extend_apply]
      exact binary_valued_function_weight_evaluation_and_degree_bounds g (iA α) Q m μ
    · rw [Function.extend_apply' _ _ _ h]
      left
      rfl
  · left
    rfl

theorem injective_update_outside_range_weight_evaluation_and_degree_bounds {κ ν : Type} [DecidableEq κ] {pos : κ → ν} (hpos : Function.Injective pos) (α₀ : κ)
    {y : ν} (hy : y ∉ Set.range pos) : Function.Injective (Function.update pos α₀ y) := by
  intro a b h
  by_cases ha : a = α₀ <;> by_cases hb : b = α₀
  · rw [ha, hb]
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨b, h.symm⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact absurd ⟨a, h⟩ hy
  · simp [Function.update_apply, ha, hb] at h
    exact hpos h

theorem bound_N_times_T_inv {r_val T N : ℝ} (hT : T = r_val ^ 30) (h_is_open_t : 100 ≤ r_val) (hN : N ≤ r_val ^ 4) :
    N * (T ^ 5)⁻¹ ≤ r_val ^ (-146 : ℤ) := by
  have h0 : 0 < r_val := by linarith
  subst hT
  have e : r_val ^ (-146 : ℤ) = r_val ^ 4 * ((r_val ^ 30) ^ 5)⁻¹ := by
    rw [zpow_neg, show (146 : ℤ) = ((146 : ℕ) : ℤ) from rfl, zpow_natCast]
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right hN (by positivity)

theorem small {r_val : ℝ} (h_is_open_t : 100 ≤ r_val) :
    0 ≤ r_val ^ (-146 : ℤ) ∧ 2 * r_val ^ (-146 : ℤ) ≤ r_val ^ (-145 : ℤ) ∧ r_val ^ (-146 : ℤ) ≤ 1 := by
  have h0 : 0 < r_val := by linarith
  have hp : 0 < r_val ^ (-146 : ℤ) := zpow_pos h0 _
  have e : r_val ^ (-145 : ℤ) = r_val * r_val ^ (-146 : ℤ) := by
    rw [← zpow_one_add₀ h0.ne']
    norm_num
  refine ⟨hp.le, by rw [e]; nlinarith, ?_⟩
  exact zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)

theorem poly_inequality_x2_plus_one_le_x6 {r_val : ℝ} (h_is_open_t : 100 ≤ r_val) : r_val ^ 2 + 1 ≤ r_val ^ 6 := by
  have a2 : 1 ≤ r_val ^ 2 := by nlinarith
  have a3 : r_val ^ 6 = r_val ^ 2 * r_val ^ 4 := by ring
  have a_le_t_minus_invR_times_J_with_Q : 2 ≤ r_val ^ 4 := by nlinarith
  nlinarith

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation}
  {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} (tangent_cone_condition : swap_structure I sigma_or_identity)

theorem sum_bound_by_sq : ∑ α, single_weight_integral_sum sc.n (weight_function_from_K K α) ≤ r_val ^ 2 := by
  calc ∑ α, single_weight_integral_sum sc.n (weight_function_from_K K α) ≤ ∑ _α : κ, r_val := Finset.sum_le_sum fun α _ => field_element_degree_bound K α
    _ = Fintype.card κ * r_val := by simp
    _ ≤ r_val * r_val := mul_le_mul_of_nonneg_right K.card (by linarith [K.h_lower_bound_25])
    _ = r_val ^ 2 := by ring

theorem approximation_error_bound_weight_evaluation_and_degree_bounds {pos' : κ → ν} (Λ' : w.approximation_data_field_sieve_construction sc ν reindexed_Q (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos' σ (weight_function_from_K K)) (sc.T ^ 5)⁻¹)
    (h_diag_im_lower_bound : Function.Injective pos') (hX : uniform_random_variable fun t γ => X γ t) (hc : (Fintype.card ν : ℝ) ≤ r_val ^ 4) :
    |norm_from_origin (Λ'.def_height_bounds_and_constructions_3 X) ^ 2 - ∑ α, single_weight_integral_sum sc.n (weight_function_from_K K α)| ≤ r_val ^ (-146 : ℤ) := by
  have h := Λ'.gram_error_bound σ (fun γ τ' h => by simp [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset, h])
    (fun γ m μ => eval_is_zero_or_one h_diag_im_lower_bound σ g K.iA (prime_power_exponent p) (γ, σ) m μ) hX
  rw [sum_mapped_weights_equals_sum_original sc h_diag_im_lower_bound] at h
  exact h.trans (bound_N_times_T_inv K.T_eq K.h_lower_bound_25 hc)

theorem decomposition_of_E : tangent_cone_condition.E.extended_sum_with_sigma + tangent_cone_condition.E.def_height_bounds_and_constructions_5 = ∑ α, single_weight_integral_sum sc.n (weight_function_from_K K α) ∧ tangent_cone_condition.E.def_height_bounds_and_constructions_5 = 0 ∧
    tangent_cone_condition.E.base_sum_none = single_weight_integral_sum sc.n (weight_function_from_K K α₀) := by
  have hx := swap_decomposition_construction.swap_none_sum_equals_a_x tangent_cone_condition.hE
  have hy := swap_decomposition_construction.swap_some_sum_equals_a_y tangent_cone_condition.hE
  have hr := swap_decomposition_construction.swap_remaining_sum tangent_cone_condition.hE
  have hy0 : main_construction_data_additive_combinatorics_sieve.sum_local_weights sc (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K)) y = 0 := by
    rw [eval_of_mapped_weight_equals_extend, Function.extend_apply' _ _ _ fun h => I.y_not_in_range h]
    exact eval_of_zero_weight_is_zero sc.n
  have hx0 : main_construction_data_additive_combinatorics_sieve.sum_local_weights sc (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K)) x = single_weight_integral_sum sc.n (weight_function_from_K K α₀) := by
    rw [eval_of_mapped_weight_equals_extend, ← I.pos_eq_x, I.curve_exponent_enumeration_injective.extend_apply]
  have hsum := sum_mapped_weights_equals_sum_original sc I.curve_exponent_enumeration_injective σ (weight_function_from_K K)
  have h1 := Finset.add_sum_erase Finset.univ (main_construction_data_additive_combinatorics_sieve.sum_local_weights sc (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K)))
    (Finset.mem_univ x)
  have h2 := Finset.add_sum_erase (Finset.univ.erase x) (main_construction_data_additive_combinatorics_sieve.sum_local_weights sc (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos σ (weight_function_from_K K)))
    (Finset.mem_erase.mpr ⟨I.hxy.symm, Finset.mem_univ y⟩)
  have map_witt_vector_eq : tangent_cone_condition.E.def_height_bounds_and_constructions_5 = 0 := by
    simp only [lattice_search_data.def_height_bounds_and_constructions_5]
    rw [hy, hy0]
  have base_sum_eq : tangent_cone_condition.E.base_sum_none = single_weight_integral_sum sc.n (weight_function_from_K K α₀) := by
    simp only [lattice_search_data.base_sum_none]
    rw [hx, hx0]
  refine ⟨?_, map_witt_vector_eq, base_sum_eq⟩
  simp only [lattice_search_data.extended_sum_with_sigma, lattice_search_data.base_sum_none, lattice_search_data.def_height_bounds_and_constructions_5]
  rw [hx, hr, hy, ← hsum]
  linarith

end weight_evaluation_and_degree_bounds

namespace swap_structure

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation}
  {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K reindexed_Q a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} (tangent_cone_condition : swap_structure I sigma_or_identity)

theorem squared_eval_bound_valuation_bounds_existence_2 : norm_from_origin (w.field_map p (tangent_cone_condition.choose_preimage_sub tangent_cone_condition.D.c₀)) ^ 2 ≤ r_val ^ 6 := by
  rw [(masking_structure.restriction_preserves_invariants w.tomasking_structure p _).2, tangent_cone_condition.c0_eq_lambda]
  exact I.dyadic_indicator_sum_bound

theorem squared_eval_bound_valuation_bounds_existence_3 : norm_from_origin (w.field_map p (tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 tangent_cone_condition.D.c₀)) ^ 2 ≤ r_val ^ 6 := by
  rw [(masking_structure.restriction_preserves_invariants w.tomasking_structure p _).2, weight_evaluation_and_degree_bounds.c0_maps_to_X tangent_cone_condition]
  have h := (abs_le.mp (weight_evaluation_and_degree_bounds.approximation_error_bound_weight_evaluation_and_degree_bounds tangent_cone_condition.good_tuple_approx_2 I.curve_exponent_enumeration_injective I.unit_interval_measure I.card)).2
  have hS := weight_evaluation_and_degree_bounds.sum_bound_by_sq (K := K)
  have hs := weight_evaluation_and_degree_bounds.small K.h_lower_bound_25
  linarith [weight_evaluation_and_degree_bounds.poly_inequality_x2_plus_one_le_x6 K.h_lower_bound_25]

theorem squared_eval_u_prime_bound : norm_from_origin (w.field_map p tangent_cone_condition.u') ^ 2 ≤ r_val ^ 6 := by
  rw [(masking_structure.restriction_preserves_invariants w.tomasking_structure p _).2]
  have h := (abs_le.mp (weight_evaluation_and_degree_bounds.approximation_error_bound_weight_evaluation_and_degree_bounds tangent_cone_condition.swap_field
    (weight_evaluation_and_degree_bounds.injective_update_outside_range_weight_evaluation_and_degree_bounds I.curve_exponent_enumeration_injective α₀ I.y_not_in_range) I.unit_interval_measure I.card)).2
  have hS := weight_evaluation_and_degree_bounds.sum_bound_by_sq (K := K)
  have hs := weight_evaluation_and_degree_bounds.small K.h_lower_bound_25
  have e : tangent_cone_condition.u' = tangent_cone_condition.swap_field.def_height_bounds_and_constructions_3 X := rfl
  rw [e]
  linarith [weight_evaluation_and_degree_bounds.poly_inequality_x2_plus_one_le_x6 K.h_lower_bound_25]

theorem diff_squared_evals_bound :
    |norm_from_origin (w.field_map p tangent_cone_condition.u') ^ 2 - norm_from_origin (w.field_map p (tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 tangent_cone_condition.D.c₀)) ^ 2| ≤ r_val ^ (-145 : ℤ) := by
  rw [(masking_structure.restriction_preserves_invariants w.tomasking_structure p _).2, (masking_structure.restriction_preserves_invariants w.tomasking_structure p _).2, weight_evaluation_and_degree_bounds.c0_maps_to_X tangent_cone_condition]
  have h1 := abs_le.mp (weight_evaluation_and_degree_bounds.approximation_error_bound_weight_evaluation_and_degree_bounds tangent_cone_condition.swap_field
    (weight_evaluation_and_degree_bounds.injective_update_outside_range_weight_evaluation_and_degree_bounds I.curve_exponent_enumeration_injective α₀ I.y_not_in_range) I.unit_interval_measure I.card)
  have h2 := abs_le.mp (weight_evaluation_and_degree_bounds.approximation_error_bound_weight_evaluation_and_degree_bounds tangent_cone_condition.good_tuple_approx_2 I.curve_exponent_enumeration_injective I.unit_interval_measure I.card)
  have hs := weight_evaluation_and_degree_bounds.small K.h_lower_bound_25
  have e : tangent_cone_condition.u' = tangent_cone_condition.swap_field.def_height_bounds_and_constructions_3 X := rfl
  rw [e, abs_le]
  constructor <;> linarith

theorem field_power_bound : norm_from_origin (w.field_map p (tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 tangent_cone_condition.D.c₀)) ^ 2 ≤ tangent_cone_condition.E.extended_sum_with_sigma + r_val ^ (-145 : ℤ) := by
  rw [(masking_structure.restriction_preserves_invariants w.tomasking_structure p _).2, weight_evaluation_and_degree_bounds.c0_maps_to_X tangent_cone_condition]
  have h := (abs_le.mp (weight_evaluation_and_degree_bounds.approximation_error_bound_weight_evaluation_and_degree_bounds tangent_cone_condition.good_tuple_approx_2 I.curve_exponent_enumeration_injective I.unit_interval_measure I.card)).2
  have hm := weight_evaluation_and_degree_bounds.decomposition_of_E tangent_cone_condition
  have hs := weight_evaluation_and_degree_bounds.small K.h_lower_bound_25
  linarith [hm.1, hm.2.1]

theorem power_le_bound_from_chain : tangent_cone_condition.E.extended_sum_with_sigma + tangent_cone_condition.E.def_height_bounds_and_constructions_5 ≤ norm_from_origin (w.field_map p (tangent_cone_condition.updated_factorization_valuation_bounds_existence_3 tangent_cone_condition.D.c₀)) ^ 2 + r_val ^ (-145 : ℤ) := by
  rw [(masking_structure.restriction_preserves_invariants w.tomasking_structure p _).2, weight_evaluation_and_degree_bounds.c0_maps_to_X tangent_cone_condition]
  have h := (abs_le.mp (weight_evaluation_and_degree_bounds.approximation_error_bound_weight_evaluation_and_degree_bounds tangent_cone_condition.good_tuple_approx_2 I.curve_exponent_enumeration_injective I.unit_interval_measure I.card)).1
  have hm := weight_evaluation_and_degree_bounds.decomposition_of_E tangent_cone_condition
  have hs := weight_evaluation_and_degree_bounds.small K.h_lower_bound_25
  linarith [hm.1]

theorem bound_valuation_bounds_existence : inner_product_form (w.field_map p (tangent_cone_condition.choose_preimage_sub tangent_cone_condition.D.c₀)) (tangent_cone_condition.D.field_access tangent_cone_condition.D.theta_automorphic_forms.X) ≤ tangent_cone_condition.D.base_sum_none + r_val ^ (-145 : ℤ) :=
  weight_evaluation_and_degree_bounds.distance_bound_c0 tangent_cone_condition

theorem bound_u_prime : inner_product_form (w.field_map p tangent_cone_condition.u') (tangent_cone_condition.D.field_access tangent_cone_condition.D.Y) ≤ tangent_cone_condition.E.base_sum_none + r_val ^ (-145 : ℤ) :=
  weight_evaluation_and_degree_bounds.distance_bound_u_prime tangent_cone_condition

theorem energy_bound_E : tangent_cone_condition.E.base_sum_none ≤ r_val := by
  rw [(weight_evaluation_and_degree_bounds.decomposition_of_E tangent_cone_condition).2.2]
  exact weight_evaluation_and_degree_bounds.field_element_degree_bound K α₀

theorem squared_measure_bound_X : norm_from_origin (tangent_cone_condition.D.field_access tangent_cone_condition.D.theta_automorphic_forms.X) ^ 2 ≤ r_val := by
  have hX : uniform_random_variable (X x) := (indep_pi_iff.mp I.unit_interval_measure).1 x
  show norm_from_origin (kernel_quotient_path_construction (w.A.res p.1.P) tangent_cone_condition.D.theta_automorphic_forms.X) ^ 2 ≤ r_val
  rw [tangent_cone_condition.hD.2.2.1, norm_sq_W_eq_H hX.1, hX.H]
  simp only [vec_mod_q, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact I.aux_height_2.2.2.2

theorem squared_measure_bound_Y : norm_from_origin (tangent_cone_condition.D.field_access tangent_cone_condition.D.Y) ^ 2 ≤ r_val := by
  have hY : uniform_random_variable (X y) := (indep_pi_iff.mp I.unit_interval_measure).1 y
  show norm_from_origin (kernel_quotient_path_construction (w.A.res p.1.P) (tangent_cone_condition.D.theta_automorphic_forms.U (.inr ()))) ^ 2 ≤ r_val
  rw [tangent_cone_condition.hD.2.2.2.2.2.1]
  show norm_from_origin (kernel_quotient_path_construction (w.A.res p.1.P) (X y)) ^ 2 ≤ r_val
  rw [norm_sq_W_eq_H hY.1, hY.H]
  simp only [vec_mod_q, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact I.aux_height_data_3.2.2.2

end swap_structure

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
