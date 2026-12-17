module
public import Proofs.interpolation_swap_structure
public import Proofs.lipschitz_cone_evaluation
public import Proofs.binary_valued_function
public import Proofs.weight_function_bound
public import Proofs.constant_coefficient_map
public import Proofs.valuation_basis_isolation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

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

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation}
  {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} (shift_le_out : swap_structure I sigma_or_identity)

theorem sum_bound_by_sq : ∑ α, single_weight_integral_sum sc.n (weight_function_from_K K α) ≤ r_val ^ 2 := by
  calc ∑ α, single_weight_integral_sum sc.n (weight_function_from_K K α) ≤ ∑ _α : κ, r_val := Finset.sum_le_sum fun α _ => field_element_degree_bound K α
    _ = Fintype.card κ * r_val := by simp
    _ ≤ r_val * r_val := mul_le_mul_of_nonneg_right K.card (by linarith [K.h_lower_bound_17])
    _ = r_val ^ 2 := by ring

theorem approximation_error_bound_weight_evaluation_and_degree_bounds {pos' : κ → ν} (Λ' : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C (main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset pos' σ (weight_function_from_K K)) (sc.T ^ 5)⁻¹)
    (h_diag_im_lower_bound : Function.Injective pos') (hX : proper_analytic_action_data fun t γ => X γ t) (hc : (Fintype.card ν : ℝ) ≤ r_val ^ 4) :
    |p_adic_norm_formula (Λ'.scaled_y0 X) ^ 2 - ∑ α, single_weight_integral_sum sc.n (weight_function_from_K K α)| ≤ r_val ^ (-146 : ℤ) := by
  have h := Λ'.gram_error_bound σ (fun γ τ' h => by simp [main_construction_data_additive_combinatorics_sieve.extend_pos_to_finset, h])
    (fun γ m μ => eval_is_zero_or_one h_diag_im_lower_bound σ g K.iA (prime_power_exponent p) (γ, σ) m μ) hX
  rw [sum_mapped_weights_equals_sum_original sc h_diag_im_lower_bound] at h
  exact h.trans (bound_N_times_T_inv K.T_eq K.h_lower_bound_17 hc)

theorem decomposition_of_E : shift_le_out.E.extended_sum_with_sigma + shift_le_out.E.def_height_bounds_and_constructions_5 = ∑ α, single_weight_integral_sum sc.n (weight_function_from_K K α) ∧ shift_le_out.E.def_height_bounds_and_constructions_5 = 0 ∧
    shift_le_out.E.base_sum_none = single_weight_integral_sum sc.n (weight_function_from_K K α₀) := by
  have hx := swap_decomposition_construction.swap_none_sum_equals_a_x shift_le_out.hE
  have hy := swap_decomposition_construction.swap_some_sum_equals_a_y shift_le_out.hE
  have hr := swap_decomposition_construction.swap_remaining_sum shift_le_out.hE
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
  have map_witt_vector_eq : shift_le_out.E.def_height_bounds_and_constructions_5 = 0 := by
    simp only [field_construction_data_main_existence_theorem_3.def_height_bounds_and_constructions_5]
    rw [hy, hy0]
  have base_sum_eq : shift_le_out.E.base_sum_none = single_weight_integral_sum sc.n (weight_function_from_K K α₀) := by
    simp only [field_construction_data_main_existence_theorem_3.base_sum_none]
    rw [hx, hx0]
  refine ⟨?_, map_witt_vector_eq, base_sum_eq⟩
  simp only [field_construction_data_main_existence_theorem_3.extended_sum_with_sigma, field_construction_data_main_existence_theorem_3.base_sum_none, field_construction_data_main_existence_theorem_3.def_height_bounds_and_constructions_5]
  rw [hx, hr, hy, ← hsum]
  linarith

end weight_evaluation_and_degree_bounds

namespace swap_structure

variable {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ} {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation}
  {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : interpolation_data_structure K algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X x y lo hi pos α₀ lo' hi'} {sigma_or_identity : L ≃ₐ[ℚ] L} (shift_le_out : swap_structure I sigma_or_identity)

theorem squared_eval_bound_valuation_bounds_existence_2 : p_adic_norm_formula (w.field_map p (shift_le_out.ghost_component_from_witt shift_le_out.D.c₀)) ^ 2 ≤ r_val ^ 6 := by
  rw [(masking_structure.map_preserves_lattice_configuration_box_element_3 w.tomasking_structure p _).2, shift_le_out.c0_eq_lambda]
  exact I.monotone_in_c_independent_family_triangular_decomposition_3

theorem squared_eval_bound_valuation_bounds_existence_3 : p_adic_norm_formula (w.field_map p (shift_le_out.U_linearity shift_le_out.D.c₀)) ^ 2 ≤ r_val ^ 6 := by
  rw [(masking_structure.map_preserves_lattice_configuration_box_element_3 w.tomasking_structure p _).2, weight_evaluation_and_degree_bounds.c0_maps_to_X shift_le_out]
  have h := (abs_le.mp (weight_evaluation_and_degree_bounds.approximation_error_bound_weight_evaluation_and_degree_bounds shift_le_out.good_tuple_approx I.curve_exponent_enumeration_injective I.equiv_extension_preserves_injectivity I.card)).2
  have hS := weight_evaluation_and_degree_bounds.sum_bound_by_sq (K := K)
  have hs := weight_evaluation_and_degree_bounds.small K.h_lower_bound_17
  linarith [weight_evaluation_and_degree_bounds.poly_inequality_x2_plus_one_le_x6 K.h_lower_bound_17]

theorem squared_eval_u_prime_bound : p_adic_norm_formula (w.field_map p shift_le_out.u') ^ 2 ≤ r_val ^ 6 := by
  rw [(masking_structure.map_preserves_lattice_configuration_box_element_3 w.tomasking_structure p _).2]
  have h := (abs_le.mp (weight_evaluation_and_degree_bounds.approximation_error_bound_weight_evaluation_and_degree_bounds shift_le_out.swap_field
    (weight_evaluation_and_degree_bounds.injective_update_outside_range_weight_evaluation_and_degree_bounds I.curve_exponent_enumeration_injective α₀ I.y_not_in_range) I.equiv_extension_preserves_injectivity I.card)).2
  have hS := weight_evaluation_and_degree_bounds.sum_bound_by_sq (K := K)
  have hs := weight_evaluation_and_degree_bounds.small K.h_lower_bound_17
  have e : shift_le_out.u' = shift_le_out.swap_field.scaled_y0 X := rfl
  rw [e]
  linarith [weight_evaluation_and_degree_bounds.poly_inequality_x2_plus_one_le_x6 K.h_lower_bound_17]

theorem diff_squared_evals_bound :
    |p_adic_norm_formula (w.field_map p shift_le_out.u') ^ 2 - p_adic_norm_formula (w.field_map p (shift_le_out.U_linearity shift_le_out.D.c₀)) ^ 2| ≤ r_val ^ (-145 : ℤ) := by
  rw [(masking_structure.map_preserves_lattice_configuration_box_element_3 w.tomasking_structure p _).2, (masking_structure.map_preserves_lattice_configuration_box_element_3 w.tomasking_structure p _).2, weight_evaluation_and_degree_bounds.c0_maps_to_X shift_le_out]
  have h1 := abs_le.mp (weight_evaluation_and_degree_bounds.approximation_error_bound_weight_evaluation_and_degree_bounds shift_le_out.swap_field
    (weight_evaluation_and_degree_bounds.injective_update_outside_range_weight_evaluation_and_degree_bounds I.curve_exponent_enumeration_injective α₀ I.y_not_in_range) I.equiv_extension_preserves_injectivity I.card)
  have h2 := abs_le.mp (weight_evaluation_and_degree_bounds.approximation_error_bound_weight_evaluation_and_degree_bounds shift_le_out.good_tuple_approx I.curve_exponent_enumeration_injective I.equiv_extension_preserves_injectivity I.card)
  have hs := weight_evaluation_and_degree_bounds.small K.h_lower_bound_17
  have e : shift_le_out.u' = shift_le_out.swap_field.scaled_y0 X := rfl
  rw [e, abs_le]
  constructor <;> linarith

theorem field_power_bound : p_adic_norm_formula (w.field_map p (shift_le_out.U_linearity shift_le_out.D.c₀)) ^ 2 ≤ shift_le_out.E.extended_sum_with_sigma + r_val ^ (-145 : ℤ) := by
  rw [(masking_structure.map_preserves_lattice_configuration_box_element_3 w.tomasking_structure p _).2, weight_evaluation_and_degree_bounds.c0_maps_to_X shift_le_out]
  have h := (abs_le.mp (weight_evaluation_and_degree_bounds.approximation_error_bound_weight_evaluation_and_degree_bounds shift_le_out.good_tuple_approx I.curve_exponent_enumeration_injective I.equiv_extension_preserves_injectivity I.card)).2
  have hm := weight_evaluation_and_degree_bounds.decomposition_of_E shift_le_out
  have hs := weight_evaluation_and_degree_bounds.small K.h_lower_bound_17
  linarith [hm.1, hm.2.1]

theorem power_le_bound_from_chain : shift_le_out.E.extended_sum_with_sigma + shift_le_out.E.def_height_bounds_and_constructions_5 ≤ p_adic_norm_formula (w.field_map p (shift_le_out.U_linearity shift_le_out.D.c₀)) ^ 2 + r_val ^ (-145 : ℤ) := by
  rw [(masking_structure.map_preserves_lattice_configuration_box_element_3 w.tomasking_structure p _).2, weight_evaluation_and_degree_bounds.c0_maps_to_X shift_le_out]
  have h := (abs_le.mp (weight_evaluation_and_degree_bounds.approximation_error_bound_weight_evaluation_and_degree_bounds shift_le_out.good_tuple_approx I.curve_exponent_enumeration_injective I.equiv_extension_preserves_injectivity I.card)).1
  have hm := weight_evaluation_and_degree_bounds.decomposition_of_E shift_le_out
  have hs := weight_evaluation_and_degree_bounds.small K.h_lower_bound_17
  linarith [hm.1]

theorem bound_valuation_bounds_existence : fin_sum_inclusion (w.field_map p (shift_le_out.ghost_component_from_witt shift_le_out.D.c₀)) (shift_le_out.D.is_eisenstein_conjugate shift_le_out.D.signed_divisors.X) ≤ shift_le_out.D.base_sum_none + r_val ^ (-145 : ℤ) :=
  weight_evaluation_and_degree_bounds.distance_bound_c0 shift_le_out

theorem bound_u_prime : fin_sum_inclusion (w.field_map p shift_le_out.u') (shift_le_out.D.is_eisenstein_conjugate shift_le_out.D.Y) ≤ shift_le_out.E.base_sum_none + r_val ^ (-145 : ℤ) :=
  weight_evaluation_and_degree_bounds.distance_bound_u_prime shift_le_out

theorem energy_bound_E : shift_le_out.E.base_sum_none ≤ r_val := by
  rw [(weight_evaluation_and_degree_bounds.decomposition_of_E shift_le_out).2.2]
  exact weight_evaluation_and_degree_bounds.field_element_degree_bound K α₀

theorem squared_measure_bound_X : p_adic_norm_formula (shift_le_out.D.is_eisenstein_conjugate shift_le_out.D.signed_divisors.X) ^ 2 ≤ r_val := by
  have hX : proper_analytic_action_data (X x) := (indep_pi_iff.mp I.equiv_extension_preserves_injectivity).1 x
  show p_adic_norm_formula (gamma_condition (w.A.res p.1.P) shift_le_out.D.signed_divisors.X) ^ 2 ≤ r_val
  rw [shift_le_out.hD.2.2.1, norm_sq_W_eq_H hX.1, hX.H]
  simp only [uniform_ball, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact I.aux_height.2.2.2

theorem squared_measure_bound_Y : p_adic_norm_formula (shift_le_out.D.is_eisenstein_conjugate shift_le_out.D.Y) ^ 2 ≤ r_val := by
  have hY : proper_analytic_action_data (X y) := (indep_pi_iff.mp I.equiv_extension_preserves_injectivity).1 y
  show p_adic_norm_formula (gamma_condition (w.A.res p.1.P) (shift_le_out.D.signed_divisors.U (.inr ()))) ^ 2 ≤ r_val
  rw [shift_le_out.hD.2.2.2.2.2.1]
  show p_adic_norm_formula (gamma_condition (w.A.res p.1.P) (X y)) ^ 2 ≤ r_val
  rw [norm_sq_W_eq_H hY.1, hY.H]
  simp only [uniform_ball, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  exact I.aux_height_data.2.2.2

end swap_structure

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
