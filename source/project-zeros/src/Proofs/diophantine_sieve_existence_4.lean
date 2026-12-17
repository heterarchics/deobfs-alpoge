module

public import Proofs.grid_weight_reindexing
public import Proofs.product_type_reindexing
public import Proofs.parametric_double_inequality
public import Proofs.parameter_inequality_chain
public import Proofs.root_monotonicity_diophantine
public import Proofs.real_power_descent_estimate
public import Proofs.admissible_function_sieve
public import Proofs.diophantine_sieve_existence_5
public import Proofs.diophantine_sieve_existence
public import Proofs.grid_index_construction
public import Proofs.frequency_window_major_arc

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem card_product_decomposition {Φ : Type} [Fintype Φ] [DecidableEq Φ] (β : ℝ) (r h₀ N₂ : ℕ) :
    (Fintype.card ((Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) =
      2 ^ h₀ * Fintype.card (integral_section_main Φ β r × Fin N₂) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  simp only [integral_section_main, Fintype.card_prod, Fintype.card_fin, grid_index_bounds.grid_size]
  push_cast
  ring

theorem card_product_rearrangement {Φ : Type} [Fintype Φ] [DecidableEq Φ] (β : ℝ) (r h₀ N₂ N₃ N₄ : ℕ) :
    (Fintype.card ((Fin (grid_index_bounds.grid_size β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1)) : ℝ) =
      N₄ * Fintype.card (((Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

theorem linear_inequality_bound_diophantine_sieve_existence {h N₃ N₄ height_bounds_and_homogenization indistinguishability E₁ K n L X : ℝ} (hh : 0 ≤ h) (hN₃ : 1 ≤ N₃) (h_iterate_bound_7 : 1 ≤ N₄) (h_house_bound_9 : 1 ≤ height_bounds_and_homogenization)
    (hK : 0 ≤ K) (hE : 0 ≤ E₁) (hn : 2 ≤ n) (hX : X ≤ N₃ * (h * indistinguishability * L + h * height_bounds_and_homogenization * (E₁ + K * n ^ 2))) :
    N₄ * X + h ≤ h * (N₃ * N₄ * indistinguishability * L) + h * (N₄ * (height_bounds_and_homogenization * N₃)) * ((K + 1) * (E₁ + n ^ 2)) := by
  have h1 : N₄ * X ≤ N₄ * (N₃ * (h * indistinguishability * L + h * height_bounds_and_homogenization * (E₁ + K * n ^ 2))) :=
    mul_le_mul_of_nonneg_left hX (by linarith)
  have hQ : 1 ≤ N₄ * (height_bounds_and_homogenization * N₃) := one_le_mul_of_one_le_of_one_le h_iterate_bound_7 (one_le_mul_of_one_le_of_one_le h_house_bound_9 hN₃)
  have hq : 1 ≤ N₄ * (height_bounds_and_homogenization * N₃) * (K * E₁ + n ^ 2) :=
    one_le_mul_of_one_le_of_one_le hQ (by nlinarith [mul_nonneg hK hE])
  have h2 : h ≤ h * (N₄ * (height_bounds_and_homogenization * N₃) * (K * E₁ + n ^ 2)) := le_mul_of_one_le_right hh hq
  have e : h * (N₃ * N₄ * indistinguishability * L) + h * (N₄ * (height_bounds_and_homogenization * N₃)) * ((K + 1) * (E₁ + n ^ 2)) =
      N₄ * (N₃ * (h * indistinguishability * L + h * height_bounds_and_homogenization * (E₁ + K * n ^ 2))) + h * (N₄ * (height_bounds_and_homogenization * N₃) * (K * E₁ + n ^ 2)) := by ring
  rw [e]
  linarith

set_option maxHeartbeats 800000 in
theorem main_existence_theorem_diophantine_sieve_existence_4 (hH : uniform_nonempty_property) : ∃ h_threshold C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ,
    ∀ {B x witt_vector_root_data Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {k₀ : ℤ} {h₀ N₂ N₃ N₄ eA h_fiber_stalk_iso G' : ℕ} {E₁ D R o ε : ℝ},
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (Fintype.card (integral_section_main Φ β r × Fin N₂)) → large_params_struct h η β r k₀ →
    r ≤ sc.n → 1 ≤ N₂ → (2 : ℝ) ^ h₀ ≤ Θ → (r * eA : ℝ) ≤ 2 ^ h₀ →
    100 * (h₀ + 1) * Real.log (h * sc.T) ≤ sc.n →
    Θ ^ 300 ≤ N₃ → (N₃ : ℝ) ≤ Θ ^ 301 → Θ ^ 700 ≤ N₄ → (N₄ : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (100 * Real.log sc.T) ^ 2 ≤ sc.n →
    h_fiber_stalk_iso + (G' + 1) * r + 3 * sc.n ≤ eA → 3 * sc.n * Real.log sc.Y + sc.n ≤ eA * Real.log 2 →
    (eA : ℝ) * Real.log 2 ≤ witt_vector_root_data → 5 * sc.n ≤ h_fiber_stalk_iso →
    0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ → 0 ≤ o → o ≤ sc.T ^ (-(3 / 5 : ℝ)) → 0 ≤ E₁ →
    D ≤ h * (∑ p : integral_section_main Φ β r × Fin N₂, grid_function_type.wt (compute_shifted_sequence (β := β) h η p.1) η r 0 (subexponential_matrix.log_threshold_exponent η)) * (eA * Real.log 2) +
      h * Fintype.card (integral_section_main Φ β r × Fin N₂) * E₁ →
    0 ≤ ε → 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) ≤ 1 / 2 →
    (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)) * sc.n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    approximation_data_admissible_function_sieve w sc h η (fun p : integral_section_main Φ β r × Fin N₂ => compute_shifted_sequence (β := β) h η p.1) (fun _ => 2 ^ eA) D R o ε →
    Nonempty (subexponential_matrix.main_construction_type w sc h η r (Λ := Fin (grid_index_bounds.grid_size β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄))
      (fun α => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ α.1) (fun s => h_fiber_stalk_iso + (G' + 1) * s) (C * (E₁ + sc.n ^ 2)) sc.n
      (Θ ^ 100 * Real.sqrt (N₃ * N₄) * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) + 3 * η)) := by
  obtain ⟨h_sieve_result_5, h_descent_bound, hS⟩ := main_descent_or_decimation_estimate hH
  obtain ⟨zeta_assembly_result, sieve_complex_compat, consistency_on_inl, cone_element_from_finset, hR⟩ := main_sieve_existence_diophantine_sieve_existence hH
  obtain ⟨main_approx, h_sieve_result_3, CC, -, hC⟩ := main_existence_theorem_diophantine_sieve_existence_2 hH
  obtain ⟨h_lower_bound_17, hF⟩ := existence_of_parameters_with_bounds_diophantine_sieve_existence 1
  refine ⟨h_sieve_result_5 + zeta_assembly_result + main_approx + h_lower_bound_17, h_descent_bound + sieve_complex_compat + h_sieve_result_3 + 1, 4 + 2 * consistency_on_inl, by linarith, fun ce hce => ?_⟩
  obtain ⟨cS, hS'⟩ := hS ce (by omega)
  obtain ⟨nat_matrix_to_real, hR'⟩ := hR ce (by omega)
  obtain ⟨mod_Mprime_lift, hC'⟩ := hC ce (by omega)
  obtain ⟨cF, hF'⟩ := hF ce (by omega)
  refine ⟨cS * 3 + nat_matrix_to_real * 12 + mod_Mprime_lift * 350 + cF + 602000 + ⌈consistency_on_inl⌉₊, ?_⟩
  intro B x witt_vector_root_data Θ w sc h η β r Φ _ _ _ k₀ h₀ N₂ N₃ N₄ eA h_fiber_stalk_iso G' E₁ D R o ε hx hst hN hrn hN₂ theta_sum_bound h_nonvanishing_log nonvanishing_log_representation
    hN₃ h_param_ineq_3 h_iterate_bound_7 bound_arg log_bound_16 he h_sep mul_le_bound_3 he₀ r_nonneg h_poly_eval_zero_2 hD0 h_threshold_bound_6 h_o_nonneg ho h_approx_condition h_bound_19 hε0 hs hsn s0
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans hst.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have hΘ : (100 : ℝ) ≤ Θ := hst.step.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cc_nonzero : 0 < η := hst.h_eta_pos_4
  have h_extra_43 : η ≤ 1 / 10000 := hst.step.eta_le_s_neg_three
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hst.step.h_threshold_8
  have h_scaled_bound_le_threshold : Θ ^ 602000 ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans hst.step.pow_le
  have hcard : (Fintype.card (integral_section_main Φ β r × Fin N₂) : ℝ) ≤ Θ := hst.step.names
  have one_le_h : (1 : ℝ) ≤ 2 ^ h₀ := one_le_pow₀ (by norm_num)
  obtain ⟨-, -, height_product_bound, h_proximity, h_lo_bounded, -⟩ := hF' hx (hst.mono hx (by omega) (by omega) le_rfl)
  have h_extra_bound_2 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have h_log_bound_51 : 1 ≤ Real.log (h * sc.T) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
  have n_le_theta : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left h_extra_bound_2 (Nat.cast_nonneg (α := ℝ) sc.n)
    linarith [hst.param_b_n_k_product, hst.w_le_theta]
  have derivation_valuation_transfer_from_hypotheses : ((cS * 3 + nat_matrix_to_real * 12 + mod_Mprime_lift * 350 + cF + 602000 + ⌈consistency_on_inl⌉₊ : ℕ) : ℝ) ≤ sc.n := by
    have := hst.log_bound_31
    have h0 : (0 : ℝ) ≤ ((cS * 3 + nat_matrix_to_real * 12 + mod_Mprime_lift * 350 + cF + 602000 + ⌈consistency_on_inl⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
    exact (le_mul_of_one_le_right h0 h_log_bound_51).trans this
  have h_le_theta_2 : consistency_on_inl ≤ Θ := by
    have h1 : consistency_on_inl ≤ (⌈consistency_on_inl⌉₊ : ℝ) := Nat.le_ceil consistency_on_inl
    have h2 : (⌈consistency_on_inl⌉₊ : ℝ) ≤ ((cS * 3 + nat_matrix_to_real * 12 + mod_Mprime_lift * 350 + cF + 602000 + ⌈consistency_on_inl⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈consistency_on_inl⌉₊ ≤ cS * 3 + nat_matrix_to_real * 12 + mod_Mprime_lift * 350 + cF + 602000 + ⌈consistency_on_inl⌉₊)
    linarith
  have : NeZero N₂ := ⟨by omega⟩
  have : NeZero (grid_index_bounds.grid_size β r h₀) := ⟨by unfold grid_index_bounds.grid_size; positivity⟩
  have h_one_le_n3 : (1 : ℝ) ≤ N₃ := le_trans (one_le_pow₀ h_defect_lower_bound) hN₃
  have one_le_n4 : (1 : ℝ) ≤ N₄ := le_trans (one_le_pow₀ h_defect_lower_bound) h_iterate_bound_7
  have : NeZero N₃ := ⟨by intro h0; rw [h0] at h_one_le_n3; norm_num at h_one_le_n3⟩
  obtain ⟨h_eq_image, param_ineq, surj_witness_3, h_log_deriv_inv⟩ := reindexing_and_parameter_bounds.parameter_inequality_chain_reindexing_and_parameter_bounds hT hΘ h_scaled_bound_le_threshold h_o_nonneg ho h_one_le_n3 h_param_ineq_3 one_le_n4
  have partial_rref_form_2 : partial_rref_form ce cS h_descent_bound B x witt_vector_root_data (Θ ^ 3) sc h η (2 ^ (h₀ + 1) * Fintype.card (integral_section_main Φ β r × Fin N₂)) := by
    refine partial_rref_form.pow hx (by norm_num) ?_ (hst.mono hx (by omega) (by omega) le_rfl)
    push_cast
    have h2 : (2 : ℝ) ^ (h₀ + 1) ≤ 2 * Θ := by rw [pow_succ]; linarith
    calc (2 : ℝ) ^ (h₀ + 1) * (Fintype.card (integral_section_main Φ β r × Fin N₂) : ℝ) ≤ (2 * Θ) * Θ :=
          mul_le_mul h2 hcard (Nat.cast_nonneg _) (by linarith)
      _ ≤ Θ * Θ * Θ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)
      _ = Θ ^ 3 := by ring
  have epsilon_minus_one_mem : ε ≤ 1 / 2 := by
    have hs1 : (2 : ℝ) ^ h₀ * ε ≤ 1 / 2 := by
      have := Real.sqrt_nonneg ((sc.n : ℝ) / 2 ^ h₀)
      have := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ h₀) h_cc_nonzero.le
      have := mul_add ((2 : ℝ) ^ h₀) ε η
      linarith
    exact (le_mul_of_one_le_left hε0 one_le_h).trans hs1
  have hU := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ sc.T) (1 / 1000 : ℝ)
  have h7 : 7 * sc.n ≤ eA := by omega
  obtain ⟨e', h_e_prime, h_idempotent_approx_2, s1, -⟩ := hS' (P := fun p : integral_section_main Φ β r × Fin N₂ => compute_shifted_sequence (β := β) h η p.1) (m := r)
    (U := sc.T ^ (1 / 1000 : ℝ) / 2) hx partial_rref_form_2 (fun α => remainder_poly_coefficient_bound hN α.1) hrn (by linarith) le_rfl r_nonneg
    (h_poly_eval_zero_2.trans (le_self_pow₀ h_defect_lower_bound (by norm_num))) hD0
    (h_threshold_bound_6.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ h_defect_lower_bound (by norm_num)) (by linarith))) h_o_nonneg
    (ho.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))) hε0 (by linarith) mul_le_bound_3 h7 nonvanishing_log_representation s0
  obtain ⟨s1'⟩ := reindexing_and_parameter_bounds.nonempty_transfer_via_equiv hN s1
  have e_le_ea_2 : (e' : ℝ) ≤ eA := by exact_mod_cast h_e_prime
  have h_ea_le_epn : (eA : ℝ) ≤ e' + sc.n := by exact_mod_cast h_idempotent_approx_2
  have linear_le_tower : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have h_log_two_nonneg_3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h_card_le_injective := card_product_decomposition (Φ := Φ) β r h₀ N₂
  have h_sigma_theta_unit : (Fintype.card ((Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) ≤ Θ ^ 2 := by
    rw [h_card_le_injective, sq]; exact mul_le_mul theta_sum_bound hcard (Nat.cast_nonneg _) (by linarith)
  have star_ring_on_centralizer : partial_rref_form ce nat_matrix_to_real sieve_complex_compat B x witt_vector_root_data (Θ ^ 12) sc h η
      (Fintype.card ((Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1))) :=
    partial_rref_form.pow hx (by norm_num) (h_sigma_theta_unit.trans (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)))
      (hst.mono hx (by omega) (by omega) le_rfl)
  have h_derivative_extension : 2 ^ h₀ * (D + h) ≤ h * Θ ^ 12 := by
    calc (2 : ℝ) ^ h₀ * (D + h) ≤ Θ * (2 * h * Θ) :=
          mul_le_mul theta_sum_bound (by have := mul_le_mul_of_nonneg_left h_defect_lower_bound (by linarith : (0 : ℝ) ≤ h); linarith)
            (by linarith) (by linarith)
      _ = h * (2 * Θ ^ 2) := by ring
      _ ≤ h * Θ ^ 12 := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        calc 2 * Θ ^ 2 ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = Θ ^ 3 := by ring
          _ ≤ Θ ^ 12 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have h_nonneg_defect : 0 ≤ Θ ^ 3 * o + sc.T ^ (-(9 / 10 : ℝ)) :=
    add_nonneg (mul_nonneg (by positivity) h_o_nonneg) (Real.rpow_nonneg (by linarith) _)
  have epsilon1_nonneg : 0 ≤ 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀) :=
    add_nonneg (mul_nonneg (by positivity) (by linarith)) (Real.sqrt_nonneg _)
  have h_grid_bound : ∀ α : (Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
      5 * sc.n ≤ h_fiber_stalk_iso + (G' + 1) * (α.2 : ℕ) := fun α => he₀.trans (Nat.le_add_right _ _)
  have hfe : ∀ α : (Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
      h_fiber_stalk_iso + (G' + 1) * (α.2 : ℕ) + 2 * sc.n ≤ e' := by
    intro α
    have := Nat.mul_le_mul_left (G' + 1) (Nat.lt_succ_iff.1 α.2.2)
    omega
  have mul_le_linear_tower := mul_le_mul_of_nonneg_left linear_le_tower.le (Nat.cast_nonneg (α := ℝ) sc.n)
  have ramification_idx_eq := mul_le_mul_of_nonneg_right h_ea_le_epn h_log_two_nonneg_3.le
  obtain ⟨s2⟩ := hR' (P := subexponential_matrix.wrapped_shifted_frequency_grid r fun t : Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1)
    (m := r) (f := fun α => h_fiber_stalk_iso + (G' + 1) * (α.2 : ℕ)) N₃ hx star_ring_on_centralizer (by positivity) (le_of_eq (by ring))
    (mul_nonneg (by positivity) (by linarith)) h_derivative_extension h_nonneg_defect h_eq_image hrn
    ((mul_le_mul_of_nonneg_right e_le_ea_2 h_log_two_nonneg_3.le).trans mul_le_bound_3) (by linarith) epsilon1_nonneg hs
    (fun α => (reindexing_and_parameter_bounds.wt_properties_under_equiv hN α).1) h_grid_bound hfe
    (by calc (Θ ^ 12) ^ 25 = Θ ^ 300 := by ring
          _ ≤ _ := hN₃) param_ineq s1'
  have hwt := fun α : (Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1) => reindexing_and_parameter_bounds.wt_properties_under_equiv (h₀ := h₀) (N₂ := N₂) hN α
  set special_element_condition_special_element_closure_congruence : ℝ := ∑ α : (Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), grid_function_type.wt (subexponential_matrix.wrapped_shifted_frequency_grid r (fun t : Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1) α) η r 0 (subexponential_matrix.log_threshold_exponent η) with hWr
  set indistinguishability : ℝ := ∑ α : (Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), grid_function_type.wt (subexponential_matrix.wrapped_shifted_frequency_grid r (fun t : Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1) α) η r 0 (subexponential_matrix.log_threshold_exponent η) * ((h_fiber_stalk_iso + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ)
    with h_sign_zmod2
  have hsum : ∑ α : (Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), grid_function_type.wt (subexponential_matrix.wrapped_shifted_frequency_grid r (fun t : Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1) α) η r 0 (subexponential_matrix.log_threshold_exponent η) *
      ((e' : ℝ) - ((h_fiber_stalk_iso + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ)) = e' * special_element_condition_special_element_closure_congruence - indistinguishability := by
    rw [hWr, h_sign_zmod2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ => by ring
  have m_01_eq_ba : (1 : ℝ) ≤ Fintype.card (integral_section_main Φ β r × Fin N₂) := by exact_mod_cast Fintype.card_pos
  have sum_nonneg_5 : 0 ≤ special_element_condition_special_element_closure_congruence := Finset.sum_nonneg fun α _ => (hwt α).2.1
  have h_bound_106 : special_element_condition_special_element_closure_congruence ≤ r * (2 ^ h₀ * Fintype.card (integral_section_main Φ β r × Fin N₂)) := by
    rw [← h_card_le_injective, hWr]
    calc _ ≤ ∑ _α : (Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1), (r : ℝ) := Finset.sum_le_sum fun α _ => (hwt α).2.2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_congruence_bound : indistinguishability ≤ e' * special_element_condition_special_element_closure_congruence := by
    rw [h_sign_zmod2, hWr, Finset.mul_sum]
    refine Finset.sum_le_sum fun α _ => ?_
    rw [mul_comm (e' : ℝ)]
    have hle : h_fiber_stalk_iso + (G' + 1) * (α.2 : ℕ) ≤ e' := by have := hfe α; omega
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (hwt α).2.1
  have hW := reindexing_and_parameter_bounds.sum_bound_via_reindexing_reindexing_and_parameter_bounds (Φ := Φ) (h₀ := h₀) (N₂ := N₂) hN
  obtain ⟨local_cont_diff_congruence_2, h_double_ineq⟩ := reindexing_and_parameter_bounds.parametric_double_inequality (h := h) (n := sc.n) (r := r) (eA := eA) (e' := e') (H := 2 ^ h₀)
    (M₀ := Fintype.card (integral_section_main Φ β r × Fin N₂)) (N₃ := N₃) (special_element_condition_special_element_closure_congruence := special_element_condition_special_element_closure_congruence) (indistinguishability := indistinguishability) (E₁ := E₁) (D := D)
    (ε₁ := 2 ^ h₀ * (ε + η) + Real.sqrt (sc.n / 2 ^ h₀)) (C₂ := consistency_on_inl) (Θ := Θ)
    norm_le_one_2 hn2 (Nat.cast_nonneg _) (by exact_mod_cast hrn) h_approx_condition h_one_le_n3 m_01_eq_ba one_le_h (by linarith) (by linarith) e_le_ea_2
    (Nat.cast_nonneg _) epsilon1_nonneg hsn h_bound_19 hW h_nonvanishing_log sum_nonneg_5 h_bound_106 h_congruence_bound hΘ h_threshold_bound_6 theta_sum_bound hcard h_param_ineq_3 n_le_theta h_le_theta_2
  rw [← h_card_le_injective, ← hsum] at h_double_ineq local_cont_diff_congruence_2
  obtain ⟨s2', -⟩ := approximation_data_admissible_function_sieve.mono (le_max_left _ (0 : ℝ)) le_rfl le_rfl le_rfl s2
  have sigma_cube_fixes : (Fintype.card (((Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) : ℝ) ≤ Θ ^ 350 := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    calc _ ≤ Θ ^ 2 * Θ ^ 301 := mul_le_mul h_sigma_theta_unit h_param_ineq_3 (Nat.cast_nonneg _) (by positivity)
      _ = Θ ^ 303 := by ring
      _ ≤ Θ ^ 350 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have h_partial_rref : partial_rref_form ce mod_Mprime_lift h_sieve_result_3 B x witt_vector_root_data (Θ ^ 350) sc h η (Fintype.card (((Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃)) :=
    partial_rref_form.pow hx (by norm_num) sigma_cube_fixes (hst.mono hx (by omega) (by omega) le_rfl)
  have hsq : Real.sqrt N₃ ≤ Θ ^ 151 := by
    rw [show Θ ^ 151 = Real.sqrt ((Θ ^ 151) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    refine Real.sqrt_le_sqrt (h_param_ineq_3.trans ?_)
    rw [← pow_mul]; exact pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have valuation_compat : (Θ ^ 12) ^ 13 * Real.sqrt N₃ ≤ Θ ^ 350 := by
    calc _ ≤ (Θ ^ 12) ^ 13 * Θ ^ 151 := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = Θ ^ 307 := by ring
      _ ≤ Θ ^ 350 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
  have hfA : ∀ p : ((Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃, ((h_fiber_stalk_iso + (G' + 1) * (p.1.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ≤ witt_vector_root_data := fun p => by
    have hle : h_fiber_stalk_iso + (G' + 1) * (p.1.2 : ℕ) ≤ eA := by have := hfe p.1; omega
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) h_log_two_nonneg_3.le).trans mul_le_bound_3
  have ideal_ne_bot_2 : 0 ≤ N₃ * (h * indistinguishability * Real.log 2 + h * (Fintype.card ((Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) : ℝ) *
      (E₁ + (3 + 2 * consistency_on_inl) * sc.n ^ 2)) := by
    have h_sum_nonneg_2 : 0 ≤ indistinguishability := Finset.sum_nonneg fun α _ => mul_nonneg (hwt α).2.1 (Nat.cast_nonneg _)
    have hK0 : 0 ≤ (3 + 2 * consistency_on_inl) * (sc.n : ℝ) ^ 2 := mul_nonneg (by linarith) (by positivity)
    exact mul_nonneg (by linarith) (add_nonneg (mul_nonneg (mul_nonneg (by linarith) h_sum_nonneg_2) h_log_two_nonneg_3.le)
      (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by linarith)))
  obtain ⟨main_theorem_chain_2_main_implication_chains⟩ := hC' (P := fun p : ((Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃ => subexponential_matrix.wrapped_shifted_frequency_grid r (fun t : Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1) p.1) (m := r)
    (f := fun p : ((Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃ => h_fiber_stalk_iso + (G' + 1) * (p.1.2 : ℕ)) N₄ hx h_partial_rref (by positivity) valuation_compat
    (le_max_right _ _) (max_le h_double_ineq (by positivity))
    (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) h_nonneg_defect) (Real.rpow_nonneg (by linarith) _)) surj_witness_3 hrn hfA
    (by linarith) (by linarith) (fun p => (hwt p.1).1) (fun p => h_grid_bound p.1)
    (by calc (Θ ^ 350) ^ 2 = Θ ^ 700 := by ring
          _ ≤ _ := h_iterate_bound_7) bound_arg log_bound_16 s2'
  obtain ⟨main_theorem_chain_3_main_implication_chains⟩ := reindexing_and_parameter_bounds.nonempty_reindexing_product_type (fun s => h_fiber_stalk_iso + (G' + 1) * s) main_theorem_chain_2_main_implication_chains
  refine ⟨(approximation_data_admissible_function_sieve.mono ?_ ?_ ?_ ?_ main_theorem_chain_3_main_implication_chains).choose⟩
  · have hS : ∑ α : (Fin (grid_index_bounds.grid_size β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1), grid_function_type.wt (subexponential_matrix.wrapped_shifted_frequency_grid r (fun t : Fin (grid_index_bounds.grid_size β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1) α) η r 0 (subexponential_matrix.log_threshold_exponent η) *
        ((h_fiber_stalk_iso + (G' + 1) * (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 = N₃ * N₄ * indistinguishability * Real.log 2 := by
      rw [← Finset.sum_mul, h_sign_zmod2]
      congr 1
      exact reindexing_and_parameter_bounds.sum_reindexing_equality (fun s => h_fiber_stalk_iso + (G' + 1) * s)
    have h_house_bound_9 : (1 : ℝ) ≤ Fintype.card ((Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) := by
      rw [h_card_le_injective]; exact one_le_mul_of_one_le_of_one_le one_le_h m_01_eq_ba
    have hc3 : (Fintype.card (((Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) : ℝ) = Fintype.card ((Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) * N₃ := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    simp only [subexponential_matrix.total_weight_bound_gap_condition_sieve_construction]
    rw [hS, card_product_rearrangement β r h₀ N₂ N₃ N₄, hc3]
    refine (linear_inequality_bound_diophantine_sieve_existence (h := h) (indistinguishability := indistinguishability) (K := 3 + 2 * consistency_on_inl) (L := Real.log 2) (by linarith) h_one_le_n3 one_le_n4 h_house_bound_9 (by linarith) h_approx_condition hn2
      ?_).trans (le_of_eq ?_)
    · exact max_le local_cont_diff_congruence_2 ideal_ne_bot_2
    · ring
  · rw [card_product_rearrangement β r h₀ N₂ N₃ N₄]
  · exact h_log_deriv_inv
  · exact le_of_eq (by ring)

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence
