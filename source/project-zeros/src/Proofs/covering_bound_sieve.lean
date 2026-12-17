module

public import Proofs.diophantine_sieve_existence_2
public import Proofs.log_two_pow_bounds
public import Proofs.diophantine_sieve_existence_3
public import Proofs.diophantine_approximation
public import Proofs.sieve_support_threshold
public import Proofs.root_monotonicity_diophantine
public import Proofs.admissible_function_sieve
public import Proofs.weight_predicate_preservation
public import Proofs.bounded_index_compression_3
public import Proofs.exponential_power_bounds
public import Proofs.complex_inequality_bound
public import Proofs.theta_power_chain_inequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

set_option maxHeartbeats 800000 in
theorem existence_of_covering_bound_diophantine_sieve_existence (hH : uniform_nonempty_property) : ∃ h_threshold C₀ : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∀ β h_param_2 : ℝ, 0 < β → 0 < h_param_2 →
    ∃ (C : ℝ) (c : ℕ), 1 ≤ C ∧
    ∀ {B x witt_vector_root_data Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
      [Nonempty Φ] {local_embedding : Φ × Fin (r + 1) → grid_function_type} {k₀ : ℤ} {eq eq₁ : ℕ} {E D R o ν U δ δ₁ w_real : ℝ},
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (Fintype.card (integral_section_main Φ β r)) → large_params_struct h η β r k₀ →
    (ceiling_step_count β r : ℝ) ≤ witt_vector_root_data → 1 / β ≤ witt_vector_root_data → Real.exp (-(k₀ * η)) ≤ witt_vector_root_data →
    ∀ s : sieve_construction_estimates.weight_structure_sieve_construction_estimates w sc h η β r Φ (2 ^ eq) (2 ^ eq₁) local_embedding k₀ D R o ν (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ))),
    ∀ ζ : ∀ α : Φ × Fin (r + 1), structure_with_cell_distance_bound w sc (2 ^ eq) ((local_embedding α).iterative_join h η), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
    corner_distance_structure s.y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (w_real * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
    sc.T ^ (1 / 1000 : ℝ) / 8 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 4 → 0 ≤ R → R ≤ Θ →
    0 ≤ o → o ≤ sc.T ^ (-(13 / 20 : ℝ)) → r ≤ sc.n → (eq : ℝ) * Real.log 2 ≤ witt_vector_root_data →
    0 ≤ δ → δ ≤ 1 / 100 → 0 ≤ δ₁ → δ₁ ≤ 1 / 100 → 0 ≤ w_real → w_real ≤ 1 →
    0 ≤ E → E ≤ (sc.n : ℝ) ^ 3 → 0 ≤ D → D ≤ h * Θ →
    D ≤ h * (∑ α, grid_function_type.wt (local_embedding α) η r 0 ⌈Real.log 1.9 / η⌉) * (eq * Real.log 2) +
      h_param_2 * h * Fintype.card (Φ × Fin (r + 1)) * (E + sc.n ^ 2) →
    0 ≤ ν → ν ≤ Real.sqrt (h_param_2 * r * Fintype.card (Φ × Fin (r + 1))) →
    eq₁ ≤ eq → (eq : ℝ) - eq₁ ≤ h_param_2 * sc.n →
    3 * sc.n * Real.log sc.Y + (h_param_2 + 20) * sc.n + 4 * ceiling_step_count β r ≤ eq * Real.log 2 →
    (w_real + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2 ≤ (sc.n : ℝ) ^ 2 →
    Nonempty (approximation_data_admissible_function_sieve w sc h η (fun p : integral_section_main Φ β r × Fin ⌈Θ ^ 450⌉₊ => compute_shifted_sequence (β := β) h η p.1)
      (fun _ => 2 ^ (eq₁ - 3 * ceiling_step_count β r - 9 * sc.n))
      (h * (∑ p : integral_section_main Φ β r × Fin ⌈Θ ^ 450⌉₊, grid_function_type.wt (compute_shifted_sequence (β := β) h η p.1) η r 0 (subexponential_matrix.log_threshold_exponent η)) *
          ((eq₁ - 3 * ceiling_step_count β r - 9 * sc.n : ℕ) * Real.log 2) +
        C * h * Fintype.card (integral_section_main Φ β r × Fin ⌈Θ ^ 450⌉₊) * (E + sc.n ^ 2))
      (Θ ^ 2100) (Θ ^ 300 * (o + sc.T ^ (-(9 / 10 : ℝ))))
      (Real.sqrt (C * sc.n * (δ + δ₁ + Real.sqrt η)))) := by
  obtain ⟨param_zero, sieve_existence, C₁, hC₁, h_k_g_snd⟩ := main_existence_theorem_diophantine_sieve_existence_3 hH
  obtain ⟨term_coxbla, h_approx_8, hsplit⟩ := main_approximation_existence_diophantine_sieve_existence hH
  obtain ⟨h_composition, h_existence_7, C₃, nd_coeff_result, h_annulus_bound⟩ := main_existence_bound_theorem_diophantine_sieve_existence hH
  obtain ⟨h_main_exists, h_approx, C₄, -, multi_index_state_construction⟩ := existence_of_good_approximation_diophantine_sieve_existence hH
  obtain ⟨h_sieve_param, h_approximation_2, hsup⟩ := existence_of_bounded_approximation_with_exponential_decay hH
  refine ⟨param_zero + term_coxbla + h_composition + h_main_exists + h_sieve_param, sieve_existence + h_approx_8 + h_existence_7 + h_approx + h_approximation_2, fun ce hce β h_param_2 hβ h_last_arg_2 => ?_⟩
  obtain ⟨c₁, h_k_g_snd⟩ := h_k_g_snd ce (by omega)
  obtain ⟨c₂, hsplit⟩ := hsplit ce (by omega)
  obtain ⟨c₃, h_annulus_bound⟩ := h_annulus_bound ce (by omega)
  obtain ⟨c₄, multi_index_state_construction⟩ := multi_index_state_construction ce (by omega)
  obtain ⟨h_witness_20, hsup⟩ := hsup ce (by omega)
  have hA : 0 ≤ 60 / β + 1 := by positivity
  have h_orbit_sep : 0 ≤ (6 * (60 / β + 1) + 11 + 2 * h_param_2) + C₁ * ((60 / β + 1) + 2) * (h_param_2 + 1) + 2 +
      C₃ * (1 + (C₁ + 2)) := by
    have : 0 ≤ C₁ * ((60 / β + 1) + 2) * (h_param_2 + 1) := by
      have : (0 : ℝ) ≤ C₁ := by linarith
      positivity
    have : 0 ≤ C₃ * (1 + (C₁ + 2)) := by nlinarith
    linarith
  refine ⟨((6 * (60 / β + 1) + 11 + 2 * h_param_2) + C₁ * ((60 / β + 1) + 2) * (h_param_2 + 1) + 2 +
      C₃ * (1 + (C₁ + 2))) + 600, c₁ + 6 * c₂ + 18 * c₃ + 700 * c₄ + h_witness_20 + 2000000 + ⌈C₁⌉₊ + ⌈C₃⌉₊,
    by linarith, ?_⟩
  intro B x witt_vector_root_data Θ w sc h η r Φ _ _ _ local_embedding k₀ eq eq₁ E D R o ν U δ δ₁ w_real hx hS hN h_right_ne_zero h_valuation_bound_14 hX s ζ hζ box_extension_bound extension_defect threshold_bound_indexing_construction
    r_nonneg h_poly_eval_zero_2 h_o_nonneg ho hrn h_log_bound_32 h_delta_nonneg_3 hδ delta_sum_nonneg hδ₁ hε0 epsilon_minus_one_mem h_e_eq_zero hE hD0 h_threshold_bound_6 hD h_nonneg_12 hν h_ineq_3 hdiff hlo h_house_sum_bound
  set c := c₁ + 6 * c₂ + 18 * c₃ + 700 * c₄ + h_witness_20 + 2000000 + ⌈C₁⌉₊ + ⌈C₃⌉₊ with h_c_def_4
  set group_action_orbit_separation := (6 * (60 / β + 1) + 11 + 2 * h_param_2) + C₁ * ((60 / β + 1) + 2) * (h_param_2 + 1) + 2 +
      C₃ * (1 + (C₁ + 2)) with orbit_separation_2
  set N := ⌈Θ ^ 450⌉₊ with card_def_x
  set θ := (fractional_weight β r).toNNReal with h_theta_def
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have b_field : witt_vector_root_data ≤ Θ := hS.w_le_theta
  have h_cc_nonzero : 0 < η := hS.h_eta_pos_4
  have eta_le_one : η ≤ 1 / 10000 := hS.step.eta_le_s_neg_three
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have r_le_sc_n : (r : ℝ) ≤ sc.n := by exact_mod_cast hrn
  have ha0 : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have l_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have complexification_tensor_lift : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have norm_le_one_2 : 1 ≤ h := (one_le_pow₀ analytic_approx).trans hS.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by linarith
  have hc_le_n : 0 ≤ h_param_2 * sc.n := mul_nonneg h_last_arg_2.le quadratic_form_real_part_nonnegativity
  have log_lower_bound_2 : 1 ≤ Real.log (h * sc.T) := theta_power_chain_bounds.log_product_lower_bound_theta_power_chain_bounds norm_le_one_2 hT
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have derivation_valuation_transfer_from_hypotheses : (c : ℝ) ≤ sc.n := by
    calc (c : ℝ) = c * 1 := (mul_one _).symm
      _ ≤ c * Real.log (h * sc.T) := mul_le_mul_of_nonneg_left log_lower_bound_2 hc0
      _ ≤ sc.n := hS.log_bound_31
  have norm_inv_two_complex_le_one : (2000000 : ℝ) ≤ c := by exact_mod_cast (show 2000000 ≤ c by omega)
  have c1_le_n : C₁ ≤ sc.n :=
    ((Nat.le_ceil C₁).trans (by exact_mod_cast (show ⌈C₁⌉₊ ≤ c by omega))).trans derivation_valuation_transfer_from_hypotheses
  have c3_le_sc_n : C₃ ≤ sc.n :=
    ((Nat.le_ceil C₃).trans (by exact_mod_cast (show ⌈C₃⌉₊ ≤ c by omega))).trans derivation_valuation_transfer_from_hypotheses
  have h_case : Θ ^ c ≤ sc.T := hS.step.pow_le
  have h_100_le_pow9 : Θ ^ 9 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    power_and_exponential_bounds.theta_pow_le_T_pow_r h_defect_lower_bound h_case (by norm_num) (by push_cast; linarith)
  have h_theta_pow_bound : Θ ^ 460 ≤ sc.T ^ (1 / 2000 : ℝ) :=
    power_and_exponential_bounds.theta_pow_le_T_pow_r h_defect_lower_bound h_case (by norm_num) (by push_cast; linarith)
  have h_theta_bound_13 : Θ ^ 228 ≤ sc.T ^ (3 / 20 : ℝ) :=
    power_and_exponential_bounds.theta_pow_le_T_pow_r h_defect_lower_bound h_case (by norm_num) (by push_cast; linarith)
  obtain ⟨h_n_ne_zero, hn_apply⟩ := power_and_exponential_bounds.ceil_log_squared_bounds (Θ := Θ) (by linarith)
  have house_pow_le_pow_house : ∀ a b : ℕ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b hab => pow_le_pow_right₀ h_defect_lower_bound hab
  have mf_height_exponent_bound : 2 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) h_cast_nonneg_4
  have height_of_finite_family_nonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
  have h_matrix_eq_2 : (Fintype.card (integral_section_main Φ β r) : ℝ) ≤ Θ := hS.step.names
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h_pos_n : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have h_sqrt_pos := Real.sqrt_nonneg η
  obtain ⟨hsq, sq_nonneg_dist⟩ := theta_power_chain_bounds.sqrt_small_value_bounds h_cc_nonzero eta_le_one
  have delta_pow_ne_zero : 0 ≤ δ + Real.sqrt η := by linarith
  have h_sqrt_nonneg_3 : 0 ≤ 8 * δ₁ + Real.sqrt η := by linarith
  have h_nonneg_38 : 0 ≤ 2 * (δ + Real.sqrt η) + η := by linarith
  have h_nonneg_expr_5 : 0 ≤ 2 * (8 * δ₁ + Real.sqrt η) + η := by linarith
  have inv_pos_bound : 0 ≤ (sc.T)⁻¹ := inv_nonneg.mpr valuation_subring_integral.le
  have corollary_Q : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  have a_ne_zero : 0 ≤ sc.T ^ (-(13 / 20 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  have gaussian_sum : partial_rref_form ce c₁ sieve_existence B x witt_vector_root_data Θ sc h η (Fintype.card (integral_section_main Φ β r)) :=
    partial_rref_form.mono hx (by omega) (by omega) le_rfl hS
  have partial_rref_form_3 : partial_rref_form ce h_witness_20 h_approximation_2 B x witt_vector_root_data Θ sc h η (Fintype.card (integral_section_main Φ β r)) :=
    partial_rref_form.mono hx (by omega) (by omega) le_rfl hS
  have h_card_bound_48 : ((2 * Fintype.card (integral_section_main Φ β r) : ℕ) : ℝ) ≤ Θ ^ 6 := by
    push_cast; linarith [house_pow_le_pow_house 2 6 (by norm_num)]
  have h_card_bound_54 : ((2 * Fintype.card (integral_section_main Φ β r) : ℕ) : ℝ) ≤ Θ ^ 18 := by
    push_cast; linarith [house_pow_le_pow_house 2 18 (by norm_num)]
  have h_size_component_2 : ((Fintype.card (integral_section_main Φ β r × Fin N) : ℕ) : ℝ) ≤ Θ ^ 700 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast
    calc (Fintype.card (integral_section_main Φ β r) : ℝ) * N ≤ Θ * Θ ^ 451 := mul_le_mul h_matrix_eq_2 h_n_ne_zero valuation_bound_submodule_2 h_cast_nonneg_4
      _ = Θ ^ 452 := by ring
      _ ≤ Θ ^ 700 := house_pow_le_pow_house _ _ (by norm_num)
  have h_rref : partial_rref_form ce c₂ h_approx_8 B x witt_vector_root_data (Θ ^ 6) sc h η (2 * Fintype.card (integral_section_main Φ β r)) :=
    partial_rref_form.pow hx (by norm_num) h_card_bound_48 (partial_rref_form.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  have partial_rref_bound : partial_rref_form ce c₃ h_existence_7 B x witt_vector_root_data (Θ ^ 18) sc h η (2 * Fintype.card (integral_section_main Φ β r)) :=
    partial_rref_form.pow hx (by norm_num) h_card_bound_54 (partial_rref_form.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  have h_partial_rref_2 : partial_rref_form ce c₄ h_approx B x witt_vector_root_data (Θ ^ 700) sc h η (Fintype.card (integral_section_main Φ β r × Fin N)) :=
    partial_rref_form.pow hx (by norm_num) h_size_component_2 (partial_rref_form.mono (c := c) hx (by omega) (by omega) le_rfl hS)
  obtain ⟨h_interval_shift, h_entrywise_congruence, h_all_in_k0, b_in_k0, h_p_injective, h_root_degree_bound, hUt⟩ := theta_power_chain_bounds.interval_shift_bounds hΘ h_100_le_pow9 extension_defect threshold_bound_indexing_construction
  obtain ⟨-, hsupp⟩ := hsup (w := w) (m := r) hx partial_rref_form_3 hN.k_nonpositive hX hrn hUt
  have hX1 : 1 ≤ Real.exp (-(k₀ * η)) := by
    apply Real.one_le_exp
    have : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hN.k_nonpositive
    exact neg_nonneg.mpr (mul_nonpos_iff.mpr (Or.inr ⟨this, h_cc_nonzero.le⟩))
  have log_eight_eq : 0 ≤ Real.log (8 * Real.exp (-(k₀ * η))) := Real.log_nonneg (by linarith)
  have h_nnreal_lo : (sc.n : ℝ) ≤ 3 * sc.n * Real.log sc.Y := by
    have : (0 : ℝ) ≤ r * Real.log (8 * Real.exp (-(k₀ * η))) := mul_nonneg hr0 log_eight_eq
    linarith
  have eq_le_eq : (eq₁ : ℝ) ≤ eq := by exact_mod_cast h_ineq_3
  have heqL : (eq : ℝ) * Real.log 2 ≤ eq := mul_le_of_le_one_right (Nat.cast_nonneg _) complexification_tensor_lift
  have h_pow_ne_zero_5 : 20 * (sc.n : ℝ) ≤ witt_vector_root_data := by linarith
  have h_degree_bound_8 : 20 * (sc.n : ℝ) ≤ eq := by linarith
  have h_mul_le_10 : h_param_2 * sc.n ≤ witt_vector_root_data := by linarith
  have logHeight_nat_bound : 4 * ceiling_step_count β r + 20 * sc.n ≤ eq₁ := by
    have : ((4 * ceiling_step_count β r + 20 * sc.n : ℕ) : ℝ) ≤ eq₁ := by push_cast; linarith
    exact_mod_cast this
  have nat_cast_sub_eq : ((eq₁ - 3 * ceiling_step_count β r - 8 * sc.n : ℕ) : ℝ) = eq₁ - 3 * ceiling_step_count β r - 8 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq₁ - 3 * ceiling_step_count β r - 8 * sc.n + 3 * ceiling_step_count β r + 8 * sc.n = eq₁ by omega)
    push_cast at this; linarith
  have h_nat_cast_eq : ((eq - 3 * ceiling_step_count β r - 2 * sc.n : ℕ) : ℝ) = eq - 3 * ceiling_step_count β r - 2 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq - 3 * ceiling_step_count β r - 2 * sc.n + 3 * ceiling_step_count β r + 2 * sc.n = eq by omega)
    push_cast at this; linarith
  have cast_eq_2 : ((eq₁ - 3 * ceiling_step_count β r - 9 * sc.n : ℕ) : ℝ) = eq₁ - 3 * ceiling_step_count β r - 9 * sc.n := by
    have := congrArg (fun m : ℕ => (m : ℝ))
      (show eq₁ - 3 * ceiling_step_count β r - 9 * sc.n + 3 * ceiling_step_count β r + 9 * sc.n = eq₁ by omega)
    push_cast at this; linarith
  have log_inequality_bound : 3 * sc.n * Real.log sc.Y ≤ ((eq₁ - 3 * ceiling_step_count β r - 8 * sc.n : ℕ) : ℝ) * Real.log 2 := by
    rw [nat_cast_sub_eq]; exact theta_power_chain_bounds.lower_bound_times_p l_pos complexification_tensor_lift hc_le_n quadratic_form_real_part_nonnegativity ha0 hdiff hlo
  have h_log_bound_23 : r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤
      ((eq₁ - 3 * ceiling_step_count β r - 8 * sc.n : ℕ) : ℝ) * Real.log 2 := hsupp.trans log_inequality_bound
  have hmono : ∀ a b : ℕ, a ≤ b → (a : ℝ) * Real.log 2 ≤ b * Real.log 2 := fun a b hab =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hab) l_pos.le
  have log_exp_bound_2 : r * Real.log (8 * Real.exp (-(k₀ * η))) + sc.n ≤
      ((eq₁ - 3 * ceiling_step_count β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 := h_log_bound_23.trans (hmono _ _ (by omega))
  have h_log_bound_95 : 3 * sc.n * Real.log sc.Y ≤ ((eq - 3 * ceiling_step_count β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    log_inequality_bound.trans (hmono _ _ (by omega))
  have h_log_ineq : 3 * sc.n * Real.log sc.Y ≤ ((eq - 3 * ceiling_step_count β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    h_log_bound_95.trans (hmono _ _ (by omega))
  have h_log_bound_86 : ((eq - 3 * ceiling_step_count β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ witt_vector_root_data := (hmono _ _ (by omega)).trans h_log_bound_32
  have h_log_bound_93 : ((eq - 3 * ceiling_step_count β r - 4 * sc.n : ℕ) : ℝ) * Real.log 2 ≤ witt_vector_root_data := (hmono _ _ (by omega)).trans h_log_bound_32
  have c_plus_eps_pos : C₁ * w_real ≤ 1 / 400 := theta_power_chain_bounds.epsilon_s_times_nq_bound hε0 h_sqrt_pos hn1 h_degree_bound_8 c1_le_n h_house_sum_bound
  have epsilon1_nonneg : 0 ≤ C₁ * w_real + Real.sqrt η := add_nonneg (mul_nonneg (by linarith) hε0) h_sqrt_pos
  have hε₁ : C₁ * w_real + Real.sqrt η ≤ 1 := by linarith
  have nonneg_sqrt_expr : 0 ≤ C₁ * w_real + Real.sqrt η + η := by linarith
  have hε₂ : C₁ * w_real + Real.sqrt η + η ≤ 1 / 2 := by linarith
  have hδ₂ : 2 * (δ + Real.sqrt η) + η ≤ 1 := by linarith
  have delta_eta_bound : 2 * (8 * δ₁ + Real.sqrt η) + η ≤ 1 := by linarith
  have ho' : o ≤ sc.T ^ (-(1 / 2 : ℝ)) := ho.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  obtain ⟨ho₁, ho₂, h_bounded_integral, support_finite_2⟩ := theta_power_chain_bounds.theta_o_power_chain_inequalities hΘ analytic_approx h_theta_bound_13 h_o_nonneg ho (Real.sqrt_nonneg _) hn_apply
  obtain ⟨n_upper_bound, mul_inv_cancel_2, hΛ, he₀⟩ := theta_power_chain_bounds.nsmul_2 hΘ analytic_approx h_theta_pow_bound valuation_bound_submodule_2 h_n_ne_zero (Real.sqrt_nonneg _) hn_apply
  have h_sq_bound_3 : ν ^ 2 ≤ Fintype.card (Φ × Fin (r + 1)) * (h_param_2 * r) := by
    have h0 : 0 ≤ h_param_2 * r * Fintype.card (Φ × Fin (r + 1)) :=
      mul_nonneg (mul_nonneg h_last_arg_2.le hr0) (Nat.cast_nonneg _)
    have := pow_le_pow_left₀ h_nonneg_12 hν 2
    rw [Real.sq_sqrt h0] at this
    linarith
  have nu_map_le_sub : h_param_2 * r ≤ Θ := by
    have := mul_le_mul_of_nonneg_left r_le_sc_n h_last_arg_2.le
    linarith
  obtain ⟨u, h_product_bound_7⟩ := h_k_g_snd (e' := eq - 3 * ceiling_step_count β r - 2 * sc.n) (e₂ := eq₁ - 3 * ceiling_step_count β r - 4 * sc.n) (r_real := h_param_2 * r)
    hx gaussian_sum hN h_right_ne_zero h_valuation_bound_14 hX s h_interval_shift h_entrywise_congruence r_nonneg h_poly_eval_zero_2 hD0 h_threshold_bound_6 h_o_nonneg ho' hrn h_log_bound_32 h_delta_nonneg_3 (by linarith) delta_sum_nonneg (by linarith) h_nonneg_12
    h_sq_bound_3 nu_map_le_sub (by omega) (by omega) (by omega) log_exp_bound_2
  have left_kernel_of_one_minus_eps := h_product_bound_7 h_log_ineq ζ hζ w_real hε0 epsilon_minus_one_mem box_extension_bound
  have h_ball_bound_2 : subexponential_matrix.log_threshold_exponent η ≤ log_two_over_eta_ceil η :=
    Int.ceil_mono (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by norm_num)) h_cc_nonzero.le)
  have intro_hypothesis : ∀ P : grid_function_type, P.valid_encoding_structure_conditional_midpoint_protocol r 0 (subexponential_matrix.log_threshold_exponent η) → P.valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := fun P hP =>
    ⟨hP.1, hP.2.1, hP.2.2.1, fun j k hjk =>
      ⟨le_trans hN.k_nonpositive (hP.2.2.2 j k hjk).1, lt_of_lt_of_le (hP.2.2.2 j k hjk).2 h_ball_bound_2⟩⟩
  have h_valid_encoding_7 : ∀ x : integral_section_main Φ β r, (apply_scaled_map (β := β) h η local_embedding x).valid_encoding_structure_conditional_midpoint_protocol r 0 (subexponential_matrix.log_threshold_exponent η) := lifted_poly_coefficient_bound hN (poly_coefficient_bound hN s)
  have valid_encoding_cond_2 : ∀ x : integral_section_main Φ β r, (compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η x).valid_encoding_structure_conditional_midpoint_protocol r 0 (subexponential_matrix.log_threshold_exponent η) :=
    remainder_poly_coefficient_bound hN
  have h_holds_free_eval : ∀ x : integral_section_main Φ β r, (apply_scaled_map (β := β) h η local_embedding x).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := fun x => intro_hypothesis _ (h_valid_encoding_7 x)
  have h_valid_encoding_2 : ∀ x : integral_section_main Φ β r, (compute_scaled_config (Φ := Φ) (β := β) (r := r) h η k₀ x).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := fun x =>
    spectral_character_approximation.main_sieve_estimate.predicate_preservation_via_indexed_construction hN x.1.2 (Nat.lt_succ_iff.mp x.2.isLt)
  have h_valid : ∀ x : integral_section_main Φ β r, (compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η x).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := fun x =>
    spectral_character_approximation.main_sieve_estimate.bounded_index_compression.property_via_bounded_index_compression_2 hN.h_pos hN.h_eta_pos_4 hN.beta_pos_x hN.beta_bound_4 hN.h_r_ge_one_2 hN.k_nonpositive x
  have h_siegel_exists : 0 ≤ fractional_weight β r := by linarith [(parameter_ratio_bounds hN).1]
  have theta_def_2 : (θ : ℝ) = fractional_weight β r := by rw [h_theta_def]; exact Real.coe_toNNReal _ h_siegel_exists
  have inv_t_le : (sc.T)⁻¹ ≤ (θ : ℝ) := by
    rw [theta_def_2]
    have : (sc.T)⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith [(parameter_ratio_bounds hN).1]
  have h_theta_le_bound_2 : (θ : ℝ) ≤ 1 := by rw [theta_def_2]; exact (parameter_ratio_bounds hN).2
  have hS0 : 0 ≤ ∑ l, (normalized_level_factor β r l : ℝ) := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have h_s_bound : ∑ l, (normalized_level_factor β r l : ℝ) ≤ ceiling_step_count β r + 1 := sum_bounded_by_card hN
  have c1_le_theta : C₁ ≤ Θ := by linarith
  have h_closure_prop_2 : (total_step_count β r : ℝ) = ceiling_step_count β r + 2 * r := by simp [total_step_count]
  obtain ⟨h_d1_nonneg, h_pt_bound⟩ := theta_power_chain_bounds.map_contracting (S := ∑ l, (normalized_level_factor β r l : ℝ)) (W := (Fintype.card (integral_section_main Φ β r) : ℝ))
    (ρ := (total_step_count β r : ℝ)) (X := h_param_2 * r + 1) hΘ hS0 (by linarith) hD0 h_threshold_bound_6 (by linarith) c1_le_theta height_bound_with_discriminant_height_and_lattice_definitions
    (Nat.cast_nonneg _) h_matrix_eq_2 (Nat.cast_nonneg _) (by linarith)
    (add_nonneg (mul_nonneg h_last_arg_2.le hr0) zero_le_one) (by linarith)
  have obtain_extra_2 : (∑ l, (normalized_level_factor β r l : ℝ)) * D + C₁ * h * Fintype.card (integral_section_main Φ β r) * total_step_count β r * (h_param_2 * r + 1) ≤
      h * Θ ^ 6 := by linarith
  obtain ⟨group_span_via_action⟩ := hsplit (K := apply_scaled_map (β := β) h η local_embedding) (P' := compute_scaled_config (Φ := Φ) (β := β) (r := r) h η k₀)
    (P := compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η) (m := r) (e := eq - 3 * ceiling_step_count β r - 2 * sc.n)
    (ex := eq - 3 * ceiling_step_count β r - 4 * sc.n) (e₂ := eq₁ - 3 * ceiling_step_count β r - 4 * sc.n) (e₃ := eq₁ - 3 * ceiling_step_count β r - 8 * sc.n)
    (ε := C₁ * w_real + Real.sqrt η) (U := U - 3 * Θ) (R := Θ ^ 6) θ u.u hx h_rref hN.k_nonpositive hX hrn h_holds_free_eval h_valid_encoding_2 h_valid inv_t_le
    h_theta_le_bound_2 (lifted_minus_ratio_equals_remainder hN s) (alt_lifted_minus_ratio_equals_remainder hN) h_all_in_k0 b_in_k0 (by positivity) le_rfl h_d1_nonneg obtain_extra_2
    (add_nonneg (mul_nonneg h_cast_nonneg_4 h_o_nonneg) corollary_Q) ho₁ h_log_bound_86 delta_pow_ne_zero (by linarith) h_sqrt_nonneg_3 (by linarith) epsilon1_nonneg hε₁ h_log_ineq
    (by omega) (by omega) (by omega) (by omega) h_log_bound_23 left_kernel_of_one_minus_eps u.rat u.abv u.upper u.mod
  have h_pow_six_cubed : (Θ ^ 6) ^ 3 ≤ Θ ^ 18 := by rw [← pow_mul]
  have d_bound : (∑ l, (normalized_level_factor β r l : ℝ)) * D + C₁ * h * Fintype.card (integral_section_main Φ β r) * total_step_count β r * (h_param_2 * r + 1) + h ≤
      h * Θ ^ 18 := h_pt_bound.trans (mul_le_mul_of_nonneg_left (house_pow_le_pow_house 6 18 (by norm_num)) height_bound_with_discriminant_height_and_lattice_definitions)
  have scaled_sq_le_n : (Θ ^ 18) ^ 25 ≤ (N : ℝ) := by rw [← pow_mul]; exact Nat.le_ceil _
  have blocks_eq : (22 : ℝ) ≤ Θ ^ 18 := by linarith [le_self_pow₀ h_defect_lower_bound (show 18 ≠ 0 by norm_num)]
  have t_inv_span_singleton : (sc.T)⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  obtain ⟨v, h_aux_result, h_third_5, h_fourth_3, h_last_component_36⟩ := h_annulus_bound N hx partial_rref_bound h_p_injective h_root_degree_bound (by positivity) h_pow_six_cubed (by linarith) d_bound
    (add_nonneg (add_nonneg (mul_nonneg h_cast_nonneg_4 h_o_nonneg) corollary_Q) corollary_Q) ho₂ hrn h_log_bound_86 h_nonneg_38 hδ₂ h_nonneg_expr_5 delta_eta_bound nonneg_sqrt_expr hε₂ h_valid_encoding_7 valid_encoding_cond_2 (by norm_num) blocks_eq inv_pos_bound t_inv_span_singleton
    (by omega) h_log_bound_95 scaled_sq_le_n n_upper_bound group_span_via_action
  set D₃ : ℝ := (N : ℝ) * ((∑ l, (normalized_level_factor β r l : ℝ)) * D + C₁ * h * Fintype.card (integral_section_main Φ β r) * total_step_count β r *
      (h_param_2 * r + 1) + h - h * (∑ α, grid_function_type.wt (cap_threshold θ (apply_scaled_map (β := β) h η local_embedding) α) η r 0 (subexponential_matrix.log_threshold_exponent η)) *
      ((eq - 3 * ceiling_step_count β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) +
      C₃ * h * Fintype.card (integral_section_main Φ β r) * N * ((sc.n : ℝ) ^ 2 + (C₁ * w_real + Real.sqrt η + η) * sc.n *
        (((eq - 3 * ceiling_step_count β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2) with rewritten_expr
  have hv' : shift_invariance_bounds v ((Θ ^ 18) ^ 13 * Real.sqrt N) (max D₃ 0)
      (Real.sqrt N * (Θ * o + sc.T ^ (-(9 / 10 : ℝ)) + sc.T ^ (-(9 / 10 : ℝ))) + sc.T ^ (-(9 / 10 : ℝ))) :=
    predicate_monotone_upper_predicate_height_bounds h_aux_result le_rfl (le_max_left _ _) le_rfl
  have h_eta_le_one : η ≤ 1 / 10 ^ 4 := le_of_le_of_eq eta_le_one (by norm_num)
  have jordan_hom_nonneg : 0 ≤ ∑ x, grid_function_type.wt (cap_threshold θ (apply_scaled_map (β := β) h η local_embedding) x) η r 0 (subexponential_matrix.log_threshold_exponent η) :=
    Finset.sum_nonneg fun x _ => (wt_at_threshold_le_m h_cc_nonzero h_eta_le_one ((scaled_poly_preserves_bound θ h_valid_encoding_7 x).2.1)).1
  have h_span_nonneg : 0 ≤ ∑ x, grid_function_type.wt (compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η x) η r 0 (subexponential_matrix.log_threshold_exponent η) :=
    Finset.sum_nonneg fun x _ => (wt_at_threshold_le_m h_cc_nonzero h_eta_le_one ((valid_encoding_cond_2 x).2.1)).1
  have h_nonneg_log_2 : 0 ≤ ((eq - 3 * ceiling_step_count β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) l_pos.le
  have max_bound_2 : max D₃ 0 ≤ h * Θ ^ 700 := by
    refine max_le ?_ (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions (by positivity))
    exact theta_power_chain_bounds.weighted_expression_bounded_by_theta_700 hΘ valuation_bound_submodule_2 h_n_ne_zero h_pt_bound
      (mul_nonneg (mul_nonneg (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions jordan_hom_nonneg) (Nat.cast_nonneg _)) l_pos.le) (by linarith) (by linarith) height_bound_with_discriminant_height_and_lattice_definitions
      (Nat.cast_nonneg _) h_matrix_eq_2 quadratic_form_real_part_nonnegativity (by linarith) nonneg_sqrt_expr (by linarith) h_nonneg_log_2 (by linarith)
  have h_valid_encoding_8 : ∀ p : integral_section_main Φ β r × Fin N, (compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η p.1).valid_encoding_structure_conditional_midpoint_protocol r 0 (subexponential_matrix.log_threshold_exponent η) :=
    fun p => remainder_poly_coefficient_bound hN p.1
  haveI : Nonempty (Fin N) := ⟨⟨0, h_pos_n⟩⟩
  obtain ⟨st⟩ := multi_index_state_construction (P := fun p : integral_section_main Φ β r × Fin N => compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η p.1) (m := r)
    (e₃ := eq₁ - 3 * ceiling_step_count β r - 8 * sc.n) (e'' := eq₁ - 3 * ceiling_step_count β r - 9 * sc.n) v hx h_partial_rref_2 h_p_injective h_root_degree_bound (by positivity) mul_inv_cancel_2
    (le_max_right _ _) max_bound_2 (add_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (add_nonneg (mul_nonneg h_cast_nonneg_4 h_o_nonneg) corollary_Q) corollary_Q)) corollary_Q) h_bounded_integral hrn h_log_bound_93 h_nonneg_38 hδ₂ h_nonneg_expr_5 delta_eta_bound h_valid_encoding_8
    hv' h_fourth_3 h_last_component_36 (by positivity) hΛ (mul_nonneg (by positivity) inv_pos_bound) he₀ h_third_5 (by omega) (by omega) (by omega)
  have hM1 : (1 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := by exact_mod_cast Fintype.card_pos
  have h_card_roots_eq_deg : (Fintype.card (integral_section_main Φ β r) : ℝ) = Fintype.card (Φ × Fin (r + 1)) * ((ceiling_step_count β r : ℝ) + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)), Fintype.card_fin]; push_cast; ring
  have wt_sum_le : ∑ x, grid_function_type.wt (cap_threshold θ (apply_scaled_map (β := β) h η local_embedding) x) η r 0 (subexponential_matrix.log_threshold_exponent η) ≤
      Fintype.card (Φ × Fin (r + 1)) * ((ceiling_step_count β r : ℝ) + 1) * r := by
    rw [← h_card_roots_eq_deg]
    calc _ ≤ ∑ _x : integral_section_main Φ β r, (r : ℝ) :=
          Finset.sum_le_sum fun x _ => (wt_at_threshold_le_m h_cc_nonzero h_eta_le_one ((scaled_poly_preserves_bound θ h_valid_encoding_7 x).2.1)).2
      _ = _ := by simp
  have h_weight_sum_bound : ∑ x, grid_function_type.wt (compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η x) η r 0 (subexponential_matrix.log_threshold_exponent η) ≤
      Fintype.card (Φ × Fin (r + 1)) * ((ceiling_step_count β r : ℝ) + 1) * r := by
    rw [← h_card_roots_eq_deg]
    calc _ ≤ ∑ _x : integral_section_main Φ β r, (r : ℝ) :=
          Finset.sum_le_sum fun x _ => (wt_at_threshold_le_m h_cc_nonzero h_eta_le_one ((valid_encoding_cond_2 x).2.1)).2
      _ = _ := by simp
  have h_holomorphic_inv : (∑ l, (normalized_level_factor β r l : ℝ)) * (∑ α, grid_function_type.wt (local_embedding α) η r 0 ⌈Real.log 1.9 / η⌉) =
      ∑ x : integral_section_main Φ β r, grid_function_type.wt (apply_scaled_map (β := β) h η local_embedding x) η r 0 (subexponential_matrix.log_threshold_exponent η) := by
    rw [sum_factorization_diophantine_sieve_existence hN local_embedding]
    congr 1
    exact Finset.sum_congr rfl fun α _ => (weight_level_equality hN s α).symm
  have flat_instance_2 : (ceiling_step_count β r : ℝ) ≤ (60 / β + 1) * sc.n := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 60 * (r : ℝ) / β from div_nonneg (by positivity) hβ.le)
    have h2 : 60 * (r : ℝ) / β ≤ 60 / β * sc.n := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hβ.le
    have h3 : (ceiling_step_count β r : ℝ) = (⌈60 * (r : ℝ) / β⌉₊ : ℝ) := rfl
    rw [h3]; linarith
  have h_upper_bound_2 : (C₁ * w_real + Real.sqrt η + η) * sc.n * (((eq - 3 * ceiling_step_count β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2 ≤
      (C₁ + 2) * (sc.n : ℝ) ^ 2 := by
    have residual_vector : 1 * Real.sqrt η ≤ (C₁ + 1) * Real.sqrt η := mul_le_mul_of_nonneg_right (by linarith) h_sqrt_pos
    have one_le_y_x : C₁ * w_real + Real.sqrt η + η ≤ (C₁ + 2) * (w_real + Real.sqrt η) := by linarith
    have y2 : (((eq - 3 * ceiling_step_count β r - 2 * sc.n : ℕ) : ℝ) * Real.log 2) ^ 2 ≤ (eq : ℝ) ^ 2 :=
      pow_le_pow_left₀ h_nonneg_log_2 ((hmono _ _ (by omega)).trans heqL) 2
    calc _ ≤ (C₁ + 2) * (w_real + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right one_le_y_x quadratic_form_real_part_nonnegativity) y2 (sq_nonneg _)
            (mul_nonneg (mul_nonneg (by linarith) (by linarith)) quadratic_form_real_part_nonnegativity)
      _ = (C₁ + 2) * ((w_real + Real.sqrt η) * sc.n * (eq : ℝ) ^ 2) := by ring
      _ ≤ (C₁ + 2) * (sc.n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h_house_sum_bound (by linarith)
  have homogeneous_approx_4 := complex_inequality_bound.complex_inequality_bound_2 (h := h) (N := (N : ℝ)) (M := (Fintype.card (Φ × Fin (r + 1)) : ℝ))
    (n := (sc.n : ℝ)) (r := (r : ℝ)) (r' := (ceiling_step_count β r : ℝ)) (ρ := (total_step_count β r : ℝ)) (h_param_2 := h_param_2) (C₁ := C₁) (C₃ := C₃)
    (E := E) (D := D) (ε := C₁ * w_real + Real.sqrt η + η) (L := Real.log 2) (A := 60 / β + 1) (K₁ := C₁ + 2)
    (eq := (eq : ℝ)) (eA := ((eq₁ - 3 * ceiling_step_count β r - 9 * sc.n : ℕ) : ℝ)) (e' := ((eq - 3 * ceiling_step_count β r - 2 * sc.n : ℕ) : ℝ))
    height_bound_with_discriminant_height_and_lattice_definitions (by exact_mod_cast h_pos_n) hM1 hn1 hr0 r_le_sc_n ha0 hA flat_instance_2 h_closure_prop_2 h_last_arg_2.le (by linarith) (by linarith) h_e_eq_zero l_pos.le
    complexification_tensor_lift hD hS0 h_s_bound h_holomorphic_inv (weight_sum_split hN s) jordan_hom_nonneg wt_sum_le h_span_nonneg h_weight_sum_bound (by rw [h_nat_cast_eq]; linarith)
    (by rw [h_nat_cast_eq]; linarith) (by rw [cast_eq_2]; linarith) (by rw [cast_eq_2]; linarith) (by linarith) h_upper_bound_2
  have d3_bound : D₃ + h ≤ h * ((N : ℝ) * ∑ x, grid_function_type.wt (compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η x) η r 0 (subexponential_matrix.log_threshold_exponent η)) *
      (((eq₁ - 3 * ceiling_step_count β r - 9 * sc.n : ℕ) : ℝ) * Real.log 2) +
      group_action_orbit_separation * h * (Fintype.card (Φ × Fin (r + 1)) * ((ceiling_step_count β r : ℝ) + 1) * N) * (E + (sc.n : ℝ) ^ 2) := by
    rw [rewritten_expr, h_card_roots_eq_deg]; exact homogeneous_approx_4
  have h_extra_16 : ∑ p : integral_section_main Φ β r × Fin N, grid_function_type.wt (compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η p.1) η r 0 (subexponential_matrix.log_threshold_exponent η) =
      (N : ℝ) * ∑ x, grid_function_type.wt (compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η x) η r 0 (subexponential_matrix.log_threshold_exponent η) := by
    rw [Fintype.sum_prod_type]; simp [Finset.mul_sum]
  have card_product_eq_3 : ((Fintype.card (integral_section_main Φ β r × Fin N) : ℕ) : ℝ) =
      Fintype.card (Φ × Fin (r + 1)) * ((ceiling_step_count β r : ℝ) + 1) * N := by
    rw [Fintype.card_prod (integral_section_main Φ β r), Fintype.card_fin]; push_cast; rw [h_card_roots_eq_deg]
  refine (approximation_data_admissible_function_sieve.mono ?_ ?_ ?_ ?_ st).elim fun s' _ => ⟨s'⟩
  · rw [h_extra_16, card_product_eq_3]
    refine theta_power_chain_bounds.max_bound_with_coefficient_boost height_bound_with_discriminant_height_and_lattice_definitions ?_ ?_ h_e_eq_zero hn1 h_orbit_sep d3_bound
    · exact mul_nonneg (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions (mul_nonneg valuation_bound_submodule_2 h_span_nonneg)) (mul_nonneg (Nat.cast_nonneg _) l_pos.le)
    · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 (by linarith))
        (by exact_mod_cast h_pos_n)
  · rw [← pow_mul]
  · exact support_finite_2
  · exact theta_power_chain_bounds.limit_is_lipschitz quadratic_form_real_part_nonnegativity h_delta_nonneg_3 delta_sum_nonneg h_sqrt_pos sq_nonneg_dist (by linarith)

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence
