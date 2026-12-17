module
public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.sieve_threshold_existence_2
public import Proofs.parameter_threshold_bounds
public import Proofs.sieve_solution_extension
public import Proofs.equiv_sieve_transfer
public import Proofs.entropy_threshold_bounds
public import Proofs.predicate_monotonicity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem main_existence_theorem_main_existence_framework_2_3 (hH : uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∀ cp : ℝ, 0 < cp →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N₀ κ : ℕ) (E ρ o ε U δ : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → 1 ≤ x → sc.n = n → threshold_conditions c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → cp * m ≤ 3 * r → r < m → m ≤ n → parameter_conditions η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ ((N₀ * κ : ℕ) : ℝ) → ((N₀ * κ : ℕ) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side →
    side * Real.log 2 ≤ Θ → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side →
    η ≤ (side * Real.log 2) ^ (-3 : ℝ) → 0 ≤ E →
    ((N₀ * κ : ℕ) : ℝ) * (h * (Fintype.card Λ * (m + 1)) * (m * (side * Real.log 2)) +
      h * (Fintype.card Λ * (m + 1)) * E) ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    existence_of_struct_with_lwe_rounding_property w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (approximation_data_structure_sieve_construction_estimates w sc h η ((constrained_pair_type m r Λ × Fin N₀) × Fin κ) (fun α => shifted_function_by_pair f α.1.1) (2 ^ side)
      (h * (∑ α : (constrained_pair_type m r Λ × Fin N₀) × Fin κ, grid_function_type.wt (grid_function_type.exists_J_prime_halved (shifted_function_by_pair f α.1.1)) η m 0 (log_threshold_exponent η)) *
          (side * Real.log 2) +
        h * Fintype.card ((constrained_pair_type m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε)
      (Θ ^ C * ((N₀ * κ : ℕ) : ℝ)) (sqrt_N0_kappa_times_o_plus_T_pow N₀ κ sc.T o) (C * ε + zmod_equidistribution_main.sieve_decay_power sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c * Real.log sc.T) (C * δ + zmod_equidistribution_main.sieve_decay_power sc 9)) := by
  obtain ⟨h_threshold, hK⟩ := spectral_character_approximation.sieve_construction_estimates.main_existence_with_parameters_sieve_construction_estimates hH
  refine ⟨h_threshold, fun ce hce cp hcp => ?_⟩
  obtain ⟨C₁, hC₁, hK2⟩ := hK cp hcp
  refine ⟨C₁, hC₁, fun C hC => ?_⟩
  obtain ⟨c₁, h_one_le_pow_2⟩ := hK2 ce hce
  refine ⟨max c₁ 1, fun c hc => ?_⟩
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N₀ κ E ρ o ε U δ hs hx hn hS log_norm_sub_log_two h_c_eq_c_prime hrm hmn hW hf h_inner_product_bound_7 h_meet_step
    he log_pow_eq hY hη hE interpolation_eq_sum hρ hε0 epsilon_minus_one_mem h_o_nonneg h_eq_image hδ extension_defect threshold_bound_indexing_construction term_kgdqez
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have h_geom_decay_ne_zero : (c₁ : ℝ) ≤ c := by exact_mod_cast hc1
  have hcone : 1 ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨h_sc_lower_bound, height_product_bound, -, -, -⟩ := sc_component_bounds hs hS hcone
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_sc_lower_bound
  have norm_le_one_2 : (1 : ℝ) ≤ h := le_trans analytic_approx height_product_bound
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) ≤ h := le_trans zero_le_one norm_le_one_2
  have h_mem_t : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.ge
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have log_mul_split : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_mem_t
  have hs₁ := spectral_character_approximation.main_sieve_estimate.grid_index_bounds.predicate_monotone_in_c_grid_index_bounds hx hc1 hs
  have hS₁ := solution_constraint_reduction hS hc1 le_rfl ((pow_le_pow_right₀ h_defect_lower_bound hc1).trans hS.pow_le) hS.names
  have h_log_bound_79 : (c₁ : ℝ) * Real.log (h * sc.T) ≤ n := le_trans (mul_le_mul_of_nonneg_right h_geom_decay_ne_zero log_mul_split) log_norm_sub_log_two
  have pos_def_preserved : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₁ ≤ 2 ^ side :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_t hc1)
      (pow_nonneg (le_trans zero_le_one (Y_at_least_one_additive_combinatorics_sieve hs)) _)) hY
  have h_weight_bound_5 : (((N₀ * κ : ℕ) : ℝ)) * total_weight_bound_gap_condition_sieve_construction h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 :=
    le_trans (mul_le_mul_of_nonneg_left (spectral_character_approximation.sieve_construction_estimates.threshold_construction_bounds.entropy_bound_with_side_e0 f E height_bound_with_discriminant_height_and_lattice_definitions hS.coeff_at_shifted_index hS.eta_le_s_neg_three he)
      (Nat.cast_nonneg _)) interpolation_eq_sum
  obtain ⟨S⟩ := h_one_le_pow_2 Θ B x w sc h η n m r Λ f e₀ side (N₀ * κ) E ρ o ε U δ hs₁ hn hS₁ h_log_bound_79 h_c_eq_c_prime hrm hmn hW hf
    h_inner_product_bound_7 h_meet_step he log_pow_eq pos_def_preserved hη hE h_weight_bound_5 hρ hε0 epsilon_minus_one_mem h_o_nonneg h_eq_image hδ extension_defect threshold_bound_indexing_construction term_kgdqez
  let e : (constrained_pair_type m r Λ × Fin N₀) × Fin κ ≃ constrained_pair_type m r Λ × Fin (N₀ * κ) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)
  obtain ⟨S'⟩ := type_equiv_invariance e S
  have hsum : ∑ α : (constrained_pair_type m r Λ × Fin N₀) × Fin κ, grid_function_type.wt (grid_function_type.exists_J_prime_halved (shifted_function_by_pair f α.1.1)) η m 0 (log_threshold_exponent η) =
      ∑ β : constrained_pair_type m r Λ × Fin (N₀ * κ), grid_function_type.wt (grid_function_type.exists_J_prime_halved (shifted_function_by_pair f β.1)) η m 0 (log_threshold_exponent η) :=
    Equiv.sum_comp e (fun β : constrained_pair_type m r Λ × Fin (N₀ * κ) => grid_function_type.wt (grid_function_type.exists_J_prime_halved (shifted_function_by_pair f β.1)) η m 0 (log_threshold_exponent η))
  have hQ : 0 ≤ E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 := by positivity
  have hcard : (Fintype.card ((constrained_pair_type m r Λ × Fin N₀) × Fin κ) : ℝ) = Fintype.card Λ * (r + 1) * N₀ * κ := by
    simp only [Fintype.card_prod, Fintype.card_fin, card_formula_main_existence_framework_2 m r Λ hrm]
    push_cast
    ring
  have forall_approx_cond_d : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by simp
  have hX : C₁ * h * Fintype.card (Λ × Fin (m + 1)) * ((N₀ * κ : ℕ) : ℝ) *
        (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
      h * Fintype.card ((constrained_pair_type m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε := by
    have hr1 : (0 : ℝ) < r + 1 := by positivity
    have hrhs : h * Fintype.card ((constrained_pair_type m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε =
        C * (h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by
      rw [hcard]
      unfold X₁
      field_simp
    rw [hrhs, forall_approx_cond_d]
    push_cast
    have hnn : 0 ≤ h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) := by
      positivity
    calc _ = C₁ * (h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hnn
  have hR : Θ ^ C₁ * ((N₀ * κ : ℕ) : ℝ) ≤ Θ ^ C * ((N₀ * κ : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound hC) (Nat.cast_nonneg _)
  have ho : Real.sqrt ((N₀ * κ : ℕ) : ℝ) * o + sc.T ^ (-(9 / 10 : ℝ)) ≤ sqrt_N0_kappa_times_o_plus_T_pow N₀ κ sc.T o := by
    unfold sqrt_N0_kappa_times_o_plus_T_pow
    push_cast
    exact le_rfl
  have h_eps_mul_le : C₁ * ε + zmod_equidistribution_main.sieve_decay_power sc 9 ≤ C * ε + zmod_equidistribution_main.sieve_decay_power sc 9 :=
    add_le_add (mul_le_mul_of_nonneg_right hC hε0) le_rfl
  have h_closure_bound : C₁ * δ + zmod_equidistribution_main.sieve_decay_power sc 9 ≤ C * δ + zmod_equidistribution_main.sieve_decay_power sc 9 :=
    add_le_add (mul_le_mul_of_nonneg_right hC hδ) le_rfl
  have hU : U - side * Real.log 2 - c * Real.log sc.T ≤ U - side * Real.log 2 - c₁ * Real.log sc.T :=
    sub_le_sub le_rfl (mul_le_mul_of_nonneg_right h_geom_decay_ne_zero h_log_abs_norm)
  exact nonempty_solution_with_larger_params S' (by rw [hsum]; first | exact add_le_add le_rfl hX | linarith [hX]) hR ho h_eps_mul_le hU h_closure_bound

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework
