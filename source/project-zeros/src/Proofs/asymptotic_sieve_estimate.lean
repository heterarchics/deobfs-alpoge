module
public import Proofs.residue_sieve_approximation
public import Proofs.vertex_weight_bounds
public import Proofs.group_averaging_smul
public import Proofs.fiber_cardinality_shift
public import Proofs.independence_measure_action
public import Proofs.valuation_ordering_property
public import Proofs.free_lattice_independence
public import Proofs.independent_rename_partition
public import Proofs.coordinate_dependence_reindex

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

namespace fiber_triple_weighted_bounds

theorem coefficient_upper_bound_four (v : option_int_type) : ((mk_renaming_perm v : ℝ≥0) : ℝ) ≤ 4 := by
  rcases v with _ | _ <;> norm_num [mk_renaming_perm]

theorem max_product_bound {T τ S Λ : ℝ} (hT : 100 ≤ T) (g_nonzero_tau : 0 ≤ τ) (hτ : τ ≤ 2 / T)
    (hS : S ≤ T ^ (1 / 1000 : ℝ)) (hΛ : Λ ≤ T ^ (1 / 100 : ℝ)) :
    4 * max Λ 0 * sqrt_three_tau_power_plus_tau_h τ S ≤ 8 * T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have valuation_subring_integral : 0 ≤ T := by linarith
  have h_t_pos_2 : 0 < T := by linarith
  have analytic_approx : 1 ≤ T := by linarith
  have hsq : √T * √T = T := Real.mul_self_sqrt valuation_subring_integral
  have pfaffian_as_determinant_of_submatrix : 2 ≤ √T := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_sqrt_pos_2 : 0 < √T := by linarith
  have h_ramsey_bound : 2 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg valuation_subring_integral, ← Real.sqrt_eq_rpow, div_le_iff₀ h_t_pos_2]
    calc (2 : ℝ) ≤ √T := pfaffian_as_determinant_of_submatrix
      _ = (√T)⁻¹ * T := by rw [eq_comm, inv_mul_eq_iff_eq_mul₀ h_sqrt_pos_2.ne', hsq]
  have h_cont_within : τ ≤ T ^ (-(1 / 2 : ℝ)) := hτ.trans h_ramsey_bound
  have hA : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-(1 / 2 : ℝ))) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow g_nonzero_tau h_cont_within (by norm_num)
      _ = T ^ (-(3 / 8 : ℝ)) := by rw [← Real.rpow_mul valuation_subring_integral]; norm_num
  have hB : τ * S ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ * S ≤ τ * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hS g_nonzero_tau
      _ ≤ T ^ (-(1 / 2 : ℝ)) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right h_cont_within (Real.rpow_nonneg valuation_subring_integral _)
      _ = T ^ (-(1 / 2 : ℝ) + 1 / 1000) := (Real.rpow_add h_t_pos_2 _ _).symm
      _ ≤ T ^ (-(3 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have house_pow_le_pow_house : (T ^ (-(3 / 16 : ℝ))) ^ 2 = T ^ (-(3 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral]; norm_num
  have hk : sqrt_three_tau_power_plus_tau_h τ S ≤ 2 * T ^ (-(3 / 16 : ℝ)) := by
    unfold sqrt_three_tau_power_plus_tau_h
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((2 * T ^ (-(3 / 16 : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, house_pow_le_pow_house]; linarith)
      _ = 2 * T ^ (-(3 / 16 : ℝ)) := Real.sqrt_sq (by positivity [Real.rpow_nonneg valuation_subring_integral (-(3 / 16 : ℝ))])
  have h_lambda_nonneg_2 : max Λ 0 ≤ T ^ (1 / 100 : ℝ) := max_le hΛ (Real.rpow_nonneg valuation_subring_integral _)
  have transition_matrix_existence : 0 ≤ sqrt_three_tau_power_plus_tau_h τ S := Real.sqrt_nonneg _
  calc 4 * max Λ 0 * sqrt_three_tau_power_plus_tau_h τ S ≤ 4 * T ^ (1 / 100 : ℝ) * (2 * T ^ (-(3 / 16 : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h_lambda_nonneg_2 (by norm_num)) hk transition_matrix_existence
          (mul_nonneg (by norm_num) (Real.rpow_nonneg valuation_subring_integral _))
    _ = 8 * T ^ ((1 / 100 : ℝ) + -(3 / 16 : ℝ)) := by rw [Real.rpow_add h_t_pos_2]; ring
    _ ≤ 8 * T ^ (-((1 / 3 : ℝ) ^ 7)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)) (by norm_num)

theorem varpi_positive_and_inverse_bound (sc : sieve_parameter_context) (g : Parameters) {ϖ : ℝ} (i₀ : ℕ)
    (hϖ : ϖ = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (term_dkpmwk : g.β⁻¹ ≤ sc.τ) :
    0 < ϖ ∧ 2 / ϖ ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := by
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 ≤ sc.T := by linarith
  have h_t_pos_2 : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have hβ := g.beta_pos_x
  have hex : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le)
  have h_aux_2 : 2 / 5 * g.β ≤ ϖ := by rw [hϖ]; nlinarith
  have v_positive : 0 < ϖ := lt_of_lt_of_le (by positivity) h_aux_2
  refine ⟨v_positive, ?_⟩
  have h1 : 2 / ϖ ≤ 5 * g.β⁻¹ := by
    calc 2 / ϖ ≤ 2 / (2 / 5 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h_aux_2
      _ = 5 * g.β⁻¹ := by field_simp
  have he := sc.linear_log_cubic_bound
  have h_exp_pos := sc.chain_edge_lengths_positive
  have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right he valuation_subring_integral
  have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
  have h4 : 5 * (1 / sc.T / sc.T) ^ 4 ≤ (sc.T ^ 7)⁻¹ := by
    have h7 : 0 < sc.T ^ 7 := pow_pos h_t_pos_2 7
    rw [show (1 / sc.T / sc.T) ^ 4 = 1 / (sc.T * sc.T ^ 7) by field_simp]
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) h7]
    nlinarith
  have h5 : (sc.T ^ 7)⁻¹ ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := by
    unfold zmod_equidistribution_main.sieve_decay_power
    rw [show (sc.T ^ 7)⁻¹ = sc.T ^ (-(7 : ℝ)) by
      rw [Real.rpow_neg valuation_subring_integral, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have reduction_coordinate_height_dichotomy := sc.tau_le_bound_2
  linarith

end fiber_triple_weighted_bounds

open fiber_triple_weighted_bounds in
theorem main_asymptotic_estimate_sieve_approximation_main_theorems : ∀ c₀ ce : ℕ, ∃ C₀ : ℕ, ∀ (C c : ℕ), 8 ≤ C → 2 ≤ c → ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c₀ sc g →
    integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → zmod_equidistribution_main.sieve_condition sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ), kl ≤ i₀ → i₀ + uniform_zero_bound ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → uniform_zero_bound = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), 𝓔.Nonempty → Function.Injective (lifted_eval 𝓔 N) →
      (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      matrix_word_data.corner_distance_structure (filter_construction_sieve_constructions_2 (w := w) 𝓔 N ϖ R) (matrix_word_data.perturbed_element_construction (5 * m : ℝ≥0) id (filter_refinement 𝓔 N ϖ R)) (zmod_equidistribution_main.sieve_decay_power sc 6) →
      matrix_word_data.valuation_ordering_property (filter_refinement (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (zmod_equidistribution_main.sieve_decay_power sc 7) →
      (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
          ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
          ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_indicator_sieve_approximation_main_theorems g i₀ kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
            Le (shift_modular (𝓔 := 𝓔) (N₁ := N₁)) (filter_refinement (w := w) 𝓔 N ϖ R)
              (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction))
              (C * m ^ 3 * √(ε * κ) + zmod_equidistribution_main.sieve_decay_power sc 7)) →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q : index_type_sieve_approximation_main_theorems G κ m → ℕ) [∀ α, NeZero (q α)]
    (x : option_int_type → approximation_data_field_sieve_construction w (∀ α, ZMod (q α))) (ρ : option_int_type → ℕ) (δ' S Λ e : ℝ), (Fintype.card G : ℝ) ≤ sc.T →
    S ≤ sc.T ^ (1 / 1000 : ℝ) → Λ ≤ sc.T ^ (1 / 100 : ℝ) → (∀ v, (ρ v : ℝ) ≤ Θ) →
    (∀ α, (N : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 ≤ q α) →
    (∀ v, matrix_word_data.valuation_ordering_property (x v) S Λ e) → ∀ (Rx : ℕ) (o : ℝ), (∀ v, matrix_word_data.approximable_by_ball (approximation_data_field_sieve_construction.smul (mk_renaming_perm v) (x v)) (Rx / ϖ) o) →
    (∀ v, Le (lift_residue_map 𝓔 N) (x v)
      (approximation_data_field_sieve_construction.iInf_mem_x fun _ : G => matrix_word_data.perturbed_element_construction (ρ v : ℝ≥0) id (make_filter_object (w := w) m v (lifted_eval 𝓔 N))) (δ' * √(Fintype.card (index_type_sieve_approximation_main_theorems G κ m)))) →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N →
      ((C : ℝ) / ε) ^ m * sc.T ^ c ≤ N₁ →
    ∀ ζ : ∀ α : index_type_sieve_approximation_main_theorems G κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_indicator_sieve_approximation_main_theorems g i₀ kl uniform_zero_bound (α.1.2, α.2)), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le (zmod_shift_add (q := fun _ => N₁)) (scaled_combination_filter ϖ Rx x)
    (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle (5 * m + triple_weighted_sum_sieve_approximation_main_theorems fun v => (ρ v : ℝ≥0))) (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)))
    (C₀ * (C * m ^ 3 * √ε + δ' + e + o + zmod_equidistribution_main.sieve_decay_power sc 7) * √(Fintype.card (index_type_sieve_approximation_main_theorems G κ m))) := by
  intro c₀ ce
  obtain ⟨C₁, hC₁⟩ := main_approximation_theorem_fiber_triple_weighted_bounds c₀ ce
  refine ⟨2 * C₁ + 100, ?_⟩
  intro C c hC hc w sc g parameter_constraints_main h_extra_27 h_beta_in_g h_pow_le_17 he h_omega_tends_zero ε Θ m κ hε epsilon_minus_one_mem hη hκ hm hmn h_m_le_theta kappa_le_theta h_param_16 h_intro_35 hΘ h_c_le_theta h_scaled_bound_le_threshold
    ϖ i₀ kl uniform_zero_bound exists_compatible_beta h_coeff_integrality hϖ h_param_8 h_bound N _ exists_witness_2 h_lattice_norm_bound 𝓔 h_empty hinj homogeneous_poly_eval_bound_galois_valuation_analytic_structure R hR1 valuation_compat box_extension_bound infimum_related_value h_log_height G _ _ _ q _ x ρ δ' S Λ e
    hG hS hΛ hρ hq h_fourier_parity Rx o h_coeff_filter hx N₁ _ hN₁ hN₁' ζ hζ
  classical
  have h1 := hC₁ C c hC (by omega) w sc g parameter_constraints_main h_extra_27 he.ge h_beta_in_g h_pow_le_17 h_omega_tends_zero ε Θ m κ hε epsilon_minus_one_mem hη hκ hm hmn h_m_le_theta kappa_le_theta
    h_param_16 h_intro_35 hΘ h_c_le_theta h_scaled_bound_le_threshold ϖ i₀ kl uniform_zero_bound exists_compatible_beta h_coeff_integrality hϖ h_param_8 h_bound N exists_witness_2 h_lattice_norm_bound 𝓔 h_empty hinj homogeneous_poly_eval_bound_galois_valuation_analytic_structure R hR1 valuation_compat box_extension_bound infimum_related_value G q x ρ
    δ' S Λ e hG hS hΛ hρ hq h_fourier_parity Rx o h_coeff_filter hx
  have h2 := group_averaging_le_inequality (w := w) (N₁ := N₁) 𝓔 (filter_refinement (w := w) 𝓔 N ϖ R) (fun α => (ζ α).toapproximation_data_field_sieve_construction) (5 * m : ℝ≥0)
    ((5 * m : ℝ≥0) + triple_weighted_sum_sieve_approximation_main_theorems fun v => (ρ v : ℝ≥0)) (C * m ^ 3 * √(ε * κ) + zmod_equidistribution_main.sieve_decay_power sc 7)
    (fun g' => h_log_height N₁ hN₁ hN₁' (fun β => ζ ((g', β.1), β.2)) (fun β => hζ _))
  have hT := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 ≤ sc.T := by linarith
  have h_t_pos_2 : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have h_kappa_ge_one : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_one_le_2 : (1 : ℝ) ≤ κ := by exact_mod_cast h_kappa_ge_one
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  have scaled_torsion_identity : (Fintype.card (index_type_sieve_approximation_main_theorems G κ m) : ℝ) = Fintype.card G * κ * (m + 1) := by
    simp only [index_type_sieve_approximation_main_theorems, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = √(Fintype.card (index_type_sieve_approximation_main_theorems G κ m) : ℝ) := ⟨_, rfl⟩
  rw [← hP] at h1 ⊢
  have h_mul_le_mul_6 : (1 : ℝ) ≤ m + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have h_card_le_m : (1 : ℝ) ≤ κ * (m + 1) := one_le_mul_of_one_le_of_one_le h_one_le_2 h_mul_le_mul_6
  have hM1 : (1 : ℝ) ≤ Fintype.card (index_type_sieve_approximation_main_theorems G κ m) := by
    rw [scaled_torsion_identity]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le wronskian_valuation_bounds_2 h_one_le_2) h_mul_le_mul_6
  have hP1 : 1 ≤ P := by
    rw [hP, show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt hM1
  have hP0 : 0 ≤ P := by linarith
  have etale_lifting_3 : √(Fintype.card G : ℝ) ≤ P := by
    rw [hP]; apply Real.sqrt_le_sqrt; rw [scaled_torsion_identity, mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) h_card_le_m
  have h_lift_seq_eq_limit : √(Fintype.card G : ℝ) * √(ε * κ) ≤ √ε * P := by
    rw [hP, ← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul hε.le]
    apply Real.sqrt_le_sqrt
    rw [scaled_torsion_identity]
    have h0 : 0 ≤ ε * (Fintype.card G * κ) := by positivity
    calc (Fintype.card G : ℝ) * (ε * κ) = ε * (Fintype.card G * κ) * 1 := by ring
      _ ≤ ε * (Fintype.card G * κ) * (m + 1) := mul_le_mul_of_nonneg_left h_mul_le_mul_6 h0
      _ = ε * (Fintype.card G * κ * (m + 1)) := by ring
  have h_poly_coeff_nonneg : 0 ≤ (C : ℝ) * m ^ 3 := by positivity
  have hB1 : √(Fintype.card G : ℝ) * ((C : ℝ) * m ^ 3 * √(ε * κ)) ≤ (C : ℝ) * m ^ 3 * √ε * P := by
    calc √(Fintype.card G : ℝ) * ((C : ℝ) * m ^ 3 * √(ε * κ))
        = (C : ℝ) * m ^ 3 * (√(Fintype.card G : ℝ) * √(ε * κ)) := by ring
      _ ≤ (C : ℝ) * m ^ 3 * (√ε * P) := mul_le_mul_of_nonneg_left h_lift_seq_eq_limit h_poly_coeff_nonneg
      _ = (C : ℝ) * m ^ 3 * √ε * P := by ring
  have : Nonempty ↥𝓔 := h_empty.to_subtype
  obtain ⟨modular_form_fourier_parity, -, -, fourier_parity, -⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_power_r_divisors (∀ α, ZMod (q α)) ∅
  obtain ⟨E2, -, -, implies_euclidean_plane, -⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_power_r_divisors ((∀ α, ZMod (q α)) × (G → lifted_state 𝓔 N)) ∅
  have h_scalar_ne_zero : sqrt_three_tau_power_plus_tau_h 0 S = 0 := by
    simp [sqrt_three_tau_power_plus_tau_h, Real.zero_rpow (show (3 : ℝ) / 4 ≠ 0 by norm_num)]
  have he0 : 0 ≤ e := by
    have := h_fourier_parity none modular_form_fourier_parity modular_form_fourier_parity fourier_parity fourier_parity 0 le_rfl zero_le_one
      (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.probability_of_false_event fun o h => h rfl).le
    rw [h_scalar_ne_zero, dist_self, mul_zero, add_zero] at this
    exact this
  have h_o_nonneg : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := h_coeff_filter none modular_form_fourier_parity fourier_parity
    exact dist_nonneg.trans hu
  have h_delta_nonneg_3 : 0 ≤ δ' := by
    have := (hx none).2 (fun o => (E2 o).1) (fun o => (E2 o).2) implies_euclidean_plane
    have h0 : 0 ≤ δ' * P := by rw [hP]; exact dist_nonneg.trans this
    by_contra hneg
    exact absurd h0 (not_le.mpr (mul_neg_of_neg_of_pos (lt_of_not_ge hneg) (lt_of_lt_of_le one_pos hP1)))
  have spec_seven : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 := Real.rpow_nonneg valuation_subring_integral _
  obtain ⟨v_positive, integrality_adjoint_kernel_2⟩ := varpi_positive_and_inverse_bound sc g i₀ hϖ parameter_constraints_main.1.2
  have varpi_pos : 0 < ϖ := by exact_mod_cast v_positive
  have existence_special_eigenvector : matrix_word_data.good_point_condition_predicate_height_bounds (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hz : ∀ i : Fin 3, matrix_word_data.valuation_ordering_property (approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (x (example_values i))) S (4 * max Λ 0) (4 * e) := by
    intro i
    refine matrix_word_data.monotone_predicate_height_bounds_3 (matrix_word_data.smul_preserves_property_predicate_height_bounds _ (h_fourier_parity _)) ?_ ?_
    · have h4 := coefficient_upper_bound_four (example_values i)
      have hc0 : (0 : ℝ) ≤ (mk_renaming_perm (example_values i) : ℝ) := NNReal.coe_nonneg _
      calc ((mk_renaming_perm (example_values i) : ℝ≥0) : ℝ) * Λ ≤ (mk_renaming_perm (example_values i) : ℝ) * max Λ 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hc0
        _ ≤ 4 * max Λ 0 := mul_le_mul_of_nonneg_right h4 (le_max_right _ _)
    · exact mul_le_mul_of_nonneg_right (coefficient_upper_bound_four _) he0
  have h_separation_2 := matrix_word_data.fiber_product_property fin3_embedding_injective existence_special_eigenvector (by norm_num) varpi_pos Rx
    (z := fun i => approximation_data_field_sieve_construction.smul (mk_renaming_perm (example_values i)) (x (example_values i))) hz
  have hM := matrix_word_data.smul_preserves_property_predicate_height_bounds 3 h_separation_2
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨h_pi_3, h_mul_vec_eq_zero⟩ : ∃ h_pi_3 : ℝ, h_pi_3 = ((Fintype.card (index_type_sieve_approximation_main_theorems G κ m) * N₁ : ℕ) : ℝ) / N := ⟨_, rfl⟩
  have h_nonneg_14 : 0 ≤ h_pi_3 := by rw [h_mul_vec_eq_zero]; positivity
  have h_card_le_bound : ((Fintype.card (index_type_sieve_approximation_main_theorems G κ m) * N₁ : ℕ) : ℝ) ≤ h_pi_3 * N := by rw [h_mul_vec_eq_zero]; exact (div_mul_cancel₀ _ valuation_bound_submodule_2.ne').ge
  have h_bound_80 : h_pi_3 ≤ 2 / sc.T := by
    rw [h_mul_vec_eq_zero, div_le_div_iff₀ valuation_bound_submodule_2 h_t_pos_2]
    push_cast
    rw [scaled_torsion_identity]
    have a1 : (κ : ℝ) * m ≤ ((κ : ℝ) * m) ^ C := le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_one_le_2 hm1) (by omega)
    have a2 : (1 : ℝ) ≤ (C : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast (show 1 ≤ C by omega))
    have a3 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx hc
    have a_le_t_minus_invR_times_J_with_Q : (N₁ : ℝ) * (κ * m) * sc.T ^ 2 ≤ N₁ * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
      calc (N₁ : ℝ) * (κ * m) * sc.T ^ 2 = N₁ * 1 * (κ * m) * sc.T ^ 2 := by ring
        _ ≤ N₁ * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by gcongr
    have ackermann_bound_by_A : (m : ℝ) + 1 ≤ 2 * m := by linarith
    calc (Fintype.card G : ℝ) * κ * (m + 1) * N₁ * sc.T ≤ sc.T * κ * (2 * m) * N₁ * sc.T := by gcongr
      _ = 2 * ((N₁ : ℝ) * (κ * m) * sc.T ^ 2) := by ring
      _ ≤ 2 * N := by linarith
  have ratio_le_one_2 : h_pi_3 ≤ 1 := h_bound_80.trans (by rw [div_le_one h_t_pos_2]; linarith)
  have h_discrepancy_bound := collision_count_bound (N := N) (N₁ := N₁) 𝓔 q h_card_le_bound
  have hact : ∀ d : index_type_sieve_approximation_main_theorems G κ m → ZMod N₁,
      Function.Bijective fun a : (∀ α, ZMod (q α)) => zmod_shift_add (q := fun _ => N₁) a d := by
    intro d
    have : (fun a : (∀ α, ZMod (q α)) => zmod_shift_add (q := fun _ => N₁) a d) =
        fun a => a + fun α => (((d α).val : ℕ) : ZMod (q α)) := by
      funext a α; rfl
    rw [this]; exact (Equiv.addRight _).bijective
  have h3 := matrix_word_data.le_composition_bound (zmod_shift_add_2 := zmod_shift_add (q := fun _ => N₁)) h1 h2 hact h_nonneg_14 ratio_le_one_2
    (by convert h_discrepancy_bound using 4) hM
  have chain_link : 4 * max Λ 0 * sqrt_three_tau_power_plus_tau_h h_pi_3 S ≤ 8 * zmod_equidistribution_main.sieve_decay_power sc 7 := max_product_bound hT h_nonneg_14 h_bound_80 hS hΛ
  refine matrix_word_data.le_monotone_in_delta h3 ?_
  have transition_matrix_existence : 0 ≤ sqrt_three_tau_power_plus_tau_h h_pi_3 S := Real.sqrt_nonneg _
  have f2 : √(Fintype.card G : ℝ) * zmod_equidistribution_main.sieve_decay_power sc 7 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 * P :=
    (mul_le_mul_of_nonneg_right etale_lifting_3 spec_seven).trans_eq (mul_comm _ _)
  have swap_first_second_components : e ≤ e * P := le_mul_of_one_le_right he0 hP1
  have pair_four_eq_and : zmod_equidistribution_main.sieve_decay_power sc 7 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 * P := le_mul_of_one_le_right spec_seven hP1
  have h_second_component_10 : 0 ≤ √ε := Real.sqrt_nonneg _
  have g1 : 0 ≤ (C₁ : ℝ) * ((C : ℝ) * m ^ 3 * √ε) * P := by positivity
  have g2 : 0 ≤ (C₁ : ℝ) * e * P := by positivity
  have eta2_over_eta3_cubed : 0 ≤ δ' * P := mul_nonneg h_delta_nonneg_3 hP0
  have analytic_zeta_polynomial_dependence_result : 0 ≤ o * P := mul_nonneg h_o_nonneg hP0
  have integer_null_vector_existence_result : 0 ≤ (C : ℝ) * m ^ 3 * √ε * P := by positivity
  have auxiliary_lie_divisor_coefficient_bound : 0 ≤ e * P := mul_nonneg he0 hP0
  have main_hypotheses_implication_lie_lattice_entry_bounds : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 7 * P := mul_nonneg spec_seven hP0
  push_cast
  linarith only [hB1, f2, swap_first_second_components, pair_four_eq_and, integrality_adjoint_kernel_2, chain_link, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, auxiliary_lie_divisor_coefficient_bound, main_hypotheses_implication_lie_lattice_entry_bounds]

end spectral_character_approximation.pairing_pattern_structure
