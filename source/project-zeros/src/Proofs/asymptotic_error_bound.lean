module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof
public import Proofs.free_lattice_independence
public import Proofs.exponential_growth_threshold
public import Proofs.counting_error_estimate
public import Proofs.approximation_error_transfer

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.asymptotic_bound_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem bound_N_times_T_inv {r : ℕ} {C δ o Θ A s : ℝ} (h1r : 1 ≤ r) (valuation_compat_3 : 1 ≤ C) (h_delta_nonneg_3 : 0 ≤ δ) (h_o_nonneg : 0 ≤ o)
    (h_theta_ge_100 : 100 ≤ Θ) (hs : 0 ≤ s) :
    (10 * r : ℝ)⁻¹ * ((C * r * δ + C * r ^ 2 * o + Θ ^ (-(A + 1))) * s + 2 * (Θ ^ (-(A + 1)) * s)) + 2 * 0 ≤
      (C * δ + C * r ^ 2 * o + Θ ^ (-A)) * s := by
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := lt_of_lt_of_le (by norm_num) h_theta_ge_100
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h1r
  have hA : Θ ^ (-(A + 1)) ≤ Θ ^ (-A) / 100 := by
    rw [show -(A + 1) = -A + -1 by ring, Real.rpow_add h_cast_nonneg_4, Real.rpow_neg_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h_theta_ge_100) (Real.rpow_pos_of_pos h_cast_nonneg_4 _).le
  have lt_max_right : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos h_cast_nonneg_4 _).le
  have hp : 0 ≤ Θ ^ (-A) := (Real.rpow_pos_of_pos h_cast_nonneg_4 _).le
  have inv_r_nonneg : 0 ≤ (10 * r : ℝ)⁻¹ := by positivity
  have inv_ten_r_le_tenth : (10 * r : ℝ)⁻¹ ≤ 1 / 10 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have cross_product_proportionality : (10 * r : ℝ)⁻¹ * (C * r * δ) ≤ C * δ := by
    have : (10 * r : ℝ)⁻¹ * (C * r * δ) = C * δ / 10 := by field_simp
    rw [this]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C) h_delta_nonneg_3]
  have graded_eigenvector_fixed : (10 * r : ℝ)⁻¹ * (C * r ^ 2 * o) ≤ C * r ^ 2 * o := by
    have hp2 : 0 ≤ C * r ^ 2 * o := by positivity
    nlinarith
  have divisibility : (10 * r : ℝ)⁻¹ * (3 * Θ ^ (-(A + 1))) ≤ Θ ^ (-A) := by nlinarith
  have e1 : (10 * r : ℝ)⁻¹ * ((C * r * δ + C * r ^ 2 * o + Θ ^ (-(A + 1))) * s + 2 * (Θ ^ (-(A + 1)) * s)) +
      2 * 0 = ((10 * r : ℝ)⁻¹ * (C * r * δ) + (10 * r : ℝ)⁻¹ * (C * r ^ 2 * o) +
        (10 * r : ℝ)⁻¹ * (3 * Θ ^ (-(A + 1)))) * s := by ring
  rw [e1]
  exact mul_le_mul_of_nonneg_right (by linarith) hs

theorem main_asymptotic_bound_theorem (hH : uniform_nonempty_property) (hT : spectral_character_approximation.pairing_pattern_structure.main_complexity_bound_statement) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (sign_order_encard_bounds : ℕ) (D R o ε U δ : ℝ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → threshold_conditions c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → exponential_growth_condition η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ sign_order_encard_bounds →
    (sign_order_encard_bounds : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    zmod_equidistribution_main.sieve_condition sc →
    ∀ S : approximation_data_structure_sieve_construction_estimates w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ : ℕ) [NeZero Q₀], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ →
      Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T →
    ∀ J₀ : ∀ α : σ₀ × Fin (r + 1), w.field_sieve_data sc Q₀ ((piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2).iterative_join h η),
      Le (zmod_shift_add (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
        (lift_and_scale_box_element r S.st.y q' (Real.toNNReal (2 / 5 * h)) sign_order_encard_bounds)
        ((C * δ + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨e1_homogeneous, hP0⟩ := approximation_counting_estimates.main_existence_theorem_approximation_counting_estimates hH
  obtain ⟨h_homogeneous_3, h_divides_2⟩ := approximation_counting_estimates.main_counting_estimate_approximation_counting_estimates hH hT
  obtain ⟨main_approximation, hId⟩ := approximation_counting_estimates.main_approximation_theorem_approximation_counting_estimates hH hT
  refine ⟨max e1_homogeneous (max h_homogeneous_3 main_approximation), fun ce hce => ?_⟩
  have h_first_component : e1_homogeneous ≤ ce := le_trans (le_max_left _ _) hce
  have obtain_pair_3 : h_homogeneous_3 ≤ ce := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce
  have h_component_3 : main_approximation ≤ ce := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce
  obtain ⟨C1, hP0⟩ := hP0 ce h_first_component
  obtain ⟨galois_ring_of_integers, h_divides_2⟩ := h_divides_2 ce obtain_pair_3
  refine ⟨max C1 (max galois_ring_of_integers 1), fun C hC A => ?_⟩
  have spectrum_map_comp : C1 ≤ C := le_trans (le_max_left _ _) hC
  have implication_chain : galois_ring_of_integers ≤ C := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hC
  have valuation_compat_3 : (1 : ℝ) ≤ C := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hC
  obtain ⟨c1, hP0⟩ := hP0 C spectrum_map_comp
  obtain ⟨c2, h_divides_2⟩ := h_divides_2 C implication_chain (A + 1)
  obtain ⟨matrix_divisibility_implies_subspace_preservation, hId⟩ := hId ce h_component_3 (A + 1)
  refine ⟨max c1 (max c2 (max matrix_divisibility_implies_subspace_preservation 3000)), fun c hc => ?_⟩
  have hc1 : c1 ≤ c := le_trans (le_max_left _ _) hc
  have norm_inv_two_complex_le_one : c2 ≤ c := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hc
  have hc3 : matrix_divisibility_implies_subspace_preservation ≤ c := le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hc
  have h_c_sq_bound : 3000 ≤ c := le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hc
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ sign_order_encard_bounds D R o ε U δ graded_ring_inst matrix_reduction h1r hrm hmn h_intro_ctx h_cc_nonzero eta_le_one h_q_3 hlq hq'
    h_remaining_23 h_extra_15 hε0 epsilon_minus_one_mem hD0 hD1 hR1 kernel_nonzero_2 h_o_nonneg h_eq_image h_delta_nonneg_3 extension_defect threshold_bound_indexing_construction h_omega_tends_zero S Q₀ _ prod_monic h_threshold_3 h_threshold_bound_7 J₀
  obtain ⟨Q₁, h_q1, term_xdvyoc, h_prime_bound, h_prime_property, obtained_prop, obtain_hypothesis_2, ⟨J⟩⟩ := hP0 c hc1 Θ B x w sc h η m r σ₀ g q q' U graded_ring_inst
    matrix_reduction h1r hrm hmn h_intro_ctx hlq hq' extension_defect threshold_bound_indexing_construction h_omega_tends_zero Q₀ prod_monic h_threshold_3 h_threshold_bound_7
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.sc_T_lower_bound
  have norm_le_one_2 : sc.T ≤ h := le_trans (le_self_pow₀ analytic_approx (by omega)) graded_ring_inst.t_pow_le_h
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := lt_of_lt_of_le valuation_subring_integral norm_le_one_2
  have wronskian_valuation_bounds_2 : h ≤ sc.G := by
    have h_mem_t : (1 : ℝ) ≤ h * sc.T := by nlinarith
    calc h ≤ h * sc.T := le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions.le analytic_approx
      _ ≤ (h * sc.T) ^ c := le_self_pow₀ h_mem_t (by omega)
      _ ≤ sc.G := graded_ring_inst.threshold_bound_5
  have h_min_spec : 0 < sc.G := lt_of_lt_of_le height_bound_with_discriminant_height_and_lattice_definitions wronskian_valuation_bounds_2
  set R' : ℕ := ⌈2 / 5 * h * sc.G ^ 2⌉₊ with r'_def_2
  have choose_r_prime : 2 / 5 * h * sc.G ^ 2 ≤ R' := Nat.le_ceil _
  have h_r_prime_ge_two : (R' : ℝ) ≤ sc.G ^ 4 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 / 5 * h * sc.G ^ 2 by positivity)
    have h_scale_lower : (100 : ℝ) ≤ sc.G := le_trans sc.sc_T_lower_bound (norm_le_one_2.trans wronskian_valuation_bounds_2)
    have h2 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      calc h * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right wronskian_valuation_bounds_2 (by positivity)
        _ = sc.G ^ 3 := by ring
    have h3 : 2 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = sc.G ^ 4 := by ring
    have h4 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have h_power_bound_35 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ :=
    hq'.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ analytic_approx)) prod_monic)
  have hle := h_divides_2 c norm_inv_two_complex_le_one Θ B x w sc h η m r σ₀ g q q' sign_order_encard_bounds D R o ε U δ graded_ring_inst matrix_reduction h1r hrm hmn h_intro_ctx h_cc_nonzero eta_le_one h_q_3 hlq
    hq' h_remaining_23 h_extra_15 hε0 epsilon_minus_one_mem hD0 hD1 hR1 kernel_nonzero_2 h_o_nonneg h_eq_image h_delta_nonneg_3 extension_defect threshold_bound_indexing_construction h_omega_tends_zero S Q₀ Q₁ prod_monic term_xdvyoc h_prime_bound h_prime_property obtained_prop
    obtain_hypothesis_2 J R' choose_r_prime h_r_prime_ge_two
  have box_extension_bound := hId c hc3 Θ B x w sc h η m r σ₀ g graded_ring_inst matrix_reduction h1r hrm hmn h_intro_ctx h_omega_tends_zero kernel_nonzero_2 Q₁ Q₀ h_prime_bound obtain_hypothesis_2
    h_power_bound_35 J J₀ R' choose_r_prime h_r_prime_ge_two
  have h1 := le_approximate_triangle hle box_extension_bound
  have h2 := smul_le_mono h1 (10 * r : ℝ≥0)⁻¹
  have hr0 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast h1r
    positivity
  have h3 : corner_distance_structure (((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).smul (10 * r : ℝ≥0)).smul (10 * r : ℝ≥0)⁻¹)
      (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J₀ α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) 0 := by
    intro X hX
    show dist ((10 * r : ℝ≥0)⁻¹ • ((10 * r : ℝ≥0) • _)) _ ≤ 0
    rw [smul_smul, inv_mul_cancel₀ hr0, one_smul, dist_self]
  have h4 := le_approximate_triangle h2 h3
  refine le_monotone_in_delta h4 ?_
  have hinv : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (10 * r : ℝ)⁻¹ := by push_cast; ring
  rw [hinv]
  exact bound_N_times_T_inv h1r valuation_compat_3 h_delta_nonneg_3 h_o_nonneg matrix_reduction.ge (Real.sqrt_nonneg _)

end spectral_character_approximation.sieve_construction_estimates.asymptotic_bound_existence
