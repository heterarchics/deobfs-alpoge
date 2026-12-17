module

public import Proofs.prime_sum_integral
public import Proofs.sieve_density_frobenius
public import Proofs.bounded_variation_approx
public import Proofs.spectral_bound_error_terms
public import Proofs.approximation_error_bounds_5
public import Proofs.bump_function_integral_bounds
public import Proofs.bump_function_integral_bound
public import Proofs.bounded_integral_bounds

@[expose] public section

namespace spectral_character_approximation

open Complex MeasureTheory bump_function_integral_bounds

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

set_option maxHeartbeats 800000 in
theorem sieve_decomposition_bound (hq : group_action_approximation_property sh) (h_approx_cond_14 : additive_combinatorics_sieve.valid_smoothing_weights sh) (γ : ℝ) (ψ : G → ℂ)
    (hψ : ∀ τ, ‖ψ τ‖ ≤ 1) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (m : ℕ) (β : ℝ), 4 ≤ m → 0 < β → β ≤ 1 / (4 * m) →
      ∃ (K0 : ℕ) (A C1 : ℝ), ∀ ε δ T_ge_ten_pow_eight : ℝ, 0 < ε → ε < 1 / 8 → 0 < δ →
        ∃ T ≥ T_ge_ten_pow_eight, ∃ F valuation_subring_matrix_transfer lie_adjoint_and_bilinear_forms : G → ℝ → ℝ,
          measurable_bounded_variation_support T F ∧ (∀ τ u, 0 ≤ F τ u) ∧
          ∑ τ : G, ∫ u in (0 : ℝ)..T, F τ u ^ 2 ≤ C0 * (2 * ε * T) ∧
          (∀ τ u, F τ u = target γ ψ (2 * ε * T) T τ u + valuation_subring_matrix_transfer τ u + lie_adjoint_and_bilinear_forms τ u) ∧
          (∀ τ, IntervalIntegrable (valuation_subring_matrix_transfer τ) volume 0 T ∧ IntervalIntegrable (lie_adjoint_and_bilinear_forms τ) volume 0 T) ∧
          (∀ τ t, ‖complex_exponential_integral T (valuation_subring_matrix_transfer τ) t‖ ≤ C0 * m * logarithmic_main_term (2 * ε * T) T * β ∧
            (t ≠ 0 → ‖complex_exponential_integral T (valuation_subring_matrix_transfer τ) t‖ ≤ C0 * m * logarithmic_main_term (2 * ε * T) T / |t|)) ∧
          (∀ τ t, ‖complex_exponential_integral T (lie_adjoint_and_bilinear_forms τ) t‖ ≤ C0 * (1 + |γ|) * logarithmic_main_term (2 * ε * T) T / m ∧
            (t ≠ 0 → ‖complex_exponential_integral T (lie_adjoint_and_bilinear_forms τ) t‖ ≤ C0 * (1 + |γ|) * logarithmic_main_term (2 * ε * T) T / |t|)) ∧
          prime_expansion_integral sh K0 T (exponentially_weighted_function F) ≤
            weighted_integral_sum_spectral_character_approximation T (exponentially_weighted_function F) * top_val T (exponentially_weighted_function F) / Fintype.card G +
              A * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) +
                  δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  classical
  refine ⟨1100 * ((Fintype.card G : ℝ) + 1), by positivity, ?_⟩
  intro m β hm beta_ne_zero h_beta_in_span
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have exp_inv_level_two : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have h_beta_bound_11 : β ≤ 1 / 16 := by
    refine h_beta_in_span.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨c1, hc1, C1, K0, q_diagonal_mul_b⟩ := hq β beta_ne_zero (by linarith)
  refine ⟨K0, 7000 * ((Fintype.card G : ℝ) + 1) * (1 / c1 ^ 2 + 1 / c1), C1, ?_⟩
  intro ε δ T_ge_ten_pow_eight hε h_eps_lt hδ
  obtain ⟨T, h_indep_family_2, η, hη, h_vanishing, φ, h_orthogonality_4, h_phi_prop_2, h_max_ideal_prop, hQ⟩ :=
    q_diagonal_mul_b ε hε (by linarith) δ hδ (max T_ge_ten_pow_eight (1 / (2 * ε) + 4 * Real.log (1 / ε + 1) + 2))
  have val_subring_le_t : T_ge_ten_pow_eight ≤ T := le_trans (le_max_left _ _) h_indep_family_2
  have h_one_le_t : 1 / (2 * ε) + 4 * Real.log (1 / ε + 1) + 2 ≤ T := le_trans (le_max_right _ _) h_indep_family_2
  have h_log_nonneg_59 : 0 ≤ Real.log (1 / ε + 1) := Real.log_nonneg (by
    have : 0 < 1 / ε := by positivity
    linarith)
  have h_pow_two_bound_2 : 0 < 1 / (2 * ε) := by positivity
  have iterated_tower_bounds_2 : 2 ≤ T := by linarith
  have valuation_subring_integral : 0 < T := by linarith
  have hu0 : 1 ≤ 2 * ε * T := by
    have h1 : 1 / (2 * ε) ≤ T := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    linarith
  have obtain_hyp : 4 * Real.log (1 / ε + 1) ≤ T := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = 1 / (m : ℝ) := ⟨_, rfl⟩
  have h_ne_zero_right : 0 < Δ := by rw [hΔ]; positivity
  have abs_disc_ge_one : Δ ≤ 1 / 4 := by rw [hΔ, div_le_div_iff₀ hm0 (by norm_num)]; linarith
  have h_four_beta_le_delta : 4 * β ≤ Δ := by
    rw [hΔ]
    have h1 : β ≤ 1 / (4 * m) := h_beta_in_span
    rw [le_div_iff₀ (by positivity)] at h1
    rw [le_div_iff₀ hm0]
    linarith
  have m_eq_inv_delta : (m : ℝ) = 1 / Δ := by rw [hΔ, one_div_one_div]
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌊T / Δ⌋₊ - 1 := ⟨_, rfl⟩
  have flat_instance : 1 ≤ ⌊T / Δ⌋₊ := by
    rw [Nat.one_le_floor_iff, le_div_iff₀ h_ne_zero_right]
    linarith
  have hRT : (R : ℝ) * Δ ≤ T := by
    have h1 : (R : ℝ) + 1 = ⌊T / Δ⌋₊ := by rw [hR]; push_cast [Nat.cast_sub flat_instance]; ring
    have h2 : (⌊T / Δ⌋₊ : ℝ) * Δ ≤ T := by
      have := Nat.floor_le (show 0 ≤ T / Δ by positivity)
      rwa [le_div_iff₀ h_ne_zero_right] at this
    nlinarith
  have hTR : T ≤ ((R : ℝ) + 2) * Δ := by
    have h1 : (R : ℝ) + 1 = ⌊T / Δ⌋₊ := by rw [hR]; push_cast [Nat.cast_sub flat_instance]; ring
    have h2 := Nat.lt_floor_add_one (T / Δ)
    rw [div_lt_iff₀ h_ne_zero_right] at h2
    nlinarith
  have hM1 : 1 ≤ logarithmic_main_term (2 * ε * T) T := by
    unfold logarithmic_main_term
    have h5 : (5 : ℝ) ≤ 1 + T / (2 * ε * T) := by
      rw [show T / (2 * ε * T) = 1 / (2 * ε) by field_simp]
      rw [le_div_iff₀ (by positivity)] at *
      have : 4 ≤ 1 / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
      linarith
    have hl : 1 ≤ Real.log (1 + T / (2 * ε * T)) := by
      have reduction_coordinate_height_dichotomy : (1 : ℝ) ≤ Real.log 5 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have := Real.exp_one_lt_d9
        norm_num at this ⊢
        linarith
      exact reduction_coordinate_height_dichotomy.trans (Real.log_le_log (by norm_num) h5)
    nlinarith
  have h_degree_cond := fun τ : G => bump_function_integral_bounds.bounded_variation_approximation_construction hψ (u0 := 2 * ε * T) (T := T) (Δ := Δ) (β := β)
    (R := R) τ hu0 h_ne_zero_right abs_disc_ge_one beta_ne_zero hRT hTR hM1
    (bump_function_integral_bounds.weight_function_composition φ η β ε T Δ τ) (bump_function_integral_bounds.ratio_of_integrals φ η β ε T Δ γ ψ τ)
    (fun r => bump_function_integral_bounds.partial_sum_up_to_beta η β (bump_function_integral_bounds.phi_eval_at_threshold φ ε T Δ τ r))
    (fun r => div_nonneg
      (intervalIntegral.integral_nonneg (by nlinarith) fun u _ =>
        ((bump_function_integral_bounds.target_function_properties hψ (γ := γ) (by linarith : (0 : ℝ) < 2 * ε * T) valuation_subring_integral.le τ).2.1 u).1)
      (intervalIntegral.integral_nonneg (by linarith) fun u _ =>
        ((bump_function_integral_bounds.bump_function_properties_bump_function_integral_bounds hη h_vanishing h_four_beta_le_delta (by linarith) (by positivity : (0 : ℝ) ≤ (r : ℝ) * Δ)
          (fun k => (h_orthogonality_4 _ _ _ _).1) (fun k hk => h_phi_prop_2 _ _ _ _ hk)).2.1 u).1))
    (fun r => (bump_function_integral_bounds.bump_function_properties_bump_function_integral_bounds hη h_vanishing h_four_beta_le_delta (by linarith) (by positivity)
          (fun k => (h_orthogonality_4 _ _ _ _).1) (fun k hk => h_phi_prop_2 _ _ _ _ hk)).1)
    (fun r => (bump_function_integral_bounds.bump_function_properties_bump_function_integral_bounds hη h_vanishing h_four_beta_le_delta (by linarith) (by positivity)
          (fun k => (h_orthogonality_4 _ _ _ _).1) (fun k hk => h_phi_prop_2 _ _ _ _ hk)).2.1)
    (fun r => (bump_function_integral_bounds.bump_function_properties_bump_function_integral_bounds hη h_vanishing h_four_beta_le_delta (by linarith) (by positivity)
          (fun k => (h_orthogonality_4 _ _ _ _).1) (fun k hk => h_phi_prop_2 _ _ _ _ hk)).2.2.1)
    (fun r => (bump_function_integral_bounds.bump_function_properties_bump_function_integral_bounds hη h_vanishing h_four_beta_le_delta (by linarith) (by positivity)
          (fun k => (h_orthogonality_4 _ _ _ _).1) (fun k hk => h_phi_prop_2 _ _ _ _ hk)).2.2.2.2.1)
    (fun r => (bump_function_integral_bounds.bump_function_properties_bump_function_integral_bounds hη h_vanishing h_four_beta_le_delta (by linarith) (by positivity)
          (fun k => (h_orthogonality_4 _ _ _ _).1) (fun k hk => h_phi_prop_2 _ _ _ _ hk)).2.2.2.2.2.1)
    (fun r => (bump_function_integral_bounds.bump_function_properties_bump_function_integral_bounds hη h_vanishing h_four_beta_le_delta (by linarith) (by positivity)
          (fun k => (h_orthogonality_4 _ _ _ _).1) (fun k hk => h_phi_prop_2 _ _ _ _ hk)).2.2.2.2.2.2.1)
    (fun r hr => by
      have two_r_t_eq_rho : (r : ℝ) * Δ ≤ T := by
        have : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
        nlinarith
      obtain ⟨-, -, -, -, -, h_sum_estimate, -, -⟩ := bump_function_integral_bounds.bounds_and_sum_estimate (φ := φ) (c1 := c1) hη h_vanishing
        h_beta_bound_11 hε h_eps_lt hc1 h_ne_zero_right hu0 obtain_hyp h_orthogonality_4 h_max_ideal_prop two_r_t_eq_rho τ
      have top_val_eq := (bump_function_integral_bounds.bump_function_properties_bump_function_integral_bounds hη h_vanishing h_four_beta_le_delta (by linarith) (by positivity : (0 : ℝ) ≤ (r : ℝ) * Δ)
          (fun k => (h_orthogonality_4 τ ⌊(r : ℝ) * Δ⌋₊ (bump_function_integral_bounds.step_count_bound_bump_function_integral_bounds ε T Δ r) k).1)
          (fun k hk => h_phi_prop_2 τ ⌊(r : ℝ) * Δ⌋₊ (bump_function_integral_bounds.step_count_bound_bump_function_integral_bounds ε T Δ r) k hk)).2.2.2.2.2.1
      have hI : 0 < ∫ u in (r : ℝ) * Δ..(r : ℝ) * Δ + Δ, bump_function_integral_bounds.weight_function_composition φ η β ε T Δ τ r u :=
        lt_of_lt_of_le (by positivity) top_val_eq
      show (bump_function_integral_bounds.ratio_of_integrals φ η β ε T Δ γ ψ τ r) * _ = _
      unfold bump_function_integral_bounds.ratio_of_integrals
      exact div_mul_cancel₀ _ hI.ne')
  have reduce_polynomial_identity_to_S := fun τ : G => bump_function_integral_bounds.approximation_error_bounds_bump_function_integral_bounds hψ (γ := γ) hu0 h_ne_zero_right (by linarith) hRT hTR τ
  have product_valuation_bound_relation_valuation_construction := fun τ : G => bump_function_integral_bounds.target_function_properties hψ (γ := γ) (by linarith : (0 : ℝ) < 2 * ε * T) valuation_subring_integral.le τ
  refine ⟨T, val_subring_le_t, summed_weighted_ratio φ η β ε T Δ γ ψ R,
    fun τ u => summed_weighted_ratio φ η β ε T Δ γ ψ R τ u - bump_function_integral_bounds.piecewise_integral_average γ ψ (2 * ε * T) T Δ R τ u,
    fun τ u => bump_function_integral_bounds.piecewise_integral_average γ ψ (2 * ε * T) T Δ R τ u - target γ ψ (2 * ε * T) T τ u,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    obtain ⟨h1, h2, h3, -⟩ := h_degree_cond τ
    exact ⟨h1, h2, h3⟩
  · intro τ u
    exact ((h_degree_cond τ).2.2.2.1 u).1
  · calc ∑ τ : G, ∫ u in (0 : ℝ)..T, summed_weighted_ratio φ η β ε T Δ γ ψ R τ u ^ 2 ≤ ∑ τ : G, 512 * (2 * ε * T) :=
          Finset.sum_le_sum fun τ _ => (h_degree_cond τ).2.2.2.2.1
      _ = (Fintype.card G : ℝ) * (512 * (2 * ε * T)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 1100 * ((Fintype.card G : ℝ) + 1) * (2 * ε * T) := by nlinarith
  · intro τ u
    ring
  · intro τ
    have ratio_bounded : ∀ u, 0 ≤ summed_weighted_ratio φ η β ε T Δ γ ψ R τ u ∧ summed_weighted_ratio φ η β ε T Δ γ ψ R τ u ≤ 16 :=
      fun u => (h_degree_cond τ).2.2.2.1 u
    have h_measurable_5 := (h_degree_cond τ).1
    obtain ⟨p_eq_maximal_ideal, hPb, -, -, -⟩ := reduce_polynomial_identity_to_S τ
    have htm := (product_valuation_bound_relation_valuation_construction τ).1
    have h_measurable_diff : Measurable (fun u => summed_weighted_ratio φ η β ε T Δ γ ψ R τ u - bump_function_integral_bounds.piecewise_integral_average γ ψ (2 * ε * T) T Δ R τ u) := by
      have : (fun u => summed_weighted_ratio φ η β ε T Δ γ ψ R τ u - bump_function_integral_bounds.piecewise_integral_average γ ψ (2 * ε * T) T Δ R τ u) =
          fun u => summed_weighted_ratio φ η β ε T Δ γ ψ R τ u - target γ ψ (2 * ε * T) T τ u -
            (bump_function_integral_bounds.piecewise_integral_average γ ψ (2 * ε * T) T Δ R τ u - target γ ψ (2 * ε * T) T τ u) := by
        funext u; ring
      rw [this]
      exact (h_measurable_5.sub htm).sub p_eq_maximal_ideal
    constructor
    · refine bump_function_integral_bounds.interval_integrable_bounded h_measurable_diff (K := 22) (fun u => ?_) 0 T
      obtain ⟨witness_exists_4, h1b⟩ := ratio_bounded u
      obtain ⟨h_abs_bound_3, h2b⟩ := abs_le.1 (hPb u)
      obtain ⟨h3a, b_norm_bound⟩ := (product_valuation_bound_relation_valuation_construction τ).2.1 u
      have h4 : 2 * ε * T / (2 * ε * T + max u 0) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [le_max_right u 0]
      rw [abs_le]
      constructor <;> linarith
    · exact bump_function_integral_bounds.interval_integrable_bounded p_eq_maximal_ideal hPb 0 T
  · intro τ t
    obtain ⟨-, -, -, -, -, h_17, obtain_last⟩ := h_degree_cond τ
    have omega1_relation : 0 ≤ logarithmic_main_term (2 * ε * T) T := by linarith
    have hC : (128 : ℝ) ≤ 1100 * ((Fintype.card G : ℝ) + 1) := by
      have : (0 : ℝ) ≤ Fintype.card G := by positivity
      nlinarith
    have hmM : 0 ≤ (m : ℝ) * logarithmic_main_term (2 * ε * T) T := by positivity
    constructor
    · refine (h_17 t).trans ?_
      rw [← m_eq_inv_delta]
      have := mul_le_mul_of_nonneg_right hC (mul_nonneg hmM beta_ne_zero.le)
      nlinarith
    · intro ht
      refine (obtain_last t ht).trans ?_
      rw [← m_eq_inv_delta]
      have hC' : (208 : ℝ) ≤ 1100 * ((Fintype.card G : ℝ) + 1) := by
        have : (0 : ℝ) ≤ Fintype.card G := by positivity
        nlinarith
      have := mul_le_mul_of_nonneg_right hC' hmM
      rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
      nlinarith
  · intro τ t
    obtain ⟨p_eq_maximal_ideal, hPb, hPi, h_poly_identity_3, h_matrix_identity⟩ := reduce_polynomial_identity_to_S τ
    have hγ : 0 ≤ |γ| := abs_nonneg γ
    have hM := hM1
    have hcard : (0 : ℝ) ≤ Fintype.card G := by positivity
    constructor
    · refine (bump_function_integral_bounds.truncated_integral_bound_bump_function_integral_bounds valuation_subring_integral.le
        (bump_function_integral_bounds.interval_integrable_bounded p_eq_maximal_ideal hPb 0 T) t).trans ?_
      refine hPi.trans ?_
      rw [show 1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * logarithmic_main_term (2 * ε * T) T / (m : ℝ) =
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * (Δ * logarithmic_main_term (2 * ε * T) T) by
        rw [hΔ]; ring]
      have h1 : 8 * (1 + |γ|) * Δ * (1 + logarithmic_main_term (2 * ε * T) T) ≤
          16 * (1 + |γ|) * (Δ * logarithmic_main_term (2 * ε * T) T) := by
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 8 * (1 + |γ|) * Δ by positivity)
        nlinarith
      have h2 : 16 * (1 + |γ|) * (Δ * logarithmic_main_term (2 * ε * T) T) ≤
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * (Δ * logarithmic_main_term (2 * ε * T) T) := by
        have : 0 ≤ (1 + |γ|) * (Δ * logarithmic_main_term (2 * ε * T) T) := by positivity
        nlinarith
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ = _ := by ring
    · intro ht
      refine (bump_function_integral_bounds.truncated_integral_bound_by_variation valuation_subring_integral.le p_eq_maximal_ideal h_poly_identity_3 (fun u _ => hPb u) ht).trans ?_
      rw [div_le_div_iff_of_pos_right (abs_pos.2 ht)]
      have h1 : 2 * (2 * 4 + (eVariationOn (fun u => bump_function_integral_bounds.piecewise_integral_average γ ψ (2 * ε * T) T Δ R τ u -
          target γ ψ (2 * ε * T) T τ u) (Set.Icc 0 T)).toReal) ≤
          96 * (1 + |γ|) * logarithmic_main_term (2 * ε * T) T := by
        have := mul_le_mul_of_nonneg_left hM (show 0 ≤ 20 * (1 + |γ|) by positivity)
        nlinarith
      have h2 : 96 * (1 + |γ|) * logarithmic_main_term (2 * ε * T) T ≤
          1100 * ((Fintype.card G : ℝ) + 1) * (1 + |γ|) * logarithmic_main_term (2 * ε * T) T := by
        have : 0 ≤ (1 + |γ|) * logarithmic_main_term (2 * ε * T) T := by positivity
        nlinarith
      exact h1.trans h2
  · exact bump_function_integral_bounds.spectral_bound_with_error_terms (m := m) hm hΔ hη h_vanishing h_beta_in_span hRT hψ hε h_eps_lt hc1 hδ hu0 obtain_hyp h_orthogonality_4 h_phi_prop_2 h_max_ideal_prop hQ
      (fun τ u => (h_degree_cond τ).2.2.2.1 u)

end spectral_character_approximation
