module

public import Proofs.sieve_decomposition_bounds
public import Proofs.covering_contraction
public import Proofs.good_bad_index_cardinality
public import Proofs.weight_counting_sieve_estimate
public import Proofs.sieve_counting_estimate
public import Proofs.analytic_bound_existence
public import Proofs.asymptotic_counting_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.exponential_polynomial_growth_bounds_2

open spectral_character_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

theorem eta_le_s_neg_three {A x η : ℝ} (hA : 0 ≤ A) (hx : (2 : ℝ) ^ 11 ≤ x) (hη : η ≤ x ^ (-(2 * A + 8))) :
    η ≤ 1 / (2 : ℝ) ^ choose_gal_lift A x := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hg := counting_estimate_sieve.upper_bound_power hA hx1
  have h1 : (2 : ℝ) ^ choose_gal_lift A x ≤ x ^ (2 * A + 8) := by
    have e : x ^ (2 * A + 8) = x * x ^ (2 * A + 7) := by
      rw [show (2 * A + 8 : ℝ) = 1 + (2 * A + 7) by ring, Real.rpow_add hx0, Real.rpow_one]
    rw [e]
    exact le_trans hg (mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hx0.le _))
  rw [Real.rpow_neg hx0.le] at hη
  rw [one_div]
  exact le_trans hη (inv_anti₀ (by positivity) h1)

theorem B_bound {x A aQ c₀ P m G : ℝ} (hx : 2 ≤ x) (hc₀ : 0 ≤ c₀)
    (hP : P ≤ x ^ aQ) (hm0 : 0 ≤ m) (hm : m ≤ 51 * x) (h_min_spec : 0 ≤ G) (hG : G ≤ 2 ^ 11 * x ^ (2 * A + 7)) :
    P * m * G ≤ x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h1 : x ^ aQ ≤ x ^ |aQ| := Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self _)
  have h2 : (2 : ℝ) ^ 17 ≤ x ^ (17 : ℝ) := by
    rw [show (17 : ℝ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) hx 17
  have h3 : 1 ≤ x ^ (3 * c₀) := Real.one_le_rpow hx1 (by linarith)
  have e : x ^ (3 * c₀ + |aQ| + 2 * A + 25) =
      x ^ (3 * c₀) * x ^ (17 : ℝ) * (x ^ |aQ| * x ^ (1 : ℝ) * x ^ (2 * A + 7)) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  rw [e, Real.rpow_one]
  have hu : 0 ≤ x ^ |aQ| * x * x ^ (2 * A + 7) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hx0.le _) hx0.le) (Real.rpow_nonneg hx0.le _)
  have height_one_spectrum_of_maximal : (51 * 2 ^ 11 : ℝ) ≤ x ^ (3 * c₀) * x ^ (17 : ℝ) := by
    have := mul_le_mul h3 h2 (by norm_num) (Real.rpow_nonneg hx0.le _)
    linarith
  calc P * m * G ≤ x ^ |aQ| * (51 * x) * (2 ^ 11 * x ^ (2 * A + 7)) :=
        mul_le_mul (mul_le_mul (le_trans hP h1) hm hm0 (Real.rpow_nonneg hx0.le _)) hG h_min_spec
          (mul_nonneg (Real.rpow_nonneg hx0.le _) (by linarith))
    _ = (51 * 2 ^ 11) * (x ^ |aQ| * x * x ^ (2 * A + 7)) := by ring
    _ ≤ (x ^ (3 * c₀) * x ^ (17 : ℝ)) * (x ^ |aQ| * x * x ^ (2 * A + 7)) :=
        mul_le_mul_of_nonneg_right height_one_spectrum_of_maximal hu

theorem cubed_power_over_count_bound {x c₀ aQ A : ℝ} (hx : 1 ≤ x) (hA : 0 ≤ A) {N n M : ℕ} (hN : 1 ≤ N)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hP : ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ) :
    (x ^ c₀) ^ 3 / (prime_scaled_bound N n M : ℝ) ≤ x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
  have hx0 : 0 < x := by linarith
  have hP1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.mul_pos (Nat.mul_pos hN hn) hM)
  have hP0 : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by linarith
  have ha : (prime_scaled_bound N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    unfold prime_scaled_bound; exact Real.coe_toNNReal _ (Real.rpow_nonneg hP0.le _)
  have ha' : ((N * n * M : ℕ) : ℝ)⁻¹ ≤ (prime_scaled_bound N n M : ℝ) := by
    rw [ha, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have h_a_pos : 0 < (prime_scaled_bound N n M : ℝ) := lt_of_lt_of_le (inv_pos.2 hP0) ha'
  have hPa : 1 ≤ ((N * n * M : ℕ) : ℝ) * (prime_scaled_bound N n M : ℝ) := by
    calc (1 : ℝ) = ((N * n * M : ℕ) : ℝ) * ((N * n * M : ℕ) : ℝ)⁻¹ := (mul_inv_cancel₀ hP0.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left ha' hP0.le
  have hS : 0 ≤ (x ^ c₀) ^ 3 := pow_nonneg (Real.rpow_nonneg hx0.le _) 3
  have hE : 0 ≤ x ^ |aQ| := Real.rpow_nonneg hx0.le _
  have h1 : x ^ aQ ≤ x ^ |aQ| := Real.rpow_le_rpow_of_exponent_le hx (le_abs_self _)
  have h2 : 1 ≤ x ^ (2 * A + 25) := Real.one_le_rpow hx (by linarith)
  have e : x ^ (3 * c₀ + |aQ| + 2 * A + 25) =
      x ^ c₀ * x ^ c₀ * x ^ c₀ * x ^ |aQ| * x ^ (2 * A + 25) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 1; ring
  have hQ : ((N * n * M : ℕ) : ℝ) * (prime_scaled_bound N n M : ℝ) ≤ x ^ |aQ| * x ^ (2 * A + 25) * (prime_scaled_bound N n M : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ h_a_pos.le
    calc ((N * n * M : ℕ) : ℝ) ≤ x ^ |aQ| := le_trans hP h1
      _ = x ^ |aQ| * 1 := (mul_one _).symm
      _ ≤ x ^ |aQ| * x ^ (2 * A + 25) := mul_le_mul_of_nonneg_left h2 hE
  rw [e, div_le_iff₀ h_a_pos]
  calc (x ^ c₀) ^ 3 = (x ^ c₀) ^ 3 * 1 := (mul_one _).symm
    _ ≤ (x ^ c₀) ^ 3 * (((N * n * M : ℕ) : ℝ) * (prime_scaled_bound N n M : ℝ)) := mul_le_mul_of_nonneg_left hPa hS
    _ ≤ (x ^ c₀) ^ 3 * (x ^ |aQ| * x ^ (2 * A + 25) * (prime_scaled_bound N n M : ℝ)) := mul_le_mul_of_nonneg_left hQ hS
    _ = _ := by ring

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.exponential_polynomial_growth_bounds_2

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem large_sieve_condition.mono {w : main_construction_data_additive_combinatorics_sieve L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : sieve_parameter_context} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.valuation_lifting sc (q α) (a α)}
    {R R' D D' ε ε' : ℝ} (h : large_sieve_condition w J R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    large_sieve_condition w J R' D' ε' := fun X hX =>
  additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_sequence.mono w (h X hX) hR hD (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))

def weighted_sum_with_log_term {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η β₀ : ℝ) (q₃ : ℕ) (C h_main_bound_4 x : ℝ) : ℝ :=
  h * (∑ α : Fin N × Fin n × Fin M, grid_function_type.wt (grid_function_type.exists_J_prime_halved fun k => f α.1 k - α.2.1) η n 0 (ceil_beta_over_eta β₀ η)) *
      Real.log q₃ + (N * n * M : ℕ) * h * n ^ 2 * (C * Real.log n + h_main_bound_4 * Real.log x)

def galois_orbit_weighted_sum {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (η x β₀ : ℝ) (τ : L ≃ₐ[ℚ] L) : ℝ :=
  ∑ ν : Fin (good_cardinality N n M g) ⊕ Fin (bad_cardinality N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
    grid_function_type.wt (grid_function_type.exists_J_prime_halved (spectral_character_approximation.galois_indexed_function L (good_shifted_function f g) (bad_slice_function f g η x) τ ν τ')) η n 0 (ceil_beta_over_eta β₀ η)

def composite_estimate_function (w₀ : main_construction_data_additive_combinatorics_sieve L) (ϖ : 𝓞 L) {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η β₀ : ℝ) (q₃ : ℕ) (C h_main_bound_4 x S ν h_analytic_expr : ℝ) : ℝ :=
  complex_error_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (prime_scaled_bound N n M) (weighted_sum_with_log_term (n := n) (M := M) f h η β₀ q₃ C h_main_bound_4 x) S h ν (choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ)
    (linear_fraction_bound (Fintype.card (L ≃ₐ[ℚ] L)) n h_analytic_expr S)

theorem combined_error_bound_box_coordinate_decomposition (w₀ : main_construction_data_additive_combinatorics_sieve L) (ϖ : 𝓞 L) {β₀ c₁ : ℝ} (hβ₀ : 0 < β₀) (h_weakly_holomorphic : β₀ ≤ 1 / 100) (hc₁ : 0 < c₁)
    (C : ℝ) :
    ∃ c₁' C' : ℝ, 0 < c₁' ∧ ∀ ϑ : ℝ, 0 < ϑ → ∀ δ : ℝ, 0 < δ → ∃ h_main_bound_4 : ℝ, 0 < h_main_bound_4 ∧ ∀ A a aQ : ℝ, 0 ≤ A → ∃ h_ring_hom_approx : ℝ, ∀ c₀ : ℝ,
    h_ring_hom_approx ≤ c₀ → ∃ a' x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(2 * A + 8)) → ∀ n : ℕ, 1 ≤ n → x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    (∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η n (f t)) → c₁ * n ≤ weighted_sum_over_range β₀ η f →
    (1 ≤ good_cardinality N n M (choose_gal_lift A x) ∧ (bad_cardinality N n M (choose_gal_lift A x) : ℝ) ≤ C' * good_cardinality N n M (choose_gal_lift A x) ∧
      ((good_cardinality N n M (choose_gal_lift A x) + bad_cardinality N n M (choose_gal_lift A x) : ℕ) : ℝ) ≤ x ^ a' ∧
      (∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η n (good_shifted_function (n := n) (M := M) f (choose_gal_lift A x) t)) ∧ (∀ t b, bounded_frequency_condition_spectral_character_approximation β₀ η n (bad_slice_function (n := n) (M := M) f (choose_gal_lift A x) η x t b)) ∧
      c₁' * n ≤ weighted_sum_over_range β₀ η (good_shifted_function (n := n) (M := M) f (choose_gal_lift A x))) ∧
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ q q₃ : ℕ, x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 → x ^ 2 ≤ Real.log q₃ →
    Real.log q₃ ≤ Real.log q + log_max_bound_function w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ τ : L ≃ₐ[ℚ] L,
      (x ^ (-(3 * A + 12)) ≤ 1 ∧ 0 ≤ weighted_sum_with_log_term (n := n) (M := M) f h η β₀ q₃ C h_main_bound_4 x ∧
        weighted_sum_with_log_term (n := n) (M := M) f h η β₀ q₃ C h_main_bound_4 x ≤ h ^ 2 * x ^ (100 * c₀) ∧
        (2 : ℝ) ^ choose_gal_lift A x * (linear_fraction_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀) +
          3 * choose_gal_lift A x / x ^ c₀) ≤ 1 ∧
        composite_estimate_function w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C h_main_bound_4 x (x ^ c₀) ν (x ^ (-(3 * A + 12))) + choose_gal_lift A x * (x ^ c₀) ^ 46 ≤
          h ^ 2 * x ^ (100 * c₀) ∧
        (2 : ℝ) ^ choose_gal_lift A x / (64 * n) * (composite_estimate_function w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C h_main_bound_4 x (x ^ c₀) ν (x ^ (-(3 * A + 12))) +
          choose_gal_lift A x * (x ^ c₀) ^ 46) ≤ h ^ 2 * x ^ (100 * c₀)) ∧
      (x ^ c₀) ^ 3 / prime_scaled_bound N n M ≤ x ^ a' ∧
      exponential_over_theta (choose_gal_lift A x) (64 * n) (prime_scaled_bound N n M) (composite_estimate_function w₀ ϖ (n := n) (M := M) f h η β₀ q₃ C h_main_bound_4 x (x ^ c₀) ν (x ^ (-(3 * A + 12))))
          (x ^ c₀) ≤
        h * galois_orbit_weighted_sum (n := n) (M := M) f (choose_gal_lift A x) η x β₀ τ * Real.log q + good_cardinality N n M (choose_gal_lift A x) * h * n ^ 2 *
          (C' * Real.log n + δ * Real.log x) ∧
      three_times_exponential_bound (choose_gal_lift A x) (64 * n) (prime_scaled_bound N n M) (linear_fraction_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀))
          (x ^ c₀) (Real.sqrt (N * n * M * (eval_S n + 1) * Fintype.card (L ≃ₐ[ℚ] L) * 4 * n)) /
        Real.sqrt (good_cardinality N n M (choose_gal_lift A x) + bad_cardinality N n M (choose_gal_lift A x)) ≤ x ^ (-A) := by
  have hd : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hdR : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast hd
  have preservation : 0 ≤ log_max_bound_function w₀ ϖ := by
    unfold log_max_bound_function
    have := Real.log_nonneg (show (1 : ℝ) ≤ max (choose_generator_element w₀ ϖ) 4 from le_trans (by norm_num) (le_max_right _ _))
    linarith
  have hs : 1 ≤ |C| + log_max_bound_function w₀ ϖ + |choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ| + 1 := by
    have := abs_nonneg C; have := abs_nonneg (choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ); linarith
  have hC' : (60 : ℝ) ≤ 1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + log_max_bound_function w₀ ϖ + |choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ| + 1) := by
    have := mul_le_mul hdR hs zero_le_one (by linarith)
    nlinarith
  refine ⟨c₁ ^ 2 / (4 * β₀), 1000 * Fintype.card (L ≃ₐ[ℚ] L) * (|C| + log_max_bound_function w₀ ϖ + |choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ| + 1),
    div_pos (pow_pos hc₁ 2) (by linarith), ?_⟩
  intro ϑ h_threshold_pos δ hδ
  refine ⟨δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)), div_pos hδ (by linarith), ?_⟩
  intro A a aQ hA
  refine ⟨2 * A + |aQ| + 20, ?_⟩
  intro c₀ hc₀
  have c_nonneg_x : 0 ≤ c₀ := by have := abs_nonneg aQ; linarith
  obtain ⟨x₁, hx₁⟩ := counting_estimate_sieve.defect_at_b w₀ ϖ hβ₀ h_weakly_holomorphic C h_threshold_pos hδ hA hc₀
  obtain ⟨x₃, hx₃⟩ := counting_estimate_sieve.filtration_shift_parameters w₀ ϖ hβ₀ h_weakly_holomorphic hc₁ C hδ hA hc₀
  obtain ⟨x₄, integral_point_val⟩ := counting_estimate_sieve.multi_inequality_chain_2 hA hc₀ (Fintype.card (L ≃ₐ[ℚ] L)) hd
  refine ⟨3 * c₀ + |aQ| + 2 * A + 25, max (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11)), ?_⟩
  intro x hx η h_eta_prop h_trace_eq_2 n hn h_extra_hyp hnx N M f hN hM h_one_le_product_2 h_ball_bound_2 top_val_eq
  have hm1 := le_max_left x₁ x₃
  have exponential_inverse_for_level_two := le_max_right x₁ x₃
  have m_ge_three := le_max_left x₄ ((2 : ℝ) ^ 11)
  have exp_inv_level_two := le_max_right x₄ ((2 : ℝ) ^ 11)
  have h_max_lt_chain := le_max_left (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11))
  have h_one_le_pow_30 := le_max_right (max x₁ x₃) (max x₄ ((2 : ℝ) ^ 11))
  have h_x1_prop : x₁ ≤ x := by linarith
  have h_x3_le_x : x₃ ≤ x := by linarith
  have log_x_sq_upper_bound : x₄ ≤ x := by linarith
  have hx2 : (2 : ℝ) ^ 11 ≤ x := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx2
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx2
  have hxt : (2 : ℝ) ≤ x := le_trans (by norm_num) hx2
  have hg : 10 ≤ choose_gal_lift A x := counting_estimate_sieve.lower_bound_ten A x
  have h_cc_nonzero : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_eta_prop
  have generic_point_support : η ≤ 1 / (2 : ℝ) ^ choose_gal_lift A x := exponential_polynomial_growth_bounds_2.eta_le_s_neg_three hA hx2 h_trace_eq_2
  have eta_le_one_hundredth : η ≤ 1 / 100 := by
    have eval_sum_result : (2 : ℝ) ^ 10 ≤ 2 ^ choose_gal_lift A x := pow_le_pow_right₀ (by norm_num) hg
    have hd_one_one := one_div_le_one_div_of_le (by norm_num) eval_sum_result
    have h12 : (1 : ℝ) / 2 ^ 10 ≤ 1 / 100 := by norm_num
    linarith
  have h_dioph_approx_cond : (n : ℝ) ≤ x := by
    have h := Real.rpow_le_rpow_of_exponent_le hx1 (show (0.9 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h
    linarith
  have h_param_ineq_2 := counting_estimate_sieve.good_plus_bad_count_equals_total N n M (choose_gal_lift A x)
  have hB := counting_estimate_sieve.bad_count_bounded_by_sixty_times_good N n M hn hg
  have hK := counting_estimate_sieve.good_count_is_positive hN hn hM hg
  have h_b_le_c_n : (bad_cardinality N n M (choose_gal_lift A x) : ℝ) ≤ 60 * good_cardinality N n M (choose_gal_lift A x) := by exact_mod_cast hB
  have id_decomposition : ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤
      ∑ α : Fin N × Fin n × Fin M, grid_function_type.wt (grid_function_type.exists_J_prime_halved fun k => f α.1 k - α.2.1) η n 0 (ceil_beta_over_eta β₀ η) := by
    refine le_trans (counting_estimate_sieve.lower_bound_on_weighted_sum_counting_estimate_sieve f h_ball_bound_2 hβ₀ h_cc_nonzero hN hn hM hc₁.le top_val_eq) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ =>
      counting_estimate_sieve.eta_times_sum_le_weight h_cc_nonzero fun k => le_trans (Nat.sub_le _ _) ((h_ball_bound_2 α.1).1 k)
  have h_sum_wt : (∑ α : Fin N × Fin n × Fin M, grid_function_type.wt (grid_function_type.exists_J_prime_halved fun k => f α.1 k - α.2.1) η n 0
      (ceil_beta_over_eta β₀ η)) ≤ ((N * n * M : ℕ) : ℝ) * n := by
    calc _ ≤ ∑ _α : Fin N × Fin n × Fin M, (n : ℝ) :=
          Finset.sum_le_sum fun α _ => counting_estimate_sieve.weight_bounded_by_m _ hβ₀ h_weakly_holomorphic h_cc_nonzero eta_le_one_hundredth n
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin]
          push_cast
          ring
  have h_w_nonneg_2 : 0 ≤ ∑ α : Fin N × Fin n × Fin M,
      grid_function_type.wt (grid_function_type.exists_J_prime_halved fun k => f α.1 k - α.2.1) η n 0 (ceil_beta_over_eta β₀ η) :=
    le_trans (mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by linarith))) id_decomposition
  have h_factorization_6 : ((good_cardinality N n M (choose_gal_lift A x) + bad_cardinality N n M (choose_gal_lift A x) : ℕ) : ℝ) ≤
      x ^ (3 * c₀ + |aQ| + 2 * A + 25) := by
    rw [h_param_ineq_2]
    have h_r_le_r_prime : ((eval_S n : ℕ) : ℝ) = 50 * n := by unfold eval_S; push_cast; ring
    have e : ((N * n * M * ((eval_S n + 1) * 2 ^ choose_gal_lift A x) : ℕ) : ℝ) =
        ((N * n * M : ℕ) : ℝ) * ((eval_S n : ℝ) + 1) * (2 : ℝ) ^ choose_gal_lift A x := by push_cast; ring
    rw [e]
    exact exponential_polynomial_growth_bounds_2.B_bound hxt c_nonneg_x h_one_le_product_2 (by positivity) (by rw [h_r_le_r_prime]; linarith)
      (by positivity) (counting_estimate_sieve.upper_bound_power hA hx1)
  refine ⟨⟨hK, le_trans h_b_le_c_n (mul_le_mul_of_nonneg_right hC' (Nat.cast_nonneg _)), h_factorization_6,
    fun t => counting_estimate_sieve.construction_a_preserves_property f _ h_ball_bound_2 t,
    fun t b => counting_estimate_sieve.construction_b_preserves_property f _ h_ball_bound_2 h_weakly_holomorphic h_cc_nonzero generic_point_support hn h_dioph_approx_cond t b, ?_⟩, ?_⟩
  · have := counting_estimate_sieve.construction_a_preserves_lower_bound (M := M) f h_ball_bound_2 hβ₀ h_cc_nonzero hN hn hM hg hc₁.le top_val_eq
    calc c₁ ^ 2 / (4 * β₀) * n = c₁ ^ 2 * n / (4 * β₀) := by ring
      _ ≤ _ := this
  intro h norm_le_one_2 h_integral_val q q₃ integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one h_bounded_denominator h_extra_param_3 ν h_nonneg_12 hν τ
  have h_log_bound_160 : Real.log q₃ ≤ 2 * x ^ 2 + log_max_bound_function w₀ ϖ * n + Real.log x ^ 3 := by linarith
  obtain ⟨el_nonneg, witness_tuple_4, h_obtained_7⟩ := integral_point_val x log_x_sq_upper_bound n hn hnx N M hN hM h_one_le_product_2
  have hS : 0 < x ^ c₀ := Real.rpow_pos_of_pos hx0 _
  have h_el_le_one : linear_fraction_bound (Fintype.card (L ≃ₐ[ℚ] L)) n (x ^ (-(3 * A + 12))) (x ^ c₀) ≤ 1 := by
    have h2g : (1 : ℝ) ≤ 2 ^ choose_gal_lift A x := one_le_pow₀ (by norm_num)
    have h3 : 0 ≤ 3 * (choose_gal_lift A x : ℝ) / x ^ c₀ := div_nonneg (by positivity) hS.le
    exact le_trans (le_add_of_nonneg_right h3)
      (le_trans (le_mul_of_one_le_left (add_nonneg el_nonneg h3) h2g) witness_tuple_4)
  obtain ⟨diophantine_approx, const_in_ideal, h_star_proj, il_le_hl⟩ := hx₃ x h_x3_le_x n hn hnx N M hN hM h_one_le_product_2 _ id_decomposition h_sum_wt h norm_le_one_2 h_integral_val
    (Real.log q₃) h_bounded_denominator h_log_bound_160 ν h_nonneg_12 hν _ el_nonneg h_el_le_one
  have h_card_bound_58 : ((N * n * M * ((eval_S n + 1) * 2 ^ choose_gal_lift A x) : ℕ) : ℝ) ≤ 61 * (good_cardinality N n M (choose_gal_lift A x) : ℝ) := by
    rw [← h_param_ineq_2]; push_cast; linarith
  have w_continuous_on := counting_estimate_sieve.main_weight_inequality_counting_estimate_sieve (M := M) f (choose_gal_lift A x) h_ball_bound_2 hβ₀ h_weakly_holomorphic h_cc_nonzero generic_point_support hn h_dioph_approx_cond τ
  have hex := hx₁ x h_x1_prop n hn h_extra_hyp hnx N M hN hM h_one_le_product_2 _ _ _ h_w_nonneg_2 h_sum_wt h_card_bound_58 w_continuous_on h norm_le_one_2 h_integral_val
    (Real.log q) (Real.log q₃) integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one h_bounded_denominator h_extra_param_3 ν h_nonneg_12 hν _ el_nonneg h_el_le_one
  have eps_times_one_minus_eps_zero : x ^ (-(3 * A + 12)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  refine ⟨⟨eps_times_one_minus_eps_zero, diophantine_approx, const_in_ideal, witness_tuple_4, h_star_proj, il_le_hl⟩, exponential_polynomial_growth_bounds_2.cubed_power_over_count_bound hx1 hA hN hn hM h_one_le_product_2, hex, ?_⟩
  rw [← Nat.cast_add, h_param_ineq_2]
  exact h_obtained_7

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

