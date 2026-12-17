module

public import Proofs.additive_combinatorics_sieve_11
public import Proofs.weighted_indicator_sieve
public import Proofs.uniform_independence_norm
public import Proofs.rational_approximation_construction
public import Proofs.rational_approx_construction
public import Proofs.power_product_factorization_bounds
public import Proofs.power_bound_estimates

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

structure auxiliary_structure_for_main_construction (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) {σ : Type} [Fintype σ] [DecidableEq σ]
    (S : σ → CoefficientData g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)] (J : ∀ α, w.field_sieve_data sc (q α) (S α).iterative_join)
    (P : Nat.Primes) (s : σ → ℝ) (cS : ℕ) where
  sc' : sieve_parameter_context
  scale_params_2 : sieve_parameter_context
  h_sc_conditions : sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 3
  param_constraints_2 : main_hypothesis_bundle_main_sieve_estimate cS sc' g
  t_eq_two_sc_t : scale_params_2.ω = sc.ω ∧ scale_params_2.n = sc.n ∧ scale_params_2.lo = sc.lo ∧ scale_params_2.Y = sc.Y ∧ scale_params_2.T = 2 * sc.T
  e'' : scale_params_2.e = (sc.T ^ 30)⁻¹
  τ'' : scale_params_2.τ ≤ sc.τ ∧ scale_params_2.τ ≤ sc'.τ ∧ scale_params_2.τ ≤ (sc.T ^ 40)⁻¹ ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹
  G'' : sc.G ≤ scale_params_2.G ∧ sc'.G ≤ scale_params_2.G
  h : ℕ
  D : σ → ℕ
  exponent_bound : σ → ℕ
  ne_zero_h : NeZero h
  discriminant_nonzero : ∀ α, NeZero (D α)
  ne_zero_all : ∀ α, NeZero (exponent_bound α)
  h_d_h_sq_ne_zero : ∀ α, NeZero (D α * h ^ 2)
  t_pow_le_h : sc.T ^ 40 ≤ h
  h_le : (h : ℝ) ≤ 2 * sc.T ^ 40
  h_pow_bound_39 : ∀ α, (exponent_bound α : ℝ) * sc.T ^ 40 ≤ q α
  q_bound_2 : ∀ α, (q α : ℝ) ≤ 2 * D α * sc.T ^ (12 * cS + 262)
  q_lower_bound_3 : ∀ α, (P : ℝ) * h * D α * sc.T ^ 41 ≤ q α
  log_q_lower_bound : ∀ α, sc.n * g.K * g.η ≤ Real.log (q α)
  y_pow_times_beta_pow_le : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cS ≤ ((D α * h ^ 2 : ℕ) : ℝ)
  scaled_bound_inequality : ∀ α, ((D α * h ^ 2 : ℕ) : ℝ) * sc'.T ^ cS ≤ exponent_bound α
  h_sieve_bound_3 : ∀ α, 4 * (P : ℝ) * ((D α * h ^ 2 : ℕ) : ℝ) ≤ sc'.τ * exponent_bound α
  log_sum_bound : ∑ α, (Real.log (exponent_bound α) + Real.log ((D α * h ^ 2 : ℕ) : ℝ)) ≤ sc'.T
  cardinality_bound_7 : ∀ α, 4 * sc'.Y ^ sc'.n ≤ sc'.τ * ((D α * h ^ 2 : ℕ) : ℝ)
  torsion_character_quotient_representation : ∀ α, @main_construction_data_additive_combinatorics_sieve.field_sieve_data w scale_params_2 (exponent_bound α) (ne_zero_all α) (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) 0)
  is_special_element_def : ∀ α, @main_construction_data_additive_combinatorics_sieve.field_sieve_data w scale_params_2 (D α * h ^ 2) (h_d_h_sq_ne_zero α)
    (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) 1)
  h_main_bound_8 : ∀ (U' : ∀ α, product_finite_type → ZMod (exponent_bound α)) (Y' : ∀ α, product_finite_type → ZMod (D α * h ^ 2)),
    (∀ α, @uniform_random_variable _ (@ZMod.fintype _ (ne_zero_all α)) (U' α)) →
    (∀ α, @uniform_random_variable _ (@ZMod.fintype _ (h_d_h_sq_ne_zero α)) (Y' α)) →
    w.good_reduction_element sc' (fun k : σ ⊕ σ => k.elim
        (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (g.β * sc'.T) 0)
        (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (g.β * sc'.T) 1))
      (fun k : σ ⊕ σ => k.elim (fun α => lift_vec_to_O (U' α)) (fun α => lift_vec_to_O (Y' α)))
      (span_of_finset_pairwise Finset.univ fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (torsion_character_quotient_representation α).Y (U' α))
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (is_special_element_def α).Y (Y' α)))
  h_approx_field : ∀ α, w.field_sieve_data scale_params_2 (q α) (S α).iterative_join
  operator_J_as_sum_of_X : ∀ α, (h_approx_field α).Y = (J α).Y

attribute [instance] auxiliary_structure_for_main_construction.ne_zero_h auxiliary_structure_for_main_construction.discriminant_nonzero auxiliary_structure_for_main_construction.ne_zero_all auxiliary_structure_for_main_construction.h_d_h_sq_ne_zero

abbrev auxiliary_structure_for_main_construction.local_data_modular_frame_parameters {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {g : Parameters} {σ : Type} [Fintype σ] [DecidableEq σ]
    {S : σ → CoefficientData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.field_sieve_data sc (q α) (S α).iterative_join}
    {P : Nat.Primes} {s : σ → ℝ} {cS : ℕ} (ST : auxiliary_structure_for_main_construction w sc g S hi q J P s cS) : Type :=
  (∀ α : σ, ZMod (ST.exponent_bound α)) × (∀ _ : σ, ZMod (ST.h ^ 2)) × (∀ _ : σ, ZMod ST.h) × (∀ α : σ, ZMod (ST.D α))


open power_and_inverse_bounds

private theorem exists_J_with_given_Y (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.approximation_structure_field_sieve_construction sc.ω q sc.n a R B e τ ε) (hR : R ≤ sc.G) (hB : B ≤ sc.G) (he : e ≤ sc.e) (hτ : sc.τ ≤ τ)
    (hε : ε ≤ sc.e) (hs : decreasing_truncated_sequence_prop sc.n a) (hl : ∀ m μ, a m μ ≤ 1)
    (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo) (apply_extension : 10 * sc.Y ^ sc.n ≤ sc.τ * q)
    (nonvanishing_log_representation : Real.log q ≤ sc.T) : ∃ J : w.field_sieve_data sc q a, J.Y = ζ.Y := by
  obtain ⟨ζ', h⟩ := ζ.mono w hR hB he hτ hε
  exact ⟨⟨ζ', hs, hl, hsupp, apply_extension, nonvanishing_log_representation⟩, h⟩

private def modified_scaling_cubed_T (sc : sieve_parameter_context) (g : Parameters) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ) : sieve_parameter_context where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := (sc.T ^ (3 * cS + 3))⁻¹
  τ := (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹
  G := (g.β * sc.T) ^ (2 * ch + 3 * cS + 40)
  lo := sc.lo
  Y := sc.Y
  scaled_component_has := sc.scaled_component_has
  n_at_least_one := sc.n_at_least_one
  log_bound_34 := sc.log_bound_34.trans (T_le_T_cubed sc.sc_T_lower_bound)
  sc_T_lower_bound := (sc.sc_T_lower_bound).trans (T_le_T_cubed sc.sc_T_lower_bound)
  t_upper_bound := by
    have := (two_T_and_T_cubed_le_beta_T_pow sc.sc_T_lower_bound hβ (2 * ch + 3 * cS + 37)).2
    rwa [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
  chain_edge_lengths_positive := inv_pos.2 (pow_pos (by linarith [sc.sc_T_lower_bound]) _)
  linear_log_cubic_bound := inverse_T_pow_le_inv_T_cubed sc.sc_T_lower_bound cS
  tau_positive_2 := inv_pos.2 (pow_pos (by linarith [sc.sc_T_lower_bound]) _)
  tau_le_bound_2 := inverse_higher_power_bound sc.sc_T_lower_bound cS
  scale_bound := hΛ

private def modified_scaling_doubled_T (sc : sieve_parameter_context) (g : Parameters) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ) : sieve_parameter_context where
  ω := sc.ω
  n := sc.n
  T := 2 * sc.T
  e := (sc.T ^ 30)⁻¹
  τ := min sc.τ (sc.T ^ (12 * cS + 130))⁻¹
  G := max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40))
  lo := sc.lo
  Y := sc.Y
  scaled_component_has := sc.scaled_component_has
  n_at_least_one := sc.n_at_least_one
  log_bound_34 := sc.log_bound_34.trans (by linarith [sc.sc_T_lower_bound])
  sc_T_lower_bound := by linarith [sc.sc_T_lower_bound]
  t_upper_bound := by
    have := (two_T_and_T_cubed_le_beta_T_pow sc.sc_T_lower_bound hβ (2 * ch + 3 * cS + 37)).1
    rw [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
    exact this.trans (le_max_right _ _)
  chain_edge_lengths_positive := inv_pos.2 (pow_pos (by linarith [sc.sc_T_lower_bound]) _)
  linear_log_cubic_bound := (inverse_T30_and_higher_power_bounds sc.sc_T_lower_bound cS).1
  tau_positive_2 := lt_min sc.tau_positive_2 (inv_pos.2 (pow_pos (by linarith [sc.sc_T_lower_bound]) _))
  tau_le_bound_2 := (min_le_right _ _).trans (inverse_T30_and_higher_power_bounds sc.sc_T_lower_bound cS).2
  scale_bound := hΛ




theorem field_construction_existence (hH : uniform_nonempty_property) (cS : ℕ) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → CoefficientData g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).morphism_structure (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ sc.T) →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (S α).iterative_join) (P : Nat.Primes), (P : ℝ) ≤ sc.T →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
      Nonempty (auxiliary_structure_for_main_construction w sc g S hi q J P s cS) := by
  obtain ⟨ch, hch⟩ := hH (3 * cS + 30)
  refine ⟨20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000, ?_⟩
  intro w sc g sieve_card_bound σ _ _ hcard S h_finite_4 hi h_exists_bound_2 q _ hq h_log_inverse_eq J P hP s hs
  obtain ⟨⟨he, term_dkpmwk⟩, hW⟩ := sieve_card_bound
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ h1).trans hW.2.2.1
  have one_le_lambda : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ := ratio_power_le_Lambda hT hβ hW.2.2.2.2.1
  have rank_exp_bound : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ :=
    max_bound_power_inequality hT hβ hW.2.2.2.2.1 sc.scale_bound sc.chain_edge_lengths_positive he (by linarith [sc.t_upper_bound])
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | h
    · exact h.ge
    · exact (div_pos g.beta_pos_x (by linarith)).le.trans h.1
  have support_subset_s : ∀ α, s α ≤ g.β * sc.T ^ 3 := fun α => by
    rcases hs α with h | h
    · rw [h]; positivity
    · exact h.2.trans (mul_le_mul_of_nonneg_left (T_le_T_cubed hT) g.beta_pos_x.le)
  have h_scaled_weight : integral_section_main ch sc g sc.T := downward_closing hW (by omega)
  obtain ⟨h, norm_le_one_2, h_infimum⟩ : ∃ h : ℕ, sc.T ^ 40 ≤ h ∧ (h : ℝ) ≤ 2 * sc.T ^ 40 :=
    ⟨⌈sc.T ^ 40⌉₊, Nat.le_ceil _, by
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ sc.T ^ 40 by positivity)
      have := one_le_pow₀ (n := 40) h1
      linarith⟩
  obtain ⟨prod_linear_derivation_polynomial, h_in_closure_approx, h_d_mul_d_inv⟩ : ∃ prod_linear_derivation_polynomial h_in_closure_approx : σ → ℕ, ∀ α, 1 ≤ prod_linear_derivation_polynomial α ∧ 1 ≤ h_in_closure_approx α ∧
      (h_in_closure_approx α : ℝ) * sc.T ^ 40 ≤ q α ∧ (q α : ℝ) ≤ 2 * prod_linear_derivation_polynomial α * sc.T ^ (12 * cS + 262) ∧
      (P : ℝ) * h * prod_linear_derivation_polynomial α * sc.T ^ 41 ≤ q α ∧ sc.n * g.K * g.η ≤ Real.log (q α) ∧
      sc.Y ^ sc.n * (g.β * sc.T ^ 3) ^ cS ≤ ((prod_linear_derivation_polynomial α * h ^ 2 : ℕ) : ℝ) ∧
      ((prod_linear_derivation_polynomial α * h ^ 2 : ℕ) : ℝ) * (sc.T ^ 3) ^ cS ≤ h_in_closure_approx α ∧
      4 * (P : ℝ) * ((prod_linear_derivation_polynomial α * h ^ 2 : ℕ) : ℝ) ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ * h_in_closure_approx α ∧
      4 * sc.Y ^ sc.n ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((prod_linear_derivation_polynomial α * h ^ 2 : ℕ) : ℝ) ∧
      sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ (h_in_closure_approx α : ℝ) ∧ (h_in_closure_approx α : ℝ) ≤ Real.exp sc.T ∧
      sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ ((prod_linear_derivation_polynomial α * h ^ 2 : ℕ) : ℝ) ∧
      ((prod_linear_derivation_polynomial α * h ^ 2 : ℕ) : ℝ) ≤ Real.exp sc.T ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * h_in_closure_approx α ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * ((prod_linear_derivation_polynomial α * h ^ 2 : ℕ) : ℝ) ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * q α ∧
      Real.log (h_in_closure_approx α) ≤ sc.T ∧ Real.log ((prod_linear_derivation_polynomial α * h ^ 2 : ℕ) : ℝ) ≤ sc.T := by
    have h_strict_witness : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (h1.trans (T_le_Y hW (by omega)))
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
    have log_height_upper_bound_height_bounds_and_monotonicity := fun α => existence_of_factorization_pair (ch := ch) (cS := cS) hT hW.2.2.1 h_strict_witness (hq α) (h_log_inverse_eq α) hP1 hP term_dkpmwk norm_le_one_2 h_infimum
    choose prod_linear_derivation_polynomial h_in_closure_approx h_d_mul_d_inv using log_height_upper_bound_height_bounds_and_monotonicity
    refine ⟨prod_linear_derivation_polynomial, h_in_closure_approx, fun α => ?_⟩
    obtain ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, shift_erase⟩ := h_d_mul_d_inv α
    exact ⟨a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, log_bound_power_and_inverse_bounds hW (by omega) (hq α), shift_erase⟩
  have h_log_card_bound_5 : ∑ α, (Real.log (h_in_closure_approx α) + Real.log ((prod_linear_derivation_polynomial α * h ^ 2 : ℕ) : ℝ)) ≤ sc.T ^ 3 :=
    sum_bounded_by_T_cubed hT hcard _ _ (fun α => (h_d_mul_d_inv α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun α => (h_d_mul_d_inv α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have ne_zero_h : NeZero h := ⟨by have : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ (by linarith)) norm_le_one_2; exact_mod_cast (show (h:ℝ) ≠ 0 by linarith)⟩
  have discriminant_nonzero : ∀ α, NeZero (prod_linear_derivation_polynomial α) := fun α => ⟨by have := (h_d_mul_d_inv α).1; omega⟩
  have ne_zero_all : ∀ α, NeZero (h_in_closure_approx α) := fun α => ⟨by have := (h_d_mul_d_inv α).2.1; omega⟩
  have h_d_h_sq_ne_zero : ∀ α, NeZero (prod_linear_derivation_polynomial α * h ^ 2) := fun α => ⟨Nat.mul_ne_zero (discriminant_nonzero α).out (pow_ne_zero _ ne_zero_h.out)⟩
  have hst : ∀ α (k : ℕ), decreasing_truncated_sequence_prop sc.n (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) k) ∧
      g.consistent_weighting (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) k) ∧
      ∀ m μ, weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) k m μ ≤ 1 :=
    fun α k => constructed_object_properties_additive_combinatorics_sieve sc.n g P (S α) (hi α) (h_finite_4 α) (hs0 α) le_rfl k
  have hsupp : ∀ α (k : ℕ) m μ, weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) k m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    have h_ball_bound_3 : 1 < g.β * sc.T := by nlinarith
    have hlo : g.β * sc.T < sc.lo := by
      have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
      exact h2.trans_le ((pow_le_pow_right₀ h_ball_bound_3.le (by omega)).trans hW.2.2.2.1)
    exact fun α k => nonzero_coeff_index_bounds_power_and_inverse_bounds (hst α k).2.1 hβ hW.2.1 hlo
  have approximation_bound_7 : ∀ α, w.approximation_structure_field_sieve_construction sc.ω (h_in_closure_approx α) sc.n (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) 0) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w sc g h_scaled_weight _ (h_in_closure_approx α) (hst α 0).1 (hst α 0).2.1 (hst α 0).2.2 (h_d_mul_d_inv α).2.2.2.2.2.2.2.2.2.2.1
      (h_d_mul_d_inv α).2.2.2.2.2.2.2.2.2.2.2.1).some
  have h_approximation_prop : ∀ α, w.approximation_structure_field_sieve_construction sc.ω (prod_linear_derivation_polynomial α * h ^ 2) sc.n (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) 1) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w sc g h_scaled_weight _ (prod_linear_derivation_polynomial α * h ^ 2) (hst α 1).1 (hst α 1).2.1 (hst α 1).2.2
      (h_d_mul_d_inv α).2.2.2.2.2.2.2.2.2.2.2.2.1 (h_d_mul_d_inv α).2.2.2.2.2.2.2.2.2.2.2.2.2.1).some
  set bound_integral_scaling := modified_scaling_cubed_T sc g cS ch hβ one_le_lambda with tensor_eval_eq_one
  set nonvanishing_or_specialization_dichotomy_result := modified_scaling_doubled_T sc g cS ch hβ rank_exp_bound with h_phi_bound
  have term_pfijol : sc.T ^ ch ≤ nonvanishing_or_specialization_dichotomy_result.G ∧ g.β * sc.T ^ ch ≤ nonvanishing_or_specialization_dichotomy_result.G := by
    have h_ball_bound_3 : sc.T ≤ g.β * sc.T := by nlinarith
    have hb1 : 1 ≤ g.β * sc.T := h1.trans h_ball_bound_3
    have hA : g.β * sc.T ^ ch ≤ (g.β * sc.T) ^ (ch + 1) := by
      rw [pow_succ, mul_comm _ (g.β * sc.T)]
      exact mul_le_mul (le_mul_of_one_le_right (by linarith) h1) (pow_le_pow_left₀ (by linarith) h_ball_bound_3 ch)
        (by positivity) (by positivity)
    have hB : (g.β * sc.T) ^ (ch + 1) ≤ (g.β * sc.T) ^ (2 * ch + 3 * cS + 40) := pow_le_pow_right₀ hb1 (by omega)
    refine ⟨le_max_of_le_right ?_, le_max_of_le_right (hA.trans hB)⟩
    exact (pow_le_pow_left₀ (by linarith) h_ball_bound_3 ch).trans ((pow_le_pow_right₀ hb1 (by omega)).trans hB)
  have e2_intertwining : (sc.T ^ (3 * cS + 30))⁻¹ ≤ nonvanishing_or_specialization_dichotomy_result.e :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  have hτ2 : nonvanishing_or_specialization_dichotomy_result.τ ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ :=
    (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
  have a_sq_le_j : ∀ α, ∃ torsion_character_quotient_representation : w.field_sieve_data nonvanishing_or_specialization_dichotomy_result (h_in_closure_approx α) (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) 0), torsion_character_quotient_representation.Y = (approximation_bound_7 α).Y :=
    fun α => exists_J_with_given_Y w nonvanishing_or_specialization_dichotomy_result (approximation_bound_7 α) term_pfijol.1 term_pfijol.2 e2_intertwining hτ2 e2_intertwining (hst α 0).1 (hst α 0).2.2 (hsupp α 0)
      (h_d_mul_d_inv α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (((h_d_mul_d_inv α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (by
        show sc.T ≤ 2 * sc.T; linarith))
  have height_sum_bound_5 : ∀ α, ∃ is_special_element_def : w.field_sieve_data nonvanishing_or_specialization_dichotomy_result (prod_linear_derivation_polynomial α * h ^ 2) (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) 1),
      is_special_element_def.Y = (h_approximation_prop α).Y :=
    fun α => exists_J_with_given_Y w nonvanishing_or_specialization_dichotomy_result (h_approximation_prop α) term_pfijol.1 term_pfijol.2 e2_intertwining hτ2 e2_intertwining (hst α 1).1 (hst α 1).2.2 (hsupp α 1)
      (h_d_mul_d_inv α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (((h_d_mul_d_inv α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans (by
        show sc.T ≤ 2 * sc.T; linarith))
  have h_step_mean : ∀ α, ∃ J' : w.field_sieve_data nonvanishing_or_specialization_dichotomy_result (q α) (S α).iterative_join, J'.Y = (J α).Y := fun α =>
    (J α).scale_module w rfl rfl rfl rfl (by show sc.T ≤ 2 * sc.T; linarith)
      (he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))) (le_max_left _ _) (min_le_left _ _)
      (h_d_mul_d_inv α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  choose torsion_character_quotient_representation w_torsion_quotient using a_sq_le_j
  choose is_special_element_def h_special using height_sum_bound_5
  choose h_approx_field h_choice_9 using h_step_mean
  refine ⟨{
    sc' := bound_integral_scaling
    scale_params_2 := nonvanishing_or_specialization_dichotomy_result
    h_sc_conditions := ⟨rfl, rfl, rfl, rfl, rfl⟩
    param_constraints_2 := ?_
    t_eq_two_sc_t := ⟨rfl, rfl, rfl, rfl, rfl⟩
    e'' := rfl
    τ'' := ?_
    G'' := ⟨le_max_left _ _, le_max_right _ _⟩
    h := h
    D := prod_linear_derivation_polynomial
    exponent_bound := h_in_closure_approx
    ne_zero_h := ne_zero_h
    discriminant_nonzero := discriminant_nonzero
    ne_zero_all := ne_zero_all
    h_d_h_sq_ne_zero := h_d_h_sq_ne_zero
    t_pow_le_h := norm_le_one_2
    h_le := h_infimum
    h_pow_bound_39 := fun α => (h_d_mul_d_inv α).2.2.1
    q_bound_2 := fun α => (h_d_mul_d_inv α).2.2.2.1
    q_lower_bound_3 := fun α => (h_d_mul_d_inv α).2.2.2.2.1
    log_q_lower_bound := fun α => (h_d_mul_d_inv α).2.2.2.2.2.1
    y_pow_times_beta_pow_le := fun α => (h_d_mul_d_inv α).2.2.2.2.2.2.1
    scaled_bound_inequality := fun α => (h_d_mul_d_inv α).2.2.2.2.2.2.2.1
    h_sieve_bound_3 := fun α => (h_d_mul_d_inv α).2.2.2.2.2.2.2.2.1
    log_sum_bound := h_log_card_bound_5
    cardinality_bound_7 := fun α => (h_d_mul_d_inv α).2.2.2.2.2.2.2.2.2.1
    torsion_character_quotient_representation := torsion_character_quotient_representation
    is_special_element_def := is_special_element_def
    h_main_bound_8 := ?_
    h_approx_field := h_approx_field
    operator_J_as_sum_of_X := h_choice_9 }⟩
  · refine ⟨⟨?_, ?_⟩, cubed_T_variant hW (by omega)⟩
    · show (sc.T ^ (3 * cS + 3))⁻¹ ≤ ((sc.T ^ 3) ^ cS)⁻¹
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
    · exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ h1 (by omega)).trans hW.2.2.1)
  · refine ⟨min_le_left _ _, (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))⟩
  · intro U' Y' hU' hY'
    let qq : σ ⊕ σ → ℕ := Sum.elim h_in_closure_approx (fun α => prod_linear_derivation_polynomial α * h ^ 2)
    let twisted_section : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := Sum.elim (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) 0)
      (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (s α) 1)
    have hq' : ∀ k, NeZero (qq k) := fun k => Sum.rec (motive := fun k => NeZero (qq k)) ne_zero_all h_d_h_sq_ne_zero k
    let option_product_coproduct_index : ∀ k, w.approximation_structure_field_sieve_construction bound_integral_scaling.ω (qq k) bound_integral_scaling.n (twisted_section k) (sc.T ^ ch) (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹
        (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ := fun k =>
      Sum.rec (motive := fun k => w.approximation_structure_field_sieve_construction bound_integral_scaling.ω (qq k) bound_integral_scaling.n (twisted_section k) (sc.T ^ ch) (g.β * sc.T ^ ch)
        (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹) approximation_bound_7 h_approximation_prop k
    let lie_ideal_dimension_bounds : ∀ k, product_finite_type → ZMod (qq k) := fun k => Sum.rec (motive := fun k => product_finite_type → ZMod (qq k)) U' Y' k
    have u_le_u_sq : ∀ k, uniform_random_variable (lie_ideal_dimension_bounds k) := fun k => Sum.rec (motive := fun k => uniform_random_variable (lie_ideal_dimension_bounds k)) hU' hY' k
    let cc : σ ⊕ σ → ℝ≥0 := Sum.elim (fun α => (s α / (g.β * sc.T ^ 3)).toNNReal)
      (fun α => (s α / (g.β * sc.T ^ 3)).toNNReal)
    have h_key_result_3 : 0 < g.β * sc.T ^ 3 := by positivity
    have hcc : ∀ k, cc k ≤ 1 := by
      intro k
      have : ∀ α, (s α / (g.β * sc.T ^ 3)).toNNReal ≤ 1 := fun α => by
        rw [Real.toNNReal_le_one]; exact (div_le_one h_key_result_3).2 (support_subset_s α)
      cases k <;> exact this _
    have hN : Fintype.card (σ ⊕ σ) ≤ 2 * Fintype.card σ + 1 := by rw [Fintype.card_sum]; omega
    have h_degree_le_n := multi_constraint_bound (ch := ch) (cS := cS) (N := 2 * Fintype.card σ + 1) hT hβ hW.2.2.2.2.1 (by omega)
      (by push_cast; linarith)
    have key := w.main_result_product_indexed bound_integral_scaling option_product_coproduct_index (fun k => Sum.rec (motive := fun k => decreasing_truncated_sequence_prop sc.n (twisted_section k))
      (fun α => (hst α 0).1) (fun α => (hst α 1).1) k) lie_ideal_dimension_bounds u_le_u_sq cc hcc hN (by omega) (one_le_pow₀ (by linarith))
      (by positivity) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h1)) (by positivity)
      (δ := (sc.T ^ (3 * cS + 3))⁻¹ / 2) (by positivity) h_degree_le_n.1 le_rfl h_degree_le_n.2.1 h_degree_le_n.2.2.1 h_degree_le_n.2.2.2.1 h_degree_le_n.2.2.2.2
    have e1 : (fun k : σ ⊕ σ => k.elim (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (g.β * bound_integral_scaling.T) 0)
        (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) P (g.β * bound_integral_scaling.T) 1)) = (fun k m μ => cc k * twisted_section k m μ) := by
      funext k m μ
      cases k with
      | inl α => exact (scaling_identity_additive_combinatorics_sieve g _ _ _ (hs0 α) h_key_result_3 0 m μ).symm
      | inr α => exact (scaling_identity_additive_combinatorics_sieve g _ _ _ (hs0 α) h_key_result_3 1 m μ).symm
    have e2 : (fun k : σ ⊕ σ => k.elim (fun α => lift_vec_to_O (U' α)) (fun α => lift_vec_to_O (Y' α))) = (fun k => lift_vec_to_O (lie_ideal_dimension_bounds k)) := by
      funext k; cases k <;> rfl
    have eval_rename_sum_inr_eq_aeval_map : (fun k : σ ⊕ σ => k.elim (fun α => (s α / (g.β * bound_integral_scaling.T)).toNNReal • (torsion_character_quotient_representation α).Y (U' α))
        (fun α => (s α / (g.β * bound_integral_scaling.T)).toNNReal • (is_special_element_def α).Y (Y' α))) = (fun k => cc k • (option_product_coproduct_index k).Y (lie_ideal_dimension_bounds k)) := by
      funext k
      cases k with
      | inl α =>
        show (s α / (g.β * sc.T ^ 3)).toNNReal • (torsion_character_quotient_representation α).Y (U' α) = (s α / (g.β * sc.T ^ 3)).toNNReal • (approximation_bound_7 α).Y (U' α)
        rw [w_torsion_quotient]
      | inr α =>
        show (s α / (g.β * sc.T ^ 3)).toNNReal • (is_special_element_def α).Y (Y' α) = (s α / (g.β * sc.T ^ 3)).toNNReal • (h_approximation_prop α).Y (Y' α)
        rw [h_special]
    rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
    exact key

end additive_combinatorics_sieve
