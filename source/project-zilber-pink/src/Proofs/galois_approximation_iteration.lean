module
public import Proofs.field_element_construction
public import Proofs.galois_valuation_product
public import Proofs.galois_field_decomposition
public import Proofs.sieve_density_frobenius
import Proofs.galois_field_nonempty
import Proofs.field_sieve_construction
import Proofs.inner_product_bounds
import Proofs.weighted_integral_bounds
import Proofs.field_sieve_invariants
import Proofs.independent_family_recursive_approx
import Proofs.galois_entropy_invariance
import Proofs.bounded_algebraic_integers_existence
import Proofs.power_divisor_bounds
import Proofs.analytic_product_bound
import Proofs.parameter_inequality_chains
import Proofs.field_bound_chain
import Proofs.basis_coefficient_bound
import Proofs.disjoint_support_weighted_sum
import Proofs.sieve_polynomial_bounds
import Proofs.event_probability_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem main_iteration_step_field_galois_approximation_2 (hH : uniform_nonempty_property L) (c₁ : ℕ) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters), w.full_approximation_property_field_sieve_construction c sc g →
    ∀ (p₀ : transcendental_witness L), ((p₀.1.P : ℕ) ∈ additive_combinatorics_sieve.totally_split_primes_set L) → ((p₀.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L), R ≤ sc.n + 1 → 0 < R →
    ∀ (C : chain_of_boxes g sc.n R τ₀ τ₁ (((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T))),
    ∀ (N₀ u : ℕ), 1 ≤ N₀ → Nat.Coprime N₀ (p₀.1.P : ℕ) →
      sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((N₀ * u : ℕ) : ℝ) ≤ sc.T →
    ∃ (sc' : sieve_parameter_context) (G : field_data_structure_field_valuation_galois (w.ext_galois_basis 1) w.supported_by_K_only) (hR : G.n = R) (G₀ e₀ ε₀ κ : ℝ)
      (extended_configuration_data : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc'.ω τ' (G.modulus_exponent_shifted k) sc'.n (C.S r τ').iterative_join G₀ G₀ e₀ sc'.τ ε₀)
      (to_real_block_matrix : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc'.ω τ' (G.M k) sc'.n (C.S r τ').iterative_join G₀ G₀ e₀ sc'.τ ε₀),
      G.parameter_constraints_modular_lift_approximations w c₁ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ ∧ G.q₀ = p₀.1.P ∧
      G.M 0 ≤ N₀ * u ∧
      (Fintype.card w.D : ℝ) * (((N₀ * u : ℕ) : ℝ) - G.M 0) ≤ sc'.τ / 4 * ((N₀ * u : ℕ) : ℝ) ∧
      (∃ A : ℝ, 0 ≤ A ∧ (Ideal.absNorm (Ideal.span {G.restrict_last_coords, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card w.D ∧
        (G.N : ℝ) * w.supported_by_K_only ^ 2 * A * N₀ * sc.T ^ 40 ≤ G.M 0) ∧
      sc'.T = sc.T ^ 20 ∧ sc.T ^ 8 ≤ (G.N : ℝ) ∧ (G.N : ℝ) ≤ 2 * sc.T ^ 8 ∧ sc.T ^ 20 ≤ g.β ∧
      sc'.e ≤ (sc'.T ^ 2)⁻¹ ∧ 0 ≤ κ ∧ 16 * (G.n : ℝ) * (Fintype.card w.D : ℝ) * κ * sc.T ≤ 1 ∧
      100 * (Fintype.card w.D : ℝ) ^ 2 * sc'.e * √sc'.T ≤ 1 / (4 * sc.T) ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹ ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc.T ≤ sc'.T ∧ sc.e ≤ sc'.e ∧ sc.G ≤ sc'.G ∧
      sc'.τ ≤ sc.τ ∧ 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * (G.M 0 : ℝ) ∧
      (∀ r k τ' (X : saturation_set → uniform_ball w.D (G.modulus_exponent_shifted k)), proper_analytic_action_data X → p_adic_norm_formula ((extended_configuration_data r k τ').Y X) ≤ 2 * √sc.T) ∧
      (∀ (Γ : Type) (Z : saturation_set → Γ), Loc Z → H Z ≤ sc.T → ∀ r k τ' (X : saturation_set → uniform_ball w.D (G.M k)), proper_analytic_action_data X →
        -κ ≤ fin_sum_inclusion (gamma_condition w.W Z) ((to_real_block_matrix r k τ').Y X)) ∧
      ∃ J' : w.valuation_lifting sc' (G.M 0) (fun τ' => (C.S R τ').iterative_join), ∀ τ', (J' τ').Y = (to_real_block_matrix G.n 0 τ').Y := by
  obtain ⟨cH, hF⟩ := existence_of_bound_c_for L hH
  obtain ⟨centralizing_element, h_divisibility_3⟩ : ∃ centralizing_element, centralizing_element = c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 20 * centralizing_element + 5 := ⟨_, rfl⟩
  obtain ⟨aH, hom_component_ne_zero⟩ : ∃ aH, aH = a * cH := ⟨_, rfl⟩
  obtain ⟨indicator_vec, iterated_deriv_eq⟩ : ∃ indicator_vec, indicator_vec = aH + a + 200 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1000 * (indicator_vec + aH + 2 * a + centralizing_element + 10) + 120 * (c₁ + aH) + 80 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc g hR p₀ hsplit hq₀ R τ₀ τ₁ h_integrally_closed r_nonneg matrix_inverse_data N₀ u hN₀ hcop hu height_product_bound_height_invariance_and_dependence nonvanishing_log_representation
  obtain ⟨⟨⟨he, term_kzinvj⟩, hK, k_eta_bound, h_bound_114, hlo, hΛ, term_fhrvmp, volume_real_thin_eq, h_bound_plus_kappa⟩, -, h_decomp_9, h_support_bound_6⟩ := hR
  have h_sc_lower_bound : 100 ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx_3 : 1 ≤ sc.T := by linarith
  have valuation_subring_integral : 0 < sc.T := by linarith
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx_3).trans h_bound_114
  have beta_ne_zero : 0 < g.β := by linarith
  have beta_in_t : 1 ≤ g.β * sc.T := by nlinarith
  have t_pow_le_truncation : ∀ m, m ≤ c → sc.T ^ m ≤ g.β := fun m hm => (pow_le_pow_right₀ analytic_approx_3 hm).trans h_bound_114
  have h_pow_bound_15 : ∀ m, m ≤ c → (g.β * sc.T) ^ m ≤ (g.β * sc.T) ^ c := fun m hm => pow_le_pow_right₀ beta_in_t hm
  have of_target_result := field_bound_chains.lo_le_Y_and_seven_le_Y sc
  have h_r_bound_le_qy : 1 ≤ sc.Y := by linarith [of_target_result.2]
  have norm_eq_self_2 : (sc.n : ℝ) ≤ sc.T := field_bound_chains.n_leq_T sc
  have last_component_6 : sc.T ≤ sc.T ^ a := le_self_pow₀ analytic_approx_3 (by omega)
  have h_t_le_sq : sc.T ≤ sc.T ^ 20 := le_self_pow₀ analytic_approx_3 (by norm_num)
  have one_le_t_pow_20 : 1 ≤ sc.T ^ 20 := analytic_approx_3.trans h_t_le_sq
  have analyticity_hyp_2 := w.entropy_admissible.galois_invariance_of_property 1
  have h_supported_by_k_2 : 1 ≤ w.supported_by_K_only := analyticity_hyp_2.one_le
  have c_lt_length : w.supported_by_K_only ≤ sc.T := (le_self_pow₀ h_supported_by_k_2 (by norm_num : (10 : ℕ) ≠ 0)).trans h_support_bound_6
  have moller_column_decomposition : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
    have : 0 < Fintype.card w.D := Fintype.card_pos_iff.2 (w.ext_galois_basis 1).index_nonempty
    exact_mod_cast this
  have h_moller_2 : (Fintype.card w.D : ℝ) ≤ sc.T := analyticity_hyp_2.card_le.trans c_lt_length
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) := by exact_mod_cast (p₀.1.P).2.one_lt.le
  have hRT : (R : ℝ) ≤ sc.T + 1 := by
    have : (R : ℝ) ≤ (sc.n : ℝ) + 1 := by exact_mod_cast h_integrally_closed
    linarith
  obtain ⟨π, h_irred_factor, h_graded_reduction, find_spec_triple⟩ := field_bound_chains.existence_bounded_algebraic_integers w p₀ hsplit R r_nonneg τ₀ τ₁
  have h_one_le_support_sq : 1 ≤ w.supported_by_K_only ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_supported_by_k_2) (one_le_pow₀ integral_valued_implies_bounded_denominator)
  have hV1 : 1 ≤ w.supported_by_K_only ^ 4 * (w.supported_by_K_only ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_supported_by_k_2) h_one_le_support_sq
  have z_sub_x_ne_zero : 1 ≤ 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β := by
    have : (1 : ℝ) ≤ 8 * ((R : ℝ) + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this moller_column_decomposition) one_le_exp_beta
  have h_weight_bound_12 : 1 ≤ (sc.T ^ 20) ^ (c₁ + aH) := one_le_pow₀ one_le_t_pow_20
  have hX1 : 1 ≤ (sc.T ^ 20) ^ (c₁ + aH) * (w.supported_by_K_only ^ 4 * (w.supported_by_K_only ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)) *
      (8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_weight_bound_12 hV1) z_sub_x_ne_zero
  have h_product_lower_bound_3 := field_bound_chains.analytic_bound_under_m (T := sc.T) (β := g.β) (Y := sc.Y) (supported_by_K_only := w.supported_by_K_only)
    (q := ((p₀.1.P : ℕ) : ℝ)) (d := (Fintype.card w.D : ℝ)) (M := ((N₀ * u : ℕ) : ℝ)) (n := sc.n) (R := R)
    (c₁ := c₁ + aH) (c := c) h_sc_lower_bound one_le_exp_beta h_r_bound_le_qy h_supported_by_k_2 c_lt_length integral_valued_implies_bounded_denominator hq₀ moller_column_decomposition h_moller_2 h_integrally_closed norm_eq_self_2 (by omega) height_product_bound_height_invariance_and_dependence
  obtain ⟨e, R', B₀, he1, h_r_ne_zero_3, h_b0_nonneg, hdvd, h_det_unit, huX, subgroup_le, bounded_analytic, hSB, sieve_nonzero_cond⟩ :=
    field_bound_chains.exists_power_divisor_with_bounds p₀.1.P (R := R) (T := sc.T) (d := (Fintype.card w.D : ℝ)) (β := g.β)
      (M := N₀ * u) r_nonneg analytic_approx_3 hq₀ hX1 (by positivity) hV1 moller_column_decomposition one_le_exp_beta h_product_lower_bound_3
  have : NeZero B₀ := ⟨h_b0_nonneg.ne'⟩
  have : NeZero R' := ⟨h_r_ne_zero_3.ne'⟩
  have deriv_u_eq_one : w.supported_by_K_only ^ 4 * (w.supported_by_K_only ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) ≤ (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    refine le_trans ?_ h_det_unit
    calc w.supported_by_K_only ^ 4 * (w.supported_by_K_only ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)
        = 1 * (w.supported_by_K_only ^ 4 * (w.supported_by_K_only ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)) * 1 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨G, h_g_bound, const_fn_bound, h_gap_strict, g_le_n, h_extra_10, all_evals_vanish_3, h_group_cond, hGH, -⟩ :=
    additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.integer_module_rank_bound (b := w.ext_galois_basis 1) (c := w.supported_by_K_only) p₀.1.P e R ⌈sc.T ^ 8⌉₊ B₀ R' π
      (w.supported_by_K_only ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) analyticity_hyp_2 he1 h_one_le_support_sq h_irred_factor deriv_u_eq_one bounded_analytic hdvd (fun _ : saturation_set => ()) (modular_update_probability.loc_const ())
  have h_one_le_n_4 : 1 ≤ G.n := h_gap_strict ▸ r_nonneg
  have h_g_zero_eq : G.M 0 = (p₀.1.P : ℕ) ^ (2 * e * R) * B₀ := by
    simp only [field_data_structure_field_valuation_galois.M, h_g_bound, const_fn_bound, h_gap_strict, h_extra_10, Nat.sub_zero]
  have sesquilinear_decomp_eq : G.has_sesquilinear_decomposition = (p₀.1.P : ℕ) ^ (2 * e * R) * R' := by
    simp only [field_data_structure_field_valuation_galois.has_sesquilinear_decomposition, h_g_bound, const_fn_bound, h_gap_strict, all_evals_vanish_3]
  have u_eq_p_pow_e : ((G.u : ℕ) : ℝ) = (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    simp only [field_data_structure_field_valuation_galois.u, h_g_bound, const_fn_bound]
  have h_gm_le_nu : G.M 0 ≤ N₀ * u := h_g_zero_eq ▸ hSB
  have h_product_lower_bound_4 : ∀ k, G.modulus_exponent_shifted k ≤ G.M 0 := field_bound_chains.coefficient_bound_by_initial_term G h_one_le_n_4
  have m_k_monotone : ∀ k, G.M k ≤ G.M 0 := field_bound_chains.M_k_monotone_decreasing G
  have h_b0_le_filter : ∀ k, G.B₀ ≤ G.modulus_exponent_shifted k := fun k => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
  have b_le_m_k : ∀ k, G.B₀ ≤ G.M k := fun k => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
  have m_zero_eq_pow : ((G.M 0 : ℕ) : ℝ) = (((p₀.1.P : ℕ) ^ (2 * e * R) * B₀ : ℕ) : ℝ) := by rw [h_g_zero_eq]
  have h_min_gap : 4 * (Fintype.card w.D : ℝ) * g.β * (((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ)) ≤
      ((N₀ * u : ℕ) : ℝ) := by rw [m_zero_eq_pow]; exact sieve_nonzero_cond
  have h_g_le_n0u : ((G.M 0 : ℕ) : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by exact_mod_cast h_gm_le_nu
  have h_nu_le_twogm : ((N₀ * u : ℕ) : ℝ) ≤ 2 * ((G.M 0 : ℕ) : ℝ) := by
    have h4 : (4 : ℝ) ≤ 4 * (Fintype.card w.D : ℝ) * g.β := by
      have := one_le_mul_of_one_le_of_one_le moller_column_decomposition one_le_exp_beta
      linarith only [this]
    have h5 : 0 ≤ ((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ) := by linarith only [h_g_le_n0u]
    have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_right h4 h5
    have h7 : (0 : ℝ) ≤ ((G.M 0 : ℕ) : ℝ) := by positivity
    linarith only [reduction_coordinate_height_dichotomy, h_min_gap, h7]
  have hQR : (((p₀.1.P : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) = ((G.has_sesquilinear_decomposition : ℕ) : ℝ) := by rw [sesquilinear_decomp_eq]
  have sesquilinear_le_b0 : ((G.has_sesquilinear_decomposition : ℕ) : ℝ) ≤ ((G.B₀ : ℕ) : ℝ) := by
    rw [← hQR, h_extra_10]
    have h0 : (0 : ℝ) ≤ (((p₀.1.P : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) := by positivity
    exact le_trans (le_mul_of_one_le_left h0 hV1) bounded_analytic
  have bound_expression_2 : 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n *
      (g.β * sc.T ^ 20) ^ (c₁ + aH) ≤ ((G.has_sesquilinear_decomposition : ℕ) : ℝ) := hQR ▸ subgroup_le
  have h_beta_t_pow_bound : 1 ≤ g.β * sc.T ^ 20 := one_le_mul_of_one_le_of_one_le one_le_exp_beta one_le_t_pow_20
  have h32 : 1 ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β := by
    have : (1 : ℝ) ≤ 32 * ((R : ℝ) + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this moller_column_decomposition) one_le_exp_beta
  have h_pos_6 : 0 ≤ sc.Y ^ sc.n := by positivity
  have h_power_bound_13 : sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.B₀ : ℕ) : ℝ) := by
    have h1 : g.β * sc.T ^ a ≤ (g.β * sc.T ^ 20) ^ a := by
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul (le_self_pow₀ one_le_exp_beta (by omega)) (pow_le_pow_right₀ analytic_approx_3 (by omega)) (by positivity)
        (by positivity)
    have h2 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T ^ 20) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T ^ 20) ^ aH := by rw [← pow_mul, hom_component_ne_zero]
        _ ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := pow_le_pow_right₀ h_beta_t_pow_bound (by omega)
    calc sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) := by gcongr
      _ = 1 * (sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH)) := by ring
      _ ≤ (32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) * (sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH)) := by
          gcongr
      _ = _ := by ring
      _ ≤ _ := bound_expression_2.trans sesquilinear_le_b0
  have depth_bound_hypothesis : ∀ q : ℕ, G.B₀ ≤ q → q ≤ G.M 0 →
      sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) ∧ (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := by
    intro q h1 h2
    have zero_character_bounded_denominator : (0 : ℝ) < q := by
      have : 0 < q := lt_of_lt_of_le G.prime_bound_positive h1
      exact_mod_cast this
    refine ⟨h_power_bound_13.trans (by exact_mod_cast h1), ?_⟩
    have h3 : (q : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by
      have : q ≤ N₀ * u := h2.trans h_gm_le_nu
      exact_mod_cast this
    have h4 := Real.log_le_log zero_character_bounded_denominator h3
    have h5 : 0 ≤ (Fintype.card w.D : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left h4 h5).trans nonvanishing_log_representation
  have h_pow : g.β * sc.T ^ a ≤ (g.β * sc.T) ^ a := field_bound_chains.power_bound_cs one_le_exp_beta valuation_subring_integral.le (by omega)
  have h_one_le_beta : 1 ≤ g.β * sc.T ^ a := one_le_mul_of_one_le_of_one_le one_le_exp_beta (analytic_approx_3.trans last_component_6)
  obtain ⟨h_t_le_bound, inv_t_le_inv, h_beta_inv_bound, power_bound_omega, h_map_eq⟩ := field_bound_chains.field_bound_chain (a := a) (cH := cH) (aH := aH) (c := c)
    h_sc_lower_bound h_bound_114 hΛ hom_component_ne_zero (by omega) (by omega) (by omega)
  let scale_params_3 : sieve_parameter_context := ⟨sc.ω, sc.n, sc.T, (sc.T ^ a)⁻¹, g.β⁻¹, (g.β * sc.T ^ a) ^ (cH + 1), sc.lo, sc.Y,
    sc.scaled_component_has, sc.n_at_least_one, sc.log_bound_13, sc.sc_T_lower_bound, h_t_le_bound, by positivity, inv_t_le_inv, by positivity, h_beta_inv_bound, power_bound_omega⟩
  have hee : sc.e ≤ (sc.T ^ (20 * centralizing_element))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by omega)))
  obtain ⟨t_pow_bound, h_inv_t_bound_2, beta_inv_bound_2, max_pow_le_lambda⟩ := field_bound_chains.field_bound_with_max (G := sc.G) (e := sc.e) (centralizing_element := centralizing_element) (indicator_vec := indicator_vec)
    (c := c) h_sc_lower_bound h_bound_114 hΛ sc.t_upper_bound sc.chain_edge_lengths_positive sc.scale_bound hee (by omega) (by omega) (by omega) (by omega)
  let sc' : sieve_parameter_context := ⟨sc.ω, sc.n, sc.T ^ 20, (sc.T ^ (20 * centralizing_element))⁻¹, g.β⁻¹, max sc.G ((g.β * sc.T) ^ indicator_vec), sc.lo,
    sc.Y, sc.scaled_component_has, sc.n_at_least_one, sc.log_bound_13.trans h_t_le_sq, sc.sc_T_lower_bound.trans h_t_le_sq, t_pow_bound, by positivity, h_inv_t_bound_2, by positivity,
    beta_inv_bound_2, max_pow_le_lambda⟩
  have h_power_bound_5 : (sc.T ^ a) ^ cH ≤ sc.T ^ c := by
    rw [← pow_mul, ← hom_component_ne_zero]; exact pow_le_pow_right₀ analytic_approx_3 (by omega)
  have h_extra_34 : w.scaled_approximation_condition_field_sieve_construction cH scale_params_3 g (sc.T ^ a) := by
    have h_power_ineq : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T) ^ aH := by rw [← pow_mul, hom_component_ne_zero]
        _ ≤ (g.β * sc.T) ^ c := h_pow_bound_15 _ (by omega)
    exact ⟨⟨hK.trans last_component_6, k_eta_bound.trans last_component_6, h_power_bound_5.trans h_bound_114, h_power_ineq.trans hlo, h_power_ineq.trans hΛ, term_fhrvmp,
      field_bound_chains.monotone_in_zeta_sieve_polynomial_bounds volume_real_thin_eq (inv_anti₀ (by positivity) h_power_bound_5), h_bound_plus_kappa⟩,
      main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w (inv_anti₀ (by positivity) h_power_bound_5) h_decomp_9, h_support_bound_6.trans last_component_6⟩
  have left_kernel_of_one_minus_eps : ∀ (q : ℕ) [NeZero q] (τ' : L ≃ₐ[ℚ] L) (r : ℕ), sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T → Nonempty (w.field_sieve_data scale_params_3 τ' q (matrix_inverse_data.S r τ').iterative_join) := by
    intro q _ τ' r h1 h2
    exact hF w τ' scale_params_3 g (sc.T ^ a) last_component_6 le_rfl h_extra_34 (pow_le_pow_right₀ h_one_le_beta (by omega))
      (inv_anti₀ (by positivity) (h_power_bound_5.trans h_bound_114)) le_rfl _ q (CoefficientData.S_is _ (matrix_inverse_data.f_eval_valuation_le_one r τ'))
      (CoefficientData.S_satisfies_additive_combinatorics_sieve _) (CoefficientData.S_bounded_by_one _) h1 h2
  have h_cast_left : ∀ k, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.modulus_exponent_shifted k : ℕ) : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (G.modulus_exponent_shifted k : ℕ) ≤ sc.T := fun k => depth_bound_hypothesis _ (h_b0_le_filter k) (h_product_lower_bound_4 k)
  have hMk : ∀ k, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.M k : ℕ) : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (G.M k : ℕ) ≤ sc.T := fun k => depth_bound_hypothesis _ (b_le_m_k k) (m_k_monotone k)
  let extended_configuration_data : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc'.ω τ' (G.modulus_exponent_shifted k) sc'.n (matrix_inverse_data.S r τ').iterative_join
      ((g.β * sc.T ^ a) ^ (cH + 1)) ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r k τ' => (Classical.choice (left_kernel_of_one_minus_eps (G.modulus_exponent_shifted k) τ' r (h_cast_left k).1 (h_cast_left k).2)).toapproximation_structure_field_sieve_construction
  let to_real_block_matrix : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.approximation_structure_field_sieve_construction sc'.ω τ' (G.M k) sc'.n (matrix_inverse_data.S r τ').iterative_join
      ((g.β * sc.T ^ a) ^ (cH + 1)) ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r k τ' => (Classical.choice (left_kernel_of_one_minus_eps (G.M k) τ' r (hMk k).1 (hMk k).2)).toapproximation_structure_field_sieve_construction
  have h_beta_2 : g.β ≠ 0 := beta_ne_zero.ne'
  obtain ⟨existence_of_idempotent_with_structure, decomposition_with_structured_data, aux_decomposition, h_decomp_component, h_decomp_prop, h_struct, h_property_8, h_decomposition_prop, h_structured_data_2, h_structured_data⟩ :=
    field_bound_chains.parameter_inequality_chain_field_bound_chains (T := sc.T) (β := g.β) (Y := sc.Y) (d := (Fintype.card w.D : ℝ)) (supported_by_K_only := w.supported_by_K_only)
      (n := sc.n) (R := R) (a := a) (cH := cH) (aH := aH) (indicator_vec := indicator_vec) (centralizing_element := centralizing_element) (c := c) h_sc_lower_bound one_le_exp_beta moller_column_decomposition h_moller_2 h_supported_by_k_2
      c_lt_length r_nonneg hRT h_r_bound_le_qy (hlo.trans of_target_result.1) sc.n_at_least_one sc.log_bound_13 ha hom_component_ne_zero iterated_deriv_eq (by omega) (by omega)
  have h_pow_le_pow_11 : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ c := by rw [← pow_mul]; exact pow_le_pow_right₀ analytic_approx_3 (by omega)
  have h_pow_bound_2 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ c := by
    calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by
          gcongr; exact field_bound_chains.power_bound_cs one_le_exp_beta valuation_subring_integral.le (by norm_num)
      _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := h_pow_bound_15 _ (by omega)
  have z_minus_two_bound : ((G.n : ℕ) : ℝ) = (R : ℝ) := by rw [h_gap_strict]
  have h_beta_bound_3 : 1 ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := one_le_pow₀ h_beta_t_pow_bound
  have h_succ_bound : 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β ≤ (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    refine le_trans ?_ h_det_unit
    calc 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β
        = 1 * 1 * (8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) := by ring
      _ ≤ _ := by gcongr
  have field_setup_downward : field_setup c₁ sc' g (sc.T ^ 20) := ⟨hK.trans h_t_le_sq, k_eta_bound.trans h_t_le_sq, h_pow_le_pow_11.trans h_bound_114, h_pow_bound_2.trans hlo,
    h_pow_bound_2.trans hΛ, term_fhrvmp, field_bound_chains.monotone_in_zeta_sieve_polynomial_bounds volume_real_thin_eq (inv_anti₀ (by positivity) h_pow_le_pow_11), h_bound_plus_kappa⟩
  have h_main_hypothesis_4 : G.parameter_constraints_modular_lift_approximations w c₁ sc' g p₀ τ₀ τ₁ ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ (sc.T ^ a)⁻¹ :=
    { jacobian_u_bound_exp := ⟨⟨⟨by
          show (sc.T ^ (20 * centralizing_element))⁻¹ ≤ ((sc.T ^ 20) ^ c₁)⁻¹
          rw [← pow_mul]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by omega)), le_rfl⟩, field_setup_downward⟩,
        field_setup_downward, main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono w (inv_anti₀ (by positivity) h_pow_le_pow_11) h_decomp_9, h_support_bound_6.trans h_t_le_sq⟩
      p_eq_q := h_g_bound.symm
      h_vanish_2 := by
        intro k hk
        rw [h_gap_strict, h_group_cond]
        exact h_graded_reduction k (h_gap_strict ▸ hk)
      q_le_two_x := by rw [h_g_bound]; exact hq₀.trans h_t_le_sq
      discriminant_n_bound := h_gap_strict ▸ h_integrally_closed
      card_le := by rw [z_minus_two_bound]; exact existence_of_idempotent_with_structure
      tendsto_bound := by
        show (sc.T ^ 20) ^ c₁ ≤ ((G.u : ℕ) : ℝ)
        rw [u_eq_p_pow_e]
        refine le_trans ?_ h_det_unit
        calc (sc.T ^ 20) ^ c₁ ≤ (sc.T ^ 20) ^ (c₁ + aH) := pow_le_pow_right₀ one_le_t_pow_20 (by omega)
          _ = (sc.T ^ 20) ^ (c₁ + aH) * 1 * 1 := by ring
          _ ≤ _ := by gcongr
      cubic_bound_inequality_2 := by
        show 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / ((G.u : ℕ) : ℝ) ≤ g.β⁻¹
        have hu0 : (0 : ℝ) < ((G.u : ℕ) : ℝ) := by exact_mod_cast pow_pos G.q₀.2.pos _
        rw [z_minus_two_bound, div_le_iff₀ hu0, ← div_eq_inv_mul, le_div_iff₀ beta_ne_zero, u_eq_p_pow_e]
        exact h_succ_bound
      exists_good_approximation := by
        intro P hP
        show 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / ((G.has_sesquilinear_decomposition : ℕ) : ℝ) ≤ g.β⁻¹ / 8
        have h_diag : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) (sc.scaled_component_has P hP).2 _
        have h1 : 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n ≤
            ((G.has_sesquilinear_decomposition : ℕ) : ℝ) := by
          refine le_trans ?_ bound_expression_2
          calc 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n
              = 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n * 1 := by ring
            _ ≤ _ := by gcongr
        have h_log_height_nonneg_2 : (0 : ℝ) < ((G.has_sesquilinear_decomposition : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.has_sesquilinear_decomposition)
        rw [z_minus_two_bound, div_le_iff₀ h_log_height_nonneg_2]
        have h2 : 4 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n =
            g.β⁻¹ / 8 * (32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n) := by
          field_simp
          ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      cubic_bound_inequality_3 := by
        show sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ ≤ ((G.has_sesquilinear_decomposition : ℕ) : ℝ)
        refine le_trans ?_ bound_expression_2
        calc sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ = 1 * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ := by ring
          _ ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h32 h_pos_6) (pow_le_pow_right₀ h_beta_t_pow_bound (by omega))
              (by positivity) (by positivity)
      size_le := by
        show ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.has_sesquilinear_decomposition : ℕ) : ℝ) ≤
          sc.T ^ 20
        exact field_bound_chains.log_product_bound_by_T_power G h_sc_lower_bound (by rw [z_minus_two_bound]; exact hRT) (by positivity) h_gm_le_nu
          (by exact_mod_cast sesquilinear_le_b0) nonvanishing_log_representation
      e_positive := by positivity
      share := by rw [z_minus_two_bound]; exact decomposition_with_structured_data
      cubic_bound_7 := by rw [z_minus_two_bound]; exact aux_decomposition
      g0_lower_bound := one_le_pow₀ h_one_le_beta
      log_ratio_bound := h_decomp_prop
      cubic_bound_2 := by rw [z_minus_two_bound]; exact le_max_of_le_right h_struct
      cubic_bound_5 := by rw [z_minus_two_bound]; exact h_decomp_component
      h_cubic_bound_4 := by rw [z_minus_two_bound]; exact le_max_of_le_right h_property_8 }
  have h_inv_pow_le : (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * centralizing_element))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by omega))
  have h_log_height_bound_11 : (g.β * sc.T ^ a) ^ (cH + 1) ≤ max sc.G ((g.β * sc.T) ^ indicator_vec) :=
    le_max_of_le_right (h_map_eq.trans (pow_le_pow_right₀ beta_in_t (by omega)))
  have apply_extension : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ g.β⁻¹ * ((G.M 0 : ℕ) : ℝ) := by
    have h1 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * g.β ≤ ((G.M 0 : ℕ) : ℝ) := by
      have hB : ((G.B₀ : ℕ) : ℝ) ≤ ((G.M 0 : ℕ) : ℝ) := by exact_mod_cast b_le_m_k 0
      refine le_trans ?_ (bound_expression_2.trans (sesquilinear_le_b0.trans hB))
      have hR' : (10 : ℝ) ≤ 32 * ((R : ℝ) + 1) := by linarith
      calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * g.β
          = 10 * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * 1 := by ring
        _ ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) := by
          gcongr
    rw [← div_eq_inv_mul, le_div_iff₀ beta_ne_zero]
    exact h1
  have hJ' : ∀ τ' : L ≃ₐ[ℚ] L, ∃ J' : w.field_sieve_data sc' τ' (G.M 0) (matrix_inverse_data.S R τ').iterative_join, J'.Y = (to_real_block_matrix G.n 0 τ').Y := by
    intro τ'
    obtain ⟨J₁, hJ₁⟩ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w (sc' := sc')
      (Classical.choice (left_kernel_of_one_minus_eps (G.M 0) τ' G.n (hMk 0).1 (hMk 0).2)) rfl rfl rfl rfl h_t_le_sq h_inv_pow_le h_log_height_bound_11 le_rfl apply_extension
    obtain ⟨J₂, h_compat_3⟩ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.replace_function_preserves_Y w J₁ (by rw [h_gap_strict])
    exact ⟨J₂, h_compat_3.trans hJ₁⟩
  choose J' j_prime_exists using hJ'
  have hN2 : (G.N : ℝ) ≤ 2 * sc.T ^ 8 := by
    rw [g_le_n]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)
    have z_sub_x_ne_zero : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ analytic_approx_3
    linarith
  refine ⟨sc', G, h_gap_strict, (g.β * sc.T ^ a) ^ (cH + 1), (sc.T ^ a)⁻¹, (sc.T ^ a)⁻¹, 100 * (sc.T ^ a)⁻¹ * sc.T, extended_configuration_data, to_real_block_matrix,
    h_main_hypothesis_4, h_g_bound, h_gm_le_nu, ?_, ?_, rfl, by rw [g_le_n]; exact Nat.le_ceil _, hN2, t_pow_le_truncation 20 (by omega), h_structured_data,
    by positivity, by rw [z_minus_two_bound]; exact h_decomposition_prop, h_structured_data_2, inv_anti₀ (by positivity) (t_pow_le_truncation 40 (by omega)),
    rfl, rfl, rfl, rfl, h_t_le_sq, hee, le_max_left _ _, term_kzinvj, apply_extension, ?_, ?_, ⟨J', j_prime_exists⟩⟩
  · show (Fintype.card w.D : ℝ) * (((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ)) ≤ g.β⁻¹ / 4 * ((N₀ * u : ℕ) : ℝ)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← div_eq_inv_mul, le_div_iff₀ beta_ne_zero]
    linarith only [h_min_gap]
  · refine ⟨((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)), by positivity, ?_, ?_⟩
    · have h_deformation : Ideal.span {G.restrict_last_coords, (G.S : 𝓞 L)} = Ideal.span {∑ k ∈ Finset.range R,
            (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k R, π j,
          (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ R} := by
        simp only [field_data_structure_field_valuation_galois.restrict_last_coords, field_data_structure_field_valuation_galois.partial_product_primes, field_data_structure_field_valuation_galois.s, field_data_structure_field_valuation_galois.S, h_g_bound, const_fn_bound, h_gap_strict, h_group_cond, Nat.cast_pow, ← pow_mul]
      have hA : (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ))) ^ Fintype.card w.D =
          ((p₀.1.P : ℕ) : ℝ) ^ R := by
        rw [← Real.rpow_natCast _ (Fintype.card w.D), ← Real.rpow_mul (by positivity),
          div_mul_cancel₀ _ (lt_of_lt_of_le one_pos moller_column_decomposition).ne', Real.rpow_natCast]
      rw [h_deformation, hA]
      exact_mod_cast find_spec_triple e he1
    · have h_final_bound : w.supported_by_K_only ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ (by linarith) c_lt_length 2
      have h_power_ineq_3 : 4 * sc.T ^ 50 ≤ sc.T ^ c := by
        calc 4 * sc.T ^ 50 ≤ sc.T * sc.T ^ 50 := by gcongr; linarith
          _ = sc.T ^ 51 := by ring
          _ ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx_3 (by omega)
      have valuation_bound_submodule_2 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
      calc (G.N : ℝ) * w.supported_by_K_only ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ * sc.T ^ 40
          ≤ (2 * sc.T ^ 8) * sc.T ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ *
            sc.T ^ 40 := by gcongr
        _ = (4 * sc.T ^ 50) * (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀) / 2 := by ring
        _ ≤ sc.T ^ c * (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀) / 2 := by gcongr
        _ = sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ / 2 := by ring
        _ ≤ (u : ℝ) * N₀ / 2 := by gcongr
        _ = ((N₀ * u : ℕ) : ℝ) / 2 := by push_cast; ring
        _ ≤ ((G.M 0 : ℕ) : ℝ) := by linarith only [h_nu_le_twogm]
  · intro r k τ' X hX
    exact main_construction_data_additive_combinatorics_sieve.field_sieve_data.ball_bounds w (Classical.choice (left_kernel_of_one_minus_eps (G.modulus_exponent_shifted k) τ' r (h_cast_left k).1 (h_cast_left k).2)) hX
  · intro Γ Z one_point_weighted_sum_probabilistic_independence_bounds hH r k τ' X hX
    rw [hermitian_trace_form_symmetric]
    exact main_construction_data_additive_combinatorics_sieve.field_sieve_data.lower_bound_y_x_z w (Classical.choice (left_kernel_of_one_minus_eps (G.M k) τ' r (hMk k).1 (hMk k).2)) c_lt_length hX one_point_weighted_sum_probabilistic_independence_bounds hH

end additive_combinatorics_sieve.Field.field_galois_approximation
