module

public import Proofs.lattice_error_bounds
public import Proofs.siegel_lemma_conditions
public import Proofs.primitive_element_galois
public import Proofs.binomial_involution_bounds
public import Proofs.probability_polynomial_bound
public import Proofs.tau_halving_truncation
public import Proofs.large_parameter_constraints
public import Proofs.special_config_existence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def choose_gal_lift (A x : ℝ) : ℕ := ⌈(2 * A + 7) * Real.logb 2 x⌉₊ + 10

def log_max_bound_function (w₀ : main_construction_data_additive_combinatorics_sieve L) (ϖ : 𝓞 L) : ℝ := 100 * Real.log (max (choose_generator_element w₀ ϖ) 4) + 1

theorem large_parameter_existence.predicate_monotone_decreasing_c {c c' : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h : ℝ} (hs : mirror_pair_structure c B x sc h) (hx : 1 ≤ x)
    (hc : c' ≤ c) : mirror_pair_structure c' B x sc h := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans hs.t_pow_le_h
  have h_mem_t : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := analytic_approx.trans sc.t_upper_bound
  have h_continuous_3 : sc.T ^ c' ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx hc
  have h_pow_le_pow_33 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_mem_t hc
  have hinv : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) h_continuous_3
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.sc_T_lower_bound, hs.n_eq, hs.linear_log_cubic_bound.trans hinv, hs.h_inv_le_tau, hs.t_bound,
    h_continuous_3.trans hs.t_pow_le_h, h_pow_le_pow_33.trans hs.lower_endpoint_bound, h_pow_le_pow_33.trans hs.scale_bound, hs.lo_is_nat_floor, fun P hP => ?_, hs.Y_sandwich_bound,
    hs.log_y_bound_4, h_pow_le_pow_33.trans hs.threshold_bound_5, (pow_le_pow_right₀ wronskian_valuation_bounds_2 hc).trans hs.sieve_bound_2⟩
  exact ⟨(hs.thin P hP).1, (hs.thin P hP).2.trans
    (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem large_parameter_existence.predicate_decompose_sieve {c box_theta_transform : ℕ} {B x : ℝ} {sc : sieve_parameter_context} {h : ℝ} (hs : mirror_pair_structure c B x sc h) (hx : 1 ≤ x)
    (hc : 20 * (box_theta_transform + 2) ≤ c) : ∃ sc' : sieve_parameter_context, sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.T = sc.T ∧
      sc'.e = (sc.T ^ (box_theta_transform + 1))⁻¹ ∧ sc'.τ = sc.τ ∧ sc'.G = sc.G ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧
      mirror_pair_structure box_theta_transform B x sc' h := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := analytic_approx.trans sc.t_upper_bound
  have h0 : 0 < (sc.T ^ (box_theta_transform + 1))⁻¹ := by positivity
  have h1 : (sc.T ^ (box_theta_transform + 1))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ valuation_subring_integral (le_self_pow₀ analytic_approx (Nat.succ_ne_zero _))
  have hee : sc.e ≤ (sc.T ^ (box_theta_transform + 1))⁻¹ :=
    hs.linear_log_cubic_bound.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega)))
  have h2 : sc.τ ≤ ((sc.T ^ (box_theta_transform + 1))⁻¹ / sc.T) ^ 4 :=
    sc.tau_le_bound_2.trans (pow_le_pow_left₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) (div_le_div_of_nonneg_right hee valuation_subring_integral.le) 4)
  have h3 : (sc.G / (sc.T ^ (box_theta_transform + 1))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc (sc.G * sc.T ^ (box_theta_transform + 1)) ^ 20 ≤ (sc.G * sc.G ^ (box_theta_transform + 1)) ^ 20 := by
          gcongr; exact sc.t_upper_bound
      _ = sc.G ^ (20 * (box_theta_transform + 2)) := by rw [← pow_succ', ← pow_mul]; ring_nf
      _ ≤ sc.G ^ c := pow_le_pow_right₀ wronskian_valuation_bounds_2 hc
      _ ≤ sc.ω.Λ := hs.sieve_bound_2
  refine ⟨sc.update_scale_record _ h0 h1 h2 h3, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    (large_parameter_existence.predicate_monotone_decreasing_c hs hx (by omega)).update_scale_record _ h0 h1 h2 h3 ?_⟩
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (Nat.le_succ _))

theorem large_parameter_existence.choose_generator_element_nonneg (w₀ : main_construction_data_additive_combinatorics_sieve L) (ϖ : 𝓞 L) : 0 ≤ choose_generator_element w₀ ϖ := by
  unfold choose_generator_element
  split_ifs with hϖ
  · exact (Classical.choose_spec (base_main_existence w₀ hϖ.1 hϖ.2)).1.le
  · exact le_rfl

open Classical in
set_option maxHeartbeats 800000 in
theorem main_sieve_theorem_sieve_cone_convolution_main_constructions (w₀ : main_construction_data_additive_combinatorics_sieve L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ)
    (extended_node_to_base : ∀ (τ : L ≃ₐ[ℚ] L) (v : ℤ), 1 ≤ v → v ≤ 3 → τ • ϖ ≠ (v : 𝓞 L)) {β₀ : ℝ} (hβ₀ : 0 < β₀)
    (h_weakly_holomorphic : β₀ ≤ 1 / 100) :
    ∀ A a aQ h_ring_hom_approx : ℝ, 0 ≤ A → ∃ c₀ : ℝ, h_ring_hom_approx ≤ c₀ ∧ 0 < c₀ ∧ ∀ box_theta_transform : ℕ, ∃ c : ℕ, box_theta_transform ≤ c ∧ ∀ B : ℝ, ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-(2 * A + 8)) → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    (∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η n (f t)) →
    ∀ w : main_construction_data_additive_combinatorics_sieve L, w.tomasking_structure = w₀.tomasking_structure → ∀ (sc : sieve_parameter_context) (h : ℝ), galois_siegel_lemma_conditions w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∃ (G m ν : ℝ) (sc' : sieve_parameter_context) (_ : NeZero (q_ceil_m_squared q (choose_gal_lift A x) (x ^ c₀) m)),
      valuation_compatibility_state_machine_expansion w sc h n N M f β₀ η q (choose_gal_lift A x) (x ^ c₀) G w₀ ϖ m ∧ h ^ 2 * x ^ (100 * c₀) ≤ G ∧
      (x ^ c₀) ^ 50 ≤ h ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ x ^ c₀ ≤ sc'.T ∧ sc'.e ≤ (x ^ c₀)⁻¹ ^ 14 ∧ sc'.τ ≤ delta_i (x ^ c₀) ∧
      mirror_pair_structure box_theta_transform B x sc' h ∧
      x ^ 2 ≤ Real.log (q_ceil_m_squared q (choose_gal_lift A x) (x ^ c₀) m) ∧ Real.log (q_ceil_m_squared q (choose_gal_lift A x) (x ^ c₀) m) ≤ x ^ 3 ∧
      Real.log (q_ceil_m_squared q (choose_gal_lift A x) (x ^ c₀) m) ≤ Real.log q + log_max_bound_function w₀ ϖ * n + Real.log x ^ 3 ∧
      Nonempty (∀ α : Fin N × Fin n × Fin M, w.omega_is_good.field_sieve_data sc' (q_ceil_m_squared q (choose_gal_lift A x) (x ^ c₀) m)
        (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f α.1 k - α.2.1) h η)) ∧
      x ^ aQ ≤ (x ^ c₀) ^ 7 ∧ 0 ≤ ν ∧ ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 ∧ sc.n = ⌈x⌉₊ ∧
      ∀ P ∈ sc.ω.S, ∀ (s : ZMod ((P : ℕ) ^ sc.n))
        (E : ((Fin N × Fin n × Fin M) × Fin (eval_S n + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sc.n)),
        uniform_random_variable (fun o i => E i o) →
          norm_from_origin (construct_modular_element w P sc.n (fun β i => prime_scaled_bound N n M • quaternion_lie_algebra_lift (n := n) f h η (eval_S n) β i) (fun _ => s) E) ≤ ν := by
  intro A a aQ h_ring_hom_approx hA
  have h_span_ideal : 0 ≤ choose_generator_element w₀ ϖ := large_parameter_existence.choose_generator_element_nonneg w₀ ϖ
  obtain ⟨c₀, h_main_sieve, hc₀, hc⟩ := large_parameter_existence.support_element_bounds A a aQ h_ring_hom_approx (max (choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ) (choose_generator_element w₀ ϖ))
    (choose_generator_element w₀ ϖ) (Fintype.card (L ≃ₐ[ℚ] L)) (Fintype.card w₀.D) hA h_span_ideal
  refine ⟨c₀, h_main_sieve, hc₀, fun box_theta_transform => ?_⟩
  obtain ⟨vec_to_int, left_kernel_of_one_minus_eps⟩ := large_parameter_existence.existence_of_special_configuration_large_parameter_existence
  obtain ⟨c, mat_vec_eq_delta, h_extra_6, h_nu_eval, transform_bound, h_c_ge_1000, hx⟩ := hc box_theta_transform vec_to_int
  refine ⟨c, mat_vec_eq_delta, fun B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hx B
  refine ⟨x₁, fun x hxx η eta_le_one h_lift_solution n hn1 hnx N M f hN hM h_one_le_product_2 h_ball_bound_2 w hw sc h hs q _ integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one => ?_⟩
  have K : large_parameter_existence.large_parameter_constraints A a aQ c₀ c box_theta_transform vec_to_int B (max (choose_special_element_sieve_cone_convolution_main_constructions w₀ ϖ) (choose_generator_element w₀ ϖ)) (choose_generator_element w₀ ϖ)
      (Fintype.card (L ≃ₐ[ℚ] L)) (Fintype.card w₀.D) (choose_gal_lift A x) x := hx₁ x hxx
  have hx2 : (2 : ℝ) ≤ x := K.two
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have rank_subset_le : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hc1 : 1 ≤ c := by omega
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_continuous_3 : sc.T ≤ sc.T ^ c := le_self_pow₀ analytic_approx (by omega)
  have x_le_sc_t : x ^ c ≤ sc.T := hs.sc_T_lower_bound
  have h_prod_ne_zero : x ≤ sc.T := (le_self_pow₀ hx1 (by omega)).trans x_le_sc_t
  have h_mem_t : sc.T ^ c ≤ h := hs.t_pow_le_h
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans h_mem_t
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) < h := by linarith
  have one_le_ht : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have h_pow_le_pow_33 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ one_le_ht (by omega)
  have hlo : (h * sc.T) ^ c ≤ sc.lo := hs.lower_endpoint_bound
  have h_t_upper_bound : sc.T ≤ h * sc.T := le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.gaussian_sum_one_dim_bound]; exact one_ne_zero)
  have hY : (h * sc.T) ^ c ≤ sc.Y := hlo.trans ((sc.scaled_component_has P₀ hP₀).1.trans (sc.scaled_component_has P₀ hP₀).2)
  have log_height_nonneg : 0 < sc.Y := by linarith
  have h_extra_bound_2 : Real.log sc.Y ≤ B * Real.log x := hs.log_y_bound_4
  have h_log_bound_51 : Real.log (h * sc.T) ≤ B * Real.log x :=
    calc Real.log (h * sc.T) ≤ Real.log ((h * sc.T) ^ c) := Real.log_le_log (by positivity) h_pow_le_pow_33
      _ ≤ Real.log sc.Y := Real.log_le_log (by positivity) hY
      _ ≤ _ := h_extra_bound_2
  have h_lmul_eq_comp := Real.log_mul height_bound_with_discriminant_height_and_lattice_definitions.ne' valuation_subring_integral.ne'
  have h_lt_ne_zero := Real.log_nonneg analytic_approx
  have h_log_bound_12 := Real.log_nonneg norm_le_one_2
  have hlh : Real.log h ≤ B * Real.log x := by linarith
  have h_u_exists : Real.log sc.T ≤ B * Real.log x := by linarith
  have h_lo_le_p : ∀ P ∈ sc.ω.S, sc.lo < ((P : ℕ) : ℝ) := fun P hP => by
    rw [hs.lo_is_nat_floor]; exact_mod_cast (hs.thin P hP).1
  have h_diag : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ≤ sc.Y := fun P hP => (sc.scaled_component_has P hP).2
  have hPx : ∀ P ∈ sc.ω.S, x < ((P : ℕ) : ℝ) := fun P hP => by
    linarith [h_lo_le_p P hP, h_pow_le_pow_33, hlo, h_t_upper_bound]
  have n_le_x_2 : (sc.n : ℝ) ≤ x + 1 := by rw [hs.n_eq]; exact (Nat.ceil_lt_add_one hx0.le).le
  have pow_frac_le_self : x ^ (0.9 : ℝ) ≤ x := by linarith [K.h_growth_bound_3, Real.rpow_nonneg hx0.le (0.9 : ℝ)]
  have h_property : n ≤ sc.n := by
    rw [hs.n_eq]; exact_mod_cast (hnx.trans pow_frac_le_self).trans (Nat.le_ceil x)
  have h_cc_nonzero : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) eta_le_one
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hS1 : (1 : ℝ) ≤ x ^ c₀ := Real.one_le_rpow hx1 hc₀.le
  have h_abs_val_bound : ∀ k : ℕ, (k : ℝ) * c₀ ≤ c → (x ^ c₀) ^ k ≤ sc.T := fun k hk => by
    rw [← Real.rpow_mul_natCast hx0.le]
    calc x ^ (c₀ * k) ≤ x ^ (c : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x ^ c := Real.rpow_natCast x c
      _ ≤ sc.T := x_le_sc_t
  have hST : x ^ c₀ ≤ sc.T := by
    simpa using h_abs_val_bound 1 (by push_cast; linarith)
  have h_s_le_pow4 : (x ^ c₀) ^ 14 ≤ sc.T := h_abs_val_bound 14 (by push_cast; linarith)
  have s_pow_20_pos : (x ^ c₀) ^ 20 ≤ sc.T := h_abs_val_bound 20 (by push_cast; linarith)
  have one_le_val : (x ^ c₀) ^ 50 ≤ h := (h_abs_val_bound 50 (by push_cast; linarith)).trans (h_continuous_3.trans h_mem_t)
  have he1 : sc.e ≤ sc.T⁻¹ := hs.linear_log_cubic_bound.trans (inv_anti₀ valuation_subring_integral h_continuous_3)
  have w_height_gap : sc.e ≤ (x ^ c₀)⁻¹ ^ 14 := by
    rw [inv_pow]; exact he1.trans (inv_anti₀ (by positivity) h_s_le_pow4)
  have h_tau_le_galois : sc.τ ≤ delta_i (x ^ c₀) := by
    show sc.τ ≤ (x ^ c₀)⁻¹ ^ 20
    have h_ratio_nonneg_3 : 0 ≤ sc.e / sc.T := div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le
    have e_over_t_le_one : sc.e / sc.T ≤ 1 := by
      rw [div_le_one valuation_subring_integral]; linarith [sc.linear_log_cubic_bound, div_le_one_of_le₀ analytic_approx valuation_subring_integral.le, one_div sc.T]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_le_bound_2
      _ ≤ sc.e / sc.T := pow_le_of_le_one h_ratio_nonneg_3 e_over_t_le_one (by norm_num)
      _ ≤ sc.e := div_le_self sc.chain_edge_lengths_positive.le analytic_approx
      _ ≤ (x ^ c₀)⁻¹ ^ 20 := by rw [inv_pow]; exact he1.trans (inv_anti₀ (by positivity) s_pow_20_pos)
  have one_le_rpow_2 : (1 : ℝ) ≤ x ^ (100 * c₀) := Real.one_le_rpow hx1 (by linarith)
  have h_shifted_eval : h ≤ h ^ 2 := by nlinarith
  have h_log_height_4 : (x ^ c₀) ^ 50 ≤ h ^ 2 * x ^ (100 * c₀) :=
    one_le_val.trans (h_shifted_eval.trans (le_mul_of_one_le_right (by positivity) one_le_rpow_2))
  have h_log_nonneg_57 : Real.log (h ^ 2 * x ^ (100 * c₀)) ≤ x ^ c₀ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hx0]
    have := K.h_log_bound_141 _ hlh; push_cast; linarith
  have h_pow_le_17 : (h ^ 2 * x ^ (100 * c₀)) ^ 1000 ≤ sc.ω.Λ := by
    set k := ⌈100 * c₀⌉₊ with hk
    have hxk : x ^ (100 * c₀) ≤ sc.T ^ k :=
      calc x ^ (100 * c₀) ≤ x ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil _)
        _ = x ^ k := Real.rpow_natCast x k
        _ ≤ sc.T ^ k := pow_le_pow_left₀ hx0.le h_prod_ne_zero k
    have h_g_le_k : h ^ 2 * x ^ (100 * c₀) ≤ (h * sc.T) ^ (k + 2) := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_right₀ norm_le_one_2 (by omega))
        (hxk.trans (pow_le_pow_right₀ analytic_approx (by omega))) (by positivity) (by positivity)
    calc (h ^ 2 * x ^ (100 * c₀)) ^ 1000 ≤ ((h * sc.T) ^ (k + 2)) ^ 1000 :=
          pow_le_pow_left₀ (by positivity) h_g_le_k 1000
      _ = (h * sc.T) ^ (1000 * (k + 2)) := by rw [← pow_mul, Nat.mul_comm (k + 2) 1000]
      _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ one_le_ht h_c_ge_1000
      _ ≤ sc.ω.Λ := hs.scale_bound
  have c_lt_length : w.supported_by_K_only ≤ sc.T := by
    by_cases supported_by_k_3 : w.supported_by_K_only ≤ 1
    · linarith
    · push_neg at supported_by_k_3
      have := Real.log_le_sub_one_of_pos hx0
      linarith [le_self_pow₀ supported_by_k_3.le (by norm_num : (10 : ℕ) ≠ 0), hs.bound_le_S]
  have h_frac_simplify : h / (prime_scaled_bound N n M : ℝ) ≤ h ^ 2 * x ^ (100 * c₀) := by
    have hK0 : (0 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := Nat.cast_nonneg _
    have ha : (prime_scaled_bound N n M : ℝ) = ((N * n * M : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.coe_toNNReal _ (Real.rpow_nonneg hK0 _)
    rw [ha, Real.rpow_neg hK0, div_inv_eq_mul, ← Real.sqrt_eq_rpow]
    calc h * Real.sqrt ((N * n * M : ℕ) : ℝ) ≤ h * x ^ (100 * c₀) :=
          mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt h_one_le_product_2).trans K.sqrt_bound_4) height_bound_with_discriminant_height_and_lattice_definitions.le
      _ ≤ h ^ 2 * x ^ (100 * c₀) := mul_le_mul_of_nonneg_right h_shifted_eval (by positivity)
  set m : ℝ := max (choose_generator_element w₀ ϖ) 4 ^ (50 * n) * (x ^ c₀) ^ 30 with hm
  have h4 : (0 : ℝ) < max (choose_generator_element w₀ ϖ) 4 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hm0 : 0 < m := mul_pos (pow_pos h4 _) (by positivity)
  have h_ceil_pos : 0 < ⌈(x ^ c₀) ^ 20⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have ceil_pos_2 : 0 < ⌈m⌉₊ := Nat.ceil_pos.mpr hm0
  haveI nonvanishing_period : NeZero (q_ceil_m_squared q (choose_gal_lift A x) (x ^ c₀) m) :=
    ⟨by unfold q_ceil_m_squared q_times_ceil_pow; exact Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne q)
      (pow_ne_zero _ h_ceil_pos.ne')) ceil_pos_2.ne') ceil_pos_2.ne'⟩
  have ceil_pow_pos_2 : (0 : ℝ) < (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) := by exact_mod_cast h_ceil_pos
  have h_ceil_pos_3 : (0 : ℝ) < (⌈m⌉₊ : ℝ) := by exact_mod_cast ceil_pos_2
  have hq3 : Real.log (q_ceil_m_squared q (choose_gal_lift A x) (x ^ c₀) m : ℝ) = Real.log q +
      (2 * (choose_gal_lift A x : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) + 2 * Real.log (⌈m⌉₊ : ℝ)) := by
    unfold q_ceil_m_squared q_times_ceil_pow
    push_cast
    rw [Real.log_mul (by positivity) h_ceil_pos_3.ne', Real.log_mul (by positivity) h_ceil_pos_3.ne',
      Real.log_mul zero_character_bounded_denominator.ne' (by positivity), Real.log_pow]
    push_cast; ring
  have h_d0_property : 0 ≤ 2 * (choose_gal_lift A x : ℝ) * Real.log (⌈(x ^ c₀) ^ 20⌉₊ : ℝ) + 2 * Real.log (⌈m⌉₊ : ℝ) := by
    have := Real.log_natCast_nonneg ⌈(x ^ c₀) ^ 20⌉₊
    have := Real.log_natCast_nonneg ⌈m⌉₊
    positivity
  have infimum_related_value := K.mod n hn1 hnx (Real.log q) norm_inv_two_rat_le_one
  have log_ceil_le_cubed : Real.log (q_ceil_m_squared q (choose_gal_lift A x) (x ^ c₀) m : ℝ) ≤ x ^ 3 := by rw [hq3]; exact infimum_related_value.1
  have h_q_ceil_pos : (0 : ℝ) < (q_ceil_m_squared q (choose_gal_lift A x) (x ^ c₀) m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_log_le_8 : Real.log q ≤ Real.log (q_ceil_m_squared q (choose_gal_lift A x) (x ^ c₀) m : ℝ) := by rw [hq3]; linarith
  obtain ⟨sc', h_omega_ge_half, hn', hT', coroot_commutes_with_other_e, hτ', hG', h_log_ratio, hY', h_s_q_le_eta⟩ :=
    large_parameter_existence.predicate_decompose_sieve hs.tomirror_pair_structure hx1 h_nu_eval
  have bound_second : ((ceil_beta_over_eta β₀ η : ℤ) : ℝ) ≤ sc.T := by
    unfold ceil_beta_over_eta
    have v_eta_prime : 1 / η ≤ x ^ a := by
      have := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hx0 _) eta_le_one
      rw [Real.rpow_neg hx0.le, one_div (x ^ a)⁻¹, inv_inv] at this; exact this
    have h_div_le_one : β₀ / η ≤ 1 / η := div_le_div_of_nonneg_right (by linarith) h_cc_nonzero.le
    have := Int.ceil_lt_add_one (β₀ / η)
    have := K.pairing_map
    linarith
  have frobenius_power_eq : sc.Y ^ sc.n * (h * sc.T ^ (box_theta_transform + 1)) ^ vec_to_int ≤ (q_ceil_m_squared q (choose_gal_lift A x) (x ^ c₀) m : ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) h_q_ceil_pos, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul height_bound_with_discriminant_height_and_lattice_definitions.ne' (by positivity), Real.log_pow]
    have := K.construct_sieve_object _ _ _ h_extra_bound_2 hlh h_u_exists sc.n n_le_x_2
    push_cast
    linarith
  have h_approx_3 : (q_ceil_m_squared q (choose_gal_lift A x) (x ^ c₀) m : ℝ) ≤ Real.exp sc.T := by
    calc (q_ceil_m_squared q (choose_gal_lift A x) (x ^ c₀) m : ℝ) = Real.exp (Real.log (q_ceil_m_squared q (choose_gal_lift A x) (x ^ c₀) m : ℝ)) :=
          (Real.exp_log h_q_ceil_pos).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.mpr (by linarith [K.n0_times_c0_cubed_bound])
  have h_move_eq_2 := left_kernel_of_one_minus_eps (M := M) box_theta_transform c h_extra_6 h_nu_eval w.omega_is_good hs.tomirror_pair_structure h_omega_ge_half hn' hT' coroot_commutes_with_other_e hτ' hG' h_log_ratio hY' f hβ₀ h_weakly_holomorphic h_cc_nonzero
    (h_lift_solution.trans K.power_decay_bound) bound_second h_ball_bound_2 h_property (q_ceil_m_squared q (choose_gal_lift A x) (x ^ c₀) m) frobenius_power_eq h_approx_3
  have intro_hypothesis_6 : parameter_conditions sc.ω sc.n n f β₀ h η :=
    ⟨height_bound_with_discriminant_height_and_lattice_definitions, h_cc_nonzero, sc.n_at_least_one, h_property, h_ball_bound_2, h_weakly_holomorphic, norm_le_one_2, fun P hP => by
      linarith [h_lo_le_p P hP, h_pow_le_pow_33, hlo, h_t_upper_bound, h_sc_lower_bound, mul_le_mul_of_nonneg_left h_sc_lower_bound height_bound_with_discriminant_height_and_lattice_definitions.le]⟩
  have hD : Fintype.card w.tomasking_structure.D = Fintype.card w₀.tomasking_structure.D := by rw [hw]
  refine ⟨h ^ 2 * x ^ (100 * c₀), m, Real.sqrt (2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4), sc', nonvanishing_period,
    ?_, le_rfl, one_le_val, h_omega_ge_half, hn', hT' ▸ hST, ?_, hτ' ▸ h_tau_le_galois, h_s_q_le_eta,
    integral_valued_implies_bounded_denominator.trans h_log_le_8, log_ceil_le_cubed, ?_, h_move_eq_2, K.power_bound_2, Real.sqrt_nonneg _, (Real.sq_sqrt (by positivity)).le,
    hs.n_eq, fun P hP s E hE => (le_abs_self _).trans
      (Real.abs_le_sqrt (squared_sum_bound_mod_p w sc f β₀ h η intro_hypothesis_6 hN hM P hP s E hE))⟩
  · exact
      { host := hw
        reg := ⟨⟨K.S_at_least_100_step_instance_bounds, h_log_height_4, h_log_nonneg_57, h_pow_le_17⟩, hs.field_sieve_condition.2.1, hs.bound_le_S.trans K.log_le_pow⟩
        ST := hST
        one_point_determinant_nonzero := w_height_gap
        tau_le_galois := h_tau_le_galois
        supported_by_k_4 := c_lt_length
        shift_join := intro_hypothesis_6
        hS := (pow_le_pow_right₀ hS1 (by norm_num)).trans one_le_val
        hG := h_frac_simplify
        card := K.card n (N * n * M) hn1 hnx (Nat.mul_pos (Nat.mul_pos hN hn1) hM) h_one_le_product_2
        shift_preserves_span_pair := K.shift_preserves_span_pair
        g_ge_ten := Nat.le_add_left _ _
        eta_bound_9 := h_lift_solution.trans K.eta_bound_9
        lambda_at_least_100 := fun P hP => by
          have h_card_bound_8 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
          have h_root_subfield : Real.log ((P : ℕ) : ℝ) ≤ B * Real.log x :=
            (Real.log_le_log (by linarith) (h_diag P hP)).trans h_extra_bound_2
          have := K.lambda_at_least_100 _ h_root_subfield sc.n n_le_x_2
          rw [← Real.log_le_log_iff (by positivity) zero_character_bounded_denominator, Real.log_mul (by positivity) (by positivity),
            Real.log_pow, Real.log_pow, Real.log_rpow hx0]
          push_cast
          linarith
        card_log_bound_4 := fun P hP => by
          show (Fintype.card w.tomasking_structure.D : ℝ) * _ ≤ _
          rw [hD]
          exact (mul_le_mul_of_nonneg_left log_ceil_le_cubed (Nat.cast_nonneg _)).trans K.approximation_implies_eventually_probabilistic_independence_bounds
        h_val_compat_2 := fun P hP => by
          refine ⟨K.low_rank_decomposition_circuit_complexity_encoding_3.trans (hPx P hP).le, ?_⟩
          have scaled_lambda_le : ((50 * n : ℕ) : ℝ) < ((P : ℕ) : ℝ) := by
            push_cast; linarith [hPx P hP, K.h_growth_bound_3, hnx]
          exact_mod_cast scaled_lambda_le
        h_generator_bound := ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_span_ideal (le_max_left _ _) _) (by positivity),
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _) (by positivity)⟩
        gen := hgen
        conj := hconj
        node := extended_node_to_base }
  · rw [coroot_commutes_with_other_e, inv_pow]
    exact inv_anti₀ (by positivity) (h_s_le_pow4.trans (le_self_pow₀ analytic_approx (Nat.succ_ne_zero _)))
  · rw [hq3]; unfold log_max_bound_function; linarith [infimum_related_value.2]

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
