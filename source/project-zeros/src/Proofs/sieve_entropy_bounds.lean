module
public import Proofs.galois_field_decomposition
public import Proofs.field_isometry_condition
public import Proofs.galois_separation_bounds
public import Proofs.crt_measure_norm_bounds
public import Proofs.galois_approximation_bound
public import Proofs.sieve_inequality_galois
public import Proofs.mutual_info_bound
public import Proofs.field_sieve_approximation_3
public import Proofs.weighted_indicator_integral
public import Proofs.entropy_distance_bounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

private theorem field_galois_negation_identity {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L)
    (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L) {q q' : ℕ} (U : product_finite_type → vec_mod_q w.D q) (Y : product_finite_type → vec_mod_q w.D q') (π : 𝓞 L) :
    w.elementary_row_map approximation_step_frobenius_approximation_convergence U (fun o => -(π * w.twisted_module_map approximation_step_frobenius_approximation_convergence Y o)) =
      fun ω => U ω - basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) q (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (Y ω)) := by
  funext ω j
  simp [add_basis_repr_to_zmod, basis_repr_to_zmod, sub_eq_add_neg]

private theorem Y_at_least_one_additive_combinatorics_sieve (sc : sieve_parameter_context) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
  linarith [(sc.scaled_component_has P hP).2]

private theorem T_leq_beta_T {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} (hR : main_hypothesis_bundle_main_sieve_estimate c sc g) : sc.T ≤ g.β * sc.T := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have hβ : 1 ≤ g.β := (one_le_pow₀ analytic_approx).trans hR.2.2.2.1
  nlinarith

private theorem monotone_exponent_bound_additive_combinatorics_sieve {c c' : ℕ} (hcc : c ≤ c') {sc : sieve_parameter_context} {g : Parameters} (hR : main_hypothesis_bundle_main_sieve_estimate c' sc g) {q0 : ℝ}
    (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ q0) : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q0 := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have beta_in_t : 1 ≤ g.β * sc.T := analytic_approx.trans (T_leq_beta_T hR)
  have hY : 0 ≤ sc.Y ^ sc.n := pow_nonneg (zero_le_one.trans (Y_at_least_one_additive_combinatorics_sieve sc)) _
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta_in_t hcc) hY).trans hq

private theorem monotone_in_first_arg_additive_combinatorics_sieve {x y T : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) (hT : 0 ≤ T) :
    entropy_growth_bound x T ≤ entropy_growth_bound y T := by
  unfold entropy_growth_bound
  apply Real.sqrt_le_sqrt
  have hb : Real.binEntropy x ≤ Real.binEntropy y :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hx, by norm_num; linarith⟩ ⟨hx.trans hxy, by norm_num; linarith⟩ hxy
  have := mul_le_mul_of_nonneg_right hxy hT
  linarith

private theorem bin_entropy_leq_sqrt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.binEntropy x ≤ 3 * √x := by
  have hb := binomial_entropy_power_bound h0 h1
  have hr : x ^ ((3 : ℝ) / 4) ≤ √x := by
    rw [Real.sqrt_eq_rpow]
    rcases h0.eq_or_lt with h | h
    · subst h; rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge h h1 (by norm_num)
  linarith

private theorem small_tau_bound {T τ : ℝ} (hT : 100 ≤ T) (h0 : 0 ≤ τ) (hτ : τ ≤ 30 * (T ^ 40)⁻¹) :
    entropy_growth_bound τ (2 * T) ≤ 5 * (T ^ 10)⁻¹ := by
  have valuation_subring_integral : 0 < T := by linarith
  set u : ℝ := (T ^ 10)⁻¹ with hu
  have hu0 : 0 < u := by positivity
  have h_growth_bound_6 : (T ^ 40)⁻¹ = u ^ 4 := by rw [hu, inv_pow, ← pow_mul]
  rw [h_growth_bound_6] at hτ
  have t_plus_s1_ne : 100 ≤ T ^ 10 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hu1 : u ≤ 1 / 100 := by
    rw [hu]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hu_basis : u ^ 2 * T ≤ 1 / 60 := by
    have u_pow_pos : u ^ 2 * T = (T ^ 19)⁻¹ := by
      rw [hu]; field_simp
    rw [u_pow_pos]
    have : (60 : ℝ) ≤ T ^ 19 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num))
    exact inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact this)
  have hτ1 : τ ≤ 1 := by nlinarith [pow_le_pow_left₀ hu0.le hu1 4]
  have hsq : √τ ≤ 6 * u ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc τ ≤ 30 * u ^ 4 := hτ
      _ ≤ (6 * u ^ 2) ^ 2 := by nlinarith [pow_pos hu0 4]
  have h_binomial_expansion : Real.binEntropy τ ≤ 18 * u ^ 2 := by
    have := bin_entropy_leq_sqrt h0 hτ1
    linarith
  have h_linear_map_2 : τ * (2 * T) ≤ u ^ 2 := by
    calc τ * (2 * T) ≤ 30 * u ^ 4 * (2 * T) := mul_le_mul_of_nonneg_right hτ (by linarith)
      _ = u ^ 2 * (60 * (u ^ 2 * T)) := by ring
      _ ≤ u ^ 2 * 1 := by gcongr; linarith
      _ = u ^ 2 := by ring
  unfold entropy_growth_bound
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

private theorem complex_inequality_bound_additive_combinatorics_sieve_3 {T β s₀ k z e Φ F η : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (transition_matrix_existence : 0 ≤ k) (hk : k ≤ T)
    (hz : z ≤ T) (hs0 : 0 ≤ s₀) (hs : s₀ ≤ β * T) (he : e = (T ^ 30)⁻¹) (phi_zero : 0 ≤ Φ)
    (hΦ : Φ ≤ 5 * (T ^ 10)⁻¹) (hF0 : 0 ≤ F) (hF : F ≤ 5 * (T ^ 10)⁻¹) (hη : η = k * β / T ^ 3) :
    k * s₀ * (10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2) + 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) +
        k * (70 * e + 40 * Φ) * (10 * s₀ * √(k * z)) + k * s₀ * (200 * k * e * T) + 3 * T * (k * s₀ * (2 * F)) ≤
      k * β / (2 * T) := by
  have valuation_subring_integral : 0 < T := by linarith
  have analytic_approx : (1 : ℝ) ≤ T := by linarith
  set A : ℝ := (T ^ 10)⁻¹ with hA
  have h_poly_coeff_nonneg : 0 < A := by positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  have h_result_13 : e ≤ A := by
    rw [he, hA]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by norm_num))
  have valuation_descend : A * T ^ 3 ≤ 1e-14 := by
    have h : A * T ^ 3 = (T ^ 7)⁻¹ := by rw [hA]; field_simp
    have h7 : (1e14 : ℝ) ≤ T ^ 7 := by
      calc (1e14 : ℝ) = 100 ^ 7 := by norm_num
        _ ≤ T ^ 7 := pow_le_pow_left₀ (by norm_num) hT 7
    rw [h]
    calc (T ^ 7)⁻¹ ≤ (1e14 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h7
      _ = 1e-14 := by norm_num
  have h_proximity_bound : A * T ^ 4 ≤ 1e-12 := by
    have h : A * T ^ 4 = (T ^ 6)⁻¹ := by rw [hA]; field_simp
    have reduction_coordinate_height_dichotomy : (1e12 : ℝ) ≤ T ^ 6 := by
      calc (1e12 : ℝ) = 100 ^ 6 := by norm_num
        _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) hT 6
    rw [h]
    calc (T ^ 6)⁻¹ ≤ (1e12 : ℝ)⁻¹ := inv_anti₀ (by norm_num) reduction_coordinate_height_dichotomy
      _ = 1e-12 := by norm_num
  have pfaffian_as_determinant_of_submatrix : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left valuation_subring_integral.le]; nlinarith
  have h_k_lt_z : √(k * z) ≤ T := by
    rw [Real.sqrt_le_left valuation_subring_integral.le]
    nlinarith [mul_le_mul_of_nonneg_left hz transition_matrix_existence, mul_le_mul_of_nonneg_right hk valuation_subring_integral.le]
  have beta_in_t : 0 ≤ β * T := by positivity
  have h_nonneg_product_4 : 0 ≤ k * (β * T) := mul_nonneg transition_matrix_existence beta_in_t
  have homomorphism_lift_via_surjection : k * s₀ ≤ k * (β * T) := mul_le_mul_of_nonneg_left hs transition_matrix_existence
  have h_global_lift_zero : 0 ≤ k * s₀ := mul_nonneg transition_matrix_existence hs0
  have h1 : k * s₀ * (10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2) ≤
      k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) := by
    have opaque_X_property_from_group_data : 10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2 ≤ 10000 * T * (6 * A) + 400 * A * T ^ 2 := by
      have a1 : √(2 * T) * (e + Φ) ≤ T * (6 * A) :=
        mul_le_mul pfaffian_as_determinant_of_submatrix (by linarith) (by linarith) valuation_subring_integral.le
      have a2 : e * T ^ 2 ≤ A * T ^ 2 := mul_le_mul_of_nonneg_right h_result_13 (by positivity)
      nlinarith
    have h_analytic_closure : 0 ≤ 10000 * √(2 * T) * (e + Φ) + 400 * e * T ^ 2 := by
      have := Real.sqrt_nonneg (2 * T)
      have : 0 ≤ √(2 * T) * (e + Φ) := mul_nonneg this (by linarith)
      nlinarith [sq_nonneg T]
    calc _ ≤ k * (β * T) * (10000 * T * (6 * A) + 400 * A * T ^ 2) := mul_le_mul homomorphism_lift_via_surjection opaque_X_property_from_group_data h_analytic_closure h_nonneg_product_4
      _ = k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) := by ring
  have h2 : 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) ≤ k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) := by
    have opaque_X_property_from_group_data : k * s₀ * (20 * e + 20 * Φ) ≤ k * (β * T) * (120 * A) :=
      mul_le_mul homomorphism_lift_via_surjection (by linarith) (by linarith) h_nonneg_product_4
    have eta_bound : 3 * T * η = k * β * (3 / T ^ 2) := by rw [hη]; field_simp
    calc 3 * T * (η + k * s₀ * (20 * e + 20 * Φ)) = 3 * T * η + 3 * T * (k * s₀ * (20 * e + 20 * Φ)) := by ring
      _ ≤ k * β * (3 / T ^ 2) + 3 * T * (k * (β * T) * (120 * A)) := by
          rw [eta_bound]; gcongr
      _ = k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) := by ring
  have h3 : k * (70 * e + 40 * Φ) * (10 * s₀ * √(k * z)) ≤ k * β * (2700 * (A * T ^ 2)) := by
    have a1 : k * (70 * e + 40 * Φ) ≤ k * (270 * A) := mul_le_mul_of_nonneg_left (by linarith) transition_matrix_existence
    have a2 : 10 * s₀ * √(k * z) ≤ 10 * (β * T) * T :=
      mul_le_mul (by linarith) h_k_lt_z (Real.sqrt_nonneg _) (by positivity)
    calc _ ≤ k * (270 * A) * (10 * (β * T) * T) :=
          mul_le_mul a1 a2 (by positivity) (by positivity)
      _ = k * β * (2700 * (A * T ^ 2)) := by ring
  have h4 : k * s₀ * (200 * k * e * T) ≤ k * β * (200 * (A * T ^ 3)) := by
    have a1 : 200 * k * e * T ≤ 200 * T * A * T := by
      have := mul_le_mul hk h_result_13 he0 valuation_subring_integral.le
      nlinarith
    calc _ ≤ k * (β * T) * (200 * T * A * T) := mul_le_mul homomorphism_lift_via_surjection a1 (by positivity) h_nonneg_product_4
      _ = k * β * (200 * (A * T ^ 3)) := by ring
  have h5 : 3 * T * (k * s₀ * (2 * F)) ≤ k * β * (30 * (A * T ^ 2)) := by
    have a1 : k * s₀ * (2 * F) ≤ k * (β * T) * (10 * A) := mul_le_mul homomorphism_lift_via_surjection (by linarith) (by linarith) h_nonneg_product_4
    calc _ ≤ 3 * T * (k * (β * T) * (10 * A)) := by gcongr
      _ = k * β * (30 * (A * T ^ 2)) := by ring
  have commutator_in_r : 3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3) ≤ 1 / (2 * T) := by
    rw [le_div_iff₀ (by positivity)]
    have hx : (3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3)) * (2 * T) =
        6 / T + 126180 * (A * T ^ 3) + 1200 * (A * T ^ 4) := by field_simp; ring
    rw [hx]
    have reduction_coordinate_height_dichotomy : 6 / T ≤ 6 / 100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hT
    nlinarith
  have h_k_eq_beta : 0 ≤ k * β := mul_nonneg transition_matrix_existence hβ.le
  calc _ ≤ k * β * (60000 * (A * T ^ 2) + 400 * (A * T ^ 3)) + k * β * (3 / T ^ 2 + 360 * (A * T ^ 2)) +
        k * β * (2700 * (A * T ^ 2)) + k * β * (200 * (A * T ^ 3)) + k * β * (30 * (A * T ^ 2)) := by
        linarith
    _ = k * β * (3 / T ^ 2 + 63090 * (A * T ^ 2) + 600 * (A * T ^ 3)) := by ring
    _ ≤ k * β * (1 / (2 * T)) := mul_le_mul_of_nonneg_left commutator_in_r h_k_eq_beta
    _ = k * β / (2 * T) := by ring

theorem main_existence_theorem_additive_combinatorics_sieve_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : uniform_nonempty_property L)
    (hS : main_separation_property L) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters), w.full_approximation_property_field_sieve_construction c sc g →
    ∀ (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L) (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → CoefficientData g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).morphism_structure (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)] (z : ℝ), (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) → z ≤ sc.T →
    ∀ (J : ∀ α, w.field_sieve_data sc approximation_step_frobenius_approximation_convergence (q α) (S α).iterative_join),
    ∀ (Ω : σ → ℕ), (∀ α, 1 ≤ Ω α) → (∀ α, sc.T ^ c ≤ Ω α) → (∀ α, (Ω α : ℝ) * sc.T ^ c ≤ q α) →
    ∀ (p : place_type_measure_minkowski_constructions L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T → NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (𝔫 : Ideal (𝓞 L)), 𝔫 ≠ ⊥ → 𝔫 ≤ Ideal.span {π} →
      (∀ α, sc.T ^ c * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α) →
    ∀ (s : σ → ℝ) (minkowski_construction : ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) → (∀ α, s α ≤ minkowski_construction) →
      0 ≤ minkowski_construction → minkowski_construction ≤ g.β * sc.T →
    ∀ (theta_value : σ → Type) [∀ α, Fintype (theta_value α)] [∀ α, Nonempty (theta_value α)] [∀ α, DecidableEq (theta_value α)],
      (∀ α, Real.log (Fintype.card (theta_value α)) ≤ z) →
    ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (r : (product_finite_type → Θ) → w.W.M.F),
      Eqv r ∧ (∀ G, uniform_random_variable G → is_nonpositive_on_special_set (r G)) ∧
      ∀ (X : ∀ α, product_finite_type → vec_mod_q w.D (q α)) (Rx : ∀ α, product_finite_type → theta_value α) (G : product_finite_type → Θ),
        uniform_random_variable (shifted_pair (shifted_pair (fun ω α => X α ω) (fun ω α => Rx α ω)) G) →
        ∑ α, ((S α).defect_term (hi α) (s α) (p.1.P : ℕ) - g.β / (2 * sc.T)) ≤
            (w.pair_equiv_fin_mul p).b (w.multi_sieve_apply J X) ((w.pair_equiv_fin_mul p).base_point ((span_of_finset_pairwise Finset.univ fun α =>
              (s α).toNNReal • kernel_quotient_path_construction w.W
                (fun ω => (Ideal.Quotient.mk 𝔫 (w.twisted_module_map approximation_step_frobenius_approximation_convergence (X α) ω), quotient_by_omega (Ω α) (X α ω), Rx α ω))) ⊞₂ r G)) ∧
          norm_from_origin ((span_of_finset_pairwise Finset.univ fun α => (s α).toNNReal • kernel_quotient_path_construction w.W
                           (fun ω => (Ideal.Quotient.mk 𝔫 (w.twisted_module_map approximation_step_frobenius_approximation_convergence (X α) ω), quotient_by_omega (Ω α) (X α ω), Rx α ω))) ⊞₂ r G) ≤
            10 * minkowski_construction * Real.sqrt (Fintype.card σ * z) ∧
          norm_from_origin (r G) ≤ 10 * minkowski_construction * Real.sqrt (Fintype.card σ * z) := by
  classical
  obtain ⟨cS, approximation_bound⟩ := approximation_bound_additive_combinatorics_sieve L hS
  obtain ⟨cH, h_sieve_bound_10⟩ := field_construction_existence L hH cS
  refine ⟨cH + 12 * cS + 316, ?_⟩
  intro w sc g hR approximation_step_frobenius_approximation_convergence σ _ _ hcard S hf hi h_remaining_16 q _ z hq hqz hypothesis_z J Ω witt_map_in_graded_ideal hypothesis_var h_aeval_zero_3 p hP π h_pi_2 pi_ne_zero_2 h_finset_property approx_convergence_2
    𝔫 eval_le h_ideal_le_span nilpotent_arg s minkowski_construction hs b_mem_m h_sqrt_nonneg_10 h_s_le_g_t theta_value _ _ _ h_val_bound_4
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_poly_identity : w.full_approximation_property_field_sieve_construction cH sc g := main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono w (by omega) hR
  have hW : w.supported_by_K_only ^ 10 ≤ sc.T := hR.2.2.2
  have hc : w.supported_by_K_only ≤ sc.T := by
    rcases le_or_gt w.supported_by_K_only 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans hW
  have h_log_inverse_eq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (hqz α).trans hypothesis_z
  have h_remainder_bound : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q α := fun α => monotone_exponent_bound_additive_combinatorics_sieve (by omega) hR.1 (hq α)
  obtain ⟨ST⟩ := h_sieve_bound_10 w sc g h_poly_identity approximation_step_frobenius_approximation_convergence σ hcard S hf hi h_remaining_16 q h_remainder_bound h_log_inverse_eq J p hP s hs
  set s₀ : ℝ≥0 := minkowski_construction.toNNReal with s_zero_def
  have h_sum_repr : (s₀ : ℝ) = minkowski_construction := Real.coe_toNNReal _ h_sqrt_nonneg_10
  have hs₀ : ∀ α, s α ≤ s₀ := fun α => by rw [h_sum_repr]; exact b_mem_m α
  have hspec_applied : (s₀ : ℝ) ≤ g.β * sc.T := by rw [h_sum_repr]; exact h_s_le_g_t
  have hspec := measure_equivalence_and_vanishing ST s₀
  refine ⟨ST.local_data_modular_frame_parameters, inferInstance, inferInstance, build_measure ST s₀, hspec.1, fun G hG => (hspec.2 G hG).1, ?_⟩
  intro X Rx G hU
  have hU' : uniform_random_variable (shifted_pair (shifted_pair (fun ω α => X α ω) (fun ω α => Rx α ω)) G) := hU
  have hη : ∀ (U : ∀ α, product_finite_type → vec_mod_q w.D (ST.exponent_bound α)) (divisibility_witness : ∀ α, product_finite_type → vec_mod_q w.D (ST.D α * ST.h ^ 2)),
      uniform_random_variable (fun ω α => (U α ω, divisibility_witness α ω)) →
      dist ((w.pair_equiv_fin_mul p).base_point (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) U ⊞₂
          w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) divisibility_witness))
        ((w.pair_equiv_fin_mul p).base_point (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal)
            (fun α ω => U α ω - basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (ST.exponent_bound α) (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (divisibility_witness α ω))) ⊞₂
          w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) divisibility_witness)) ≤ Fintype.card σ * g.β / sc.T ^ 3 := by
    intro U divisibility_witness hUY
    have h := approximation_bound w sc g approximation_step_frobenius_approximation_convergence S hi q J p s ST h_remaining_16 hf hP hcard hs π h_pi_2 pi_ne_zero_2 h_finset_property approx_convergence_2 U divisibility_witness hUY
    have e : (fun α => w.elementary_row_map approximation_step_frobenius_approximation_convergence (U α) fun o => -(π * w.twisted_module_map approximation_step_frobenius_approximation_convergence (divisibility_witness α) o)) =
        fun α ω => U α ω - basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (ST.exponent_bound α) (π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (divisibility_witness α ω)) :=
      funext fun α => field_galois_negation_identity w approximation_step_frobenius_approximation_convergence (U α) (divisibility_witness α) π
    rw [e] at h
    exact h
  obtain ⟨Y₀, X'', h_analytic_at_5, hXe, construction_bound⟩ :=
    sieve_inequality_main_field_galois_approximation ST h_remaining_16 hf hP hcard hs hs₀ hspec_applied hqz hypothesis_z hW π h_pi_2 pi_ne_zero_2 h_finset_property approx_convergence_2 hη _ _ G hU'
  have norm_lower_bound : ∀ α, sc.T ^ 50 * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ Ω α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ analytic_approx (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (nilpotent_arg α)
  have omega_bound_2 : ∀ α, (Ω α : ℝ) * sc.T ^ 50 ≤ ST.D α := by
    intro α
    have h1 := h_aeval_zero_3 α
    have h2 := ST.q_bound_2 α
    have h3 : sc.T ^ (cH + 12 * cS + 316) =
        sc.T ^ (12 * cS + 265) * (sc.T ^ 50 * sc.T ^ (cH + 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hA : 0 < sc.T ^ (12 * cS + 265) := by positivity
    have hC : sc.T ≤ sc.T ^ (cH + 1) := le_self_pow₀ analytic_approx (by omega)
    have h_omega_ne_zero : (0 : ℝ) ≤ Ω α := Nat.cast_nonneg _
    have hB : 0 ≤ sc.T ^ 50 := by positivity
    rw [h3] at h1
    have h4 : (Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1)) ≤ 2 * ST.D α := by
      have : sc.T ^ (12 * cS + 265) * ((Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1))) ≤
          sc.T ^ (12 * cS + 265) * (2 * ST.D α) := by nlinarith
      exact le_of_mul_le_mul_left this hA
    have h5 : (Ω α : ℝ) * sc.T ^ 50 * 100 ≤ (Ω α : ℝ) * (sc.T ^ 50 * sc.T ^ (cH + 1)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB) h_omega_ne_zero
    nlinarith
  have multi_index_state_construction := loc_main_counting_bound ST hc h_remaining_16 hf hP hcard hs hs₀ hspec_applied hqz hypothesis_z π h_pi_2 pi_ne_zero_2 h_finset_property approx_convergence_2 𝔫 eval_le h_ideal_le_span Ω witt_map_in_graded_ideal
    norm_lower_bound omega_bound_2 h_val_bound_4 _ _ G Y₀ X'' h_analytic_at_5 hXe
  have hnorm := norm_bound_ten_times_sqrt ST h_remaining_16 hf hP hcard hs hs₀ hspec_applied hqz hypothesis_z 𝔫 Ω witt_map_in_graded_ideal h_val_bound_4 _ _ G hU'
  refine ⟨?_, by rw [← h_sum_repr]; exact hnorm.1, by rw [← h_sum_repr]; exact hnorm.2⟩
  have cl_plus_aj_bound : ∀ α, (S α).defect_term (hi α) (s α) (p.1.P : ℕ) = s α * (weighted_integral_sum_additive_combinatorics_sieve sc.n (S α).iterative_join
      (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 0) -
        single_weight_integral_sum sc.n (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 1)) := by
    intro α
    rcases hs α with h0 | ⟨h1, _⟩
    · rw [h0, zero_mul]
      unfold CoefficientData.defect_term
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [min_eq_right (mul_nonneg (Nat.cast_nonneg _) (mul_pos g.beta_pos_x (Real.exp_pos _)).le)]
      ring
    · have hpos : 0 < s α := lt_of_lt_of_le (div_pos g.beta_pos_x (by linarith)) h1
      exact weighted_indicator_integral.integral_sum_formula (S α) (hi α) hpos.le (p.1.P : ℕ) hpos sc.n (hf α)
  have phi_zero : 0 ≤ compute_threshold_T ST := Real.sqrt_nonneg _
  have tau_nonneg : 0 ≤ ST.scale_params_2.τ := ST.scale_params_2.tau_positive_2.le
  have h_growth_bound_6 : 0 < (sc.T ^ 40)⁻¹ := by positivity
  have h_inv_scale_bound : (sc.T ^ 40)⁻¹ ≤ 1 / 1000 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    calc (1 / 1000 : ℝ)⁻¹ = 1000 := by norm_num
      _ ≤ sc.T ^ 2 := by nlinarith
      _ ≤ sc.T ^ 40 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have hΦ : compute_threshold_T ST ≤ 5 * (sc.T ^ 10)⁻¹ := by
    unfold compute_threshold_T
    rw [ST.t_eq_two_sc_t.2.2.2.2]
    have ht := ST.τ''.2.2.1
    calc entropy_growth_bound (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.scale_params_2.τ) (2 * sc.T) ≤ entropy_growth_bound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) :=
          monotone_in_first_arg_additive_combinatorics_sieve (by positivity) (by linarith) (by linarith) (by linarith)
      _ ≤ 5 * (sc.T ^ 10)⁻¹ := small_tau_bound hT (by positivity) le_rfl
  have hF := small_tau_bound hT (by positivity : (0 : ℝ) ≤ 30 * (sc.T ^ 40)⁻¹) le_rfl
  have hF0 : 0 ≤ entropy_growth_bound (30 * (sc.T ^ 40)⁻¹) (2 * sc.T) := Real.sqrt_nonneg _
  have h_sum_bound_3 := complex_inequality_bound_additive_combinatorics_sieve_3 hT g.beta_pos_x (Nat.cast_nonneg _) hcard hypothesis_z s₀.2 hspec_applied ST.e'' phi_zero hΦ hF0 hF
    (η := Fintype.card σ * g.β / sc.T ^ 3) rfl
  have hsum : ∑ α, ((S α).defect_term (hi α) (s α) (p.1.P : ℕ) - g.β / (2 * sc.T)) =
      ∑ α, s α * (weighted_integral_sum_additive_combinatorics_sieve sc.n (S α).iterative_join (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 0) -
        single_weight_integral_sum sc.n (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) (p.1.P : ℕ) (s α) 1)) -
          Fintype.card σ * g.β / (2 * sc.T) := by
    rw [Finset.sum_sub_distrib]
    simp_rw [cl_plus_aj_bound]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  rw [hsum]
  refine le_trans ?_ multi_index_state_construction
  have key : ∀ (A B modular_form_fourier_parity E2 lie_adjugation_intertwining weight_decomposition_proximity valuation_integrality_spectral R : ℝ), A - modular_form_fourier_parity - E2 - lie_adjugation_intertwining ≤ B → modular_form_fourier_parity + E2 + lie_adjugation_intertwining + weight_decomposition_proximity + valuation_integrality_spectral ≤ R →
      A - R ≤ B - weight_decomposition_proximity - valuation_integrality_spectral := by
    intros; linarith
  exact key _ _ _ _ _ _ _ _ construction_bound h_sum_bound_3

end additive_combinatorics_sieve.Field.field_galois_approximation
