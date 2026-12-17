module

public import Proofs.energy_estimate_sieve
public import Proofs.admissible_parameters
public import Proofs.multidim_sieve_data
public import Proofs.coefficient_interval_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.coefficient_interval_support_bounds

set_option maxHeartbeats 800000 in
theorem main_approximation_existence_diophantine_approximation_main_results : ∀ c' : ℕ, ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {lo U zc Θ : ℝ} {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_pl_type]
    [Nonempty σ] {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    filter_condition_structure c Θ sc h η (Fintype.card σ) → zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → 1 ≤ Hn →
    ∃ (g : Parameters) (Q : σ → ℕ) (_ : ∀ α, NeZero (Q α)), g.β = h ∧ g.η = η ∧ main_hypothesis_bundle_main_sieve_estimate c' sc g ∧
      (g.β * sc.T) ^ c' ≤ sc.G ∧
      global_zeta_properties.sieve_data_structure_multidimensional_sieve c' sc g e (approx_bound_fn h η (step_indicator_matrix A f)) m 0 k₁.toNat 5 q Q
        (Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) ∧
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U ∧
        ∀ z : ℝ, (∀ α', Real.log (q α') ≤ z) → Real.log (Q α) ≤ z + Real.log Hn + 10 * Θ) ∧
      ∀ α, Nonempty (w.field_sieve_data sc (Q α) (approx_bound_fn h η (step_indicator_matrix A f) α)) := by
  intro c'
  refine ⟨c' + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc Θ σ Pl h_pl_type _ _ _ _ _ _ e f A q _ a k ν Hn J ϖ lam t hH h_infimum_bound_2 hSup h_floor_le hlo
    hU hUT term_odirzr
  classical
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : 1 ≤ sc.T := by linarith
  have h_continuous_3 : 1 ≤ sc.T ^ (c' + 1) := one_le_pow₀ analytic_approx
  have norm_le_one_2 : 1 ≤ h := h_continuous_3.trans h_infimum_bound_2.t_upper_bound
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have h_mem_t : 1 ≤ h * sc.T := by nlinarith
  have h_log_nonneg_30 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have hΘ : Real.log sc.T ≤ Θ := h_infimum_bound_2.base_log_T_leq_log_hT
  have h_cast_nonneg_4 : 0 ≤ Θ := h_log_nonneg_30.trans hΘ
  have of_target_result : (h * sc.T) ^ (c' + 1) ≤ sc.lo := h_infimum_bound_2.lower_endpoint_bound
  have h_r_bound_le_qy : 1 ≤ sc.Y := ((one_le_pow₀ h_mem_t).trans of_target_result).trans (lo_bounded_by_Y sc)
  have log_height_nonneg : 0 < sc.Y := by linarith
  have h_log_bound_51 : (c' : ℝ) * Real.log (h * sc.T) ≤ Θ := by
    have h1 : ((c' + 1 : ℕ) : ℝ) * Real.log (h * sc.T) ≤ Real.log sc.Y := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (of_target_result.trans (lo_bounded_by_Y sc))
    have h2 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_mem_t
    push_cast at h1
    nlinarith [h_infimum_bound_2.log_y_bound_3]
  have house_pow_le_pow_house : (h * sc.T) ^ c' ≤ Real.exp Θ := by
    calc (h * sc.T) ^ c' = Real.exp (c' * Real.log (h * sc.T)) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 h_log_bound_51
  have h_strict_witness : sc.Y ^ sc.n ≤ Real.exp Θ := by
    calc sc.Y ^ sc.n = Real.exp (sc.n * Real.log sc.Y) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 h_infimum_bound_2.h_log_bound_137
  have h_symplectic_invariance : sc.T ^ (1 / 100 : ℝ) ≤ Real.exp Θ := by
    rw [Real.rpow_def_of_pos valuation_subring_integral]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h_one_le_t_pow_2 : sc.T ≤ Real.exp Θ := by
    calc sc.T = Real.exp (Real.log sc.T) := (Real.exp_log valuation_subring_integral).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 hΘ
  have z_sub_x_ne_zero : (8 : ℝ) ≤ Real.exp Θ := by linarith
  have h_periodicity : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
  have hr : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  obtain ⟨α₀⟩ := (inferInstance : Nonempty σ)
  have integral_valued_implies_bounded_denominator : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have h_log_inverse_eq : ∀ α, 0 ≤ Real.log (q α) := fun α => Real.log_nonneg (integral_valued_implies_bounded_denominator α)
  have h_case : 0 ≤ ((c' + 1 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_log_nonneg_30
  have log_hn_bound : Real.log Hn ≤ U := by
    have := hU α₀
    have := h_log_inverse_eq α₀
    linarith
  have hUle : U ≤ sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T := by linarith
  have h_j_bound_2 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 100 := by
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h3 : (2 : ℝ) ^ (1000 : ℕ) ≤ sc.T := le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 1000 ≤ 5000))) h_infimum_bound_2.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
      calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    have hTs : sc.T = (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
    have hs0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    generalize sc.T ^ (1 / 1000 : ℝ) = s at h2 hTs hs0 ⊢
    rw [hTs]
    have h4 : s * 100 ≤ s ^ 1000 := by
      have h5 : (100 : ℝ) ≤ 2 ^ 999 := by
        calc (100 : ℝ) ≤ 2 ^ 7 := by norm_num
          _ ≤ 2 ^ 999 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      calc s * 100 ≤ s * 2 ^ 999 := by gcongr
        _ ≤ s * s ^ 999 := by gcongr
        _ = s ^ 1000 := by ring
    linarith
  obtain ⟨H, h_height_def⟩ : ∃ H : ℝ, H = Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) := ⟨_, rfl⟩
  have hf_component : (0 : ℝ) ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) := Nat.cast_nonneg _
  have hfl : (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
  have one_le_h : 1 ≤ H := by rw [h_height_def]; linarith
  have height_bound : H ≤ 2 * Hn * sc.T ^ (1 / 100 : ℝ) := by rw [h_height_def]; nlinarith
  have log_bound_30 : Real.log H ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 : Real.log H ≤ Real.log 2 + Real.log Hn + (1 / 100) * Real.log sc.T := by
      calc Real.log H ≤ Real.log (2 * Hn * sc.T ^ (1 / 100 : ℝ)) := Real.log_le_log (by linarith) height_bound
        _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_rpow valuation_subring_integral]
    have h2 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
    linarith
  obtain ⟨E, h_e_def_3⟩ : ∃ E : ℕ, E = ⌈H * (h * sc.T) ^ c'⌉₊ := ⟨_, rfl⟩
  have hp1 : 1 ≤ (h * sc.T) ^ c' := one_le_pow₀ h_mem_t
  have hB1 : 1 ≤ H * (h * sc.T) ^ c' := one_le_mul_of_one_le_of_one_le one_le_h hp1
  have fourier_parity : H * (h * sc.T) ^ c' ≤ E := by rw [h_e_def_3]; exact Nat.le_ceil _
  have implies_euclidean_plane : (E : ℝ) ≤ 2 * (H * (h * sc.T) ^ c') := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ H * (h * sc.T) ^ c')
    rw [h_e_def_3]
    linarith
  have h_e_bounded : (E : ℝ) ≤ 4 * Hn * (Real.exp Θ * Real.exp Θ) := by
    have h1 : H * (h * sc.T) ^ c' ≤ (2 * Hn * Real.exp Θ) * Real.exp Θ := by
      refine mul_le_mul (height_bound.trans ?_) house_pow_le_pow_house (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left h_symplectic_invariance (by linarith)
    linarith
  obtain ⟨M, matrix_def_proof⟩ : ∃ M : ℕ, M = ⌈Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c'⌉₊ := ⟨_, rfl⟩
  have not_bounded_algebraic_dep : 1 ≤ Real.exp (max lo 0) := Real.one_le_exp (le_max_right _ _)
  have h_one_le_pow_17 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ h_r_bound_le_qy
  have etale_lifting_3 : 1 ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le not_bounded_algebraic_dep h_one_le_pow_17) hp1
  have hM1 : Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ M := by rw [matrix_def_proof]; exact Nat.le_ceil _
  have hM2 : (M : ℝ) ≤ 2 * (Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c') := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c')
    rw [matrix_def_proof]
    linarith
  have place_log_norm_bound : (M : ℝ) ≤ 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) := by
    have h1 : Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' ≤
        Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ :=
      mul_le_mul (mul_le_mul (Real.exp_le_exp.2 (max_le hlo (by linarith))) h_strict_witness (by positivity)
        (by positivity)) house_pow_le_pow_house (by positivity) (by positivity)
    linarith
  have fourier_pow_seven_lt : (1 : ℝ) ≤ E := hB1.trans fourier_parity
  have h_one_le_e : 1 ≤ E := by exact_mod_cast fourier_pow_seven_lt
  have h_one_le_m : (1 : ℝ) ≤ M := etale_lifting_3.trans hM1
  have lower_bound_m : 1 ≤ M := by exact_mod_cast h_one_le_m
  obtain ⟨F, h_theta_zero_linear⟩ : ∃ F : σ → ℕ, F = fun α => if e.is_up α then E else 1 := ⟨_, rfl⟩
  have spectrum_map_composition_2 : ∀ α, 1 ≤ F α := fun α => by rw [h_theta_zero_linear]; dsimp only; split_ifs <;> omega
  have hFE : ∀ α, F α ≤ E := fun α => by rw [h_theta_zero_linear]; dsimp only; split_ifs <;> omega
  have h_up_eq_e : ∀ π, F (e.up π) = E := fun π => by
    have hu : e.is_up (e.up π) := ⟨π, rfl⟩
    rw [h_theta_zero_linear]; simp [hu]
  have f_lo_eq_one : ∀ π, F (e.lo π) = 1 := fun π => by
    have hn : ¬ e.is_up (e.lo π) := by
      rintro ⟨π', h'⟩
      simp [root_continuity_and_factorization.up, root_continuity_and_factorization.lo] at h'
    rw [h_theta_zero_linear]; simp [hn]
  have h_one_le_f : ∀ α, (1 : ℝ) ≤ F α := fun α => by exact_mod_cast spectrum_map_composition_2 α
  have f_le_e : ∀ α, (F α : ℝ) ≤ E := fun α => by exact_mod_cast hFE α
  obtain ⟨Q, q_zero_eq⟩ : ∃ Q : σ → ℕ, Q = fun α => q α * M * F α := ⟨_, rfl⟩
  have one_minus_eps_commutes_with_ad : ∀ α, (Q α : ℝ) = q α * M * F α := fun α => by rw [q_zero_eq]; push_cast; ring
  have q_ne_zero_3 : ∀ α, NeZero (Q α) := fun α => ⟨by
    rw [q_zero_eq]
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne _) (by omega)) (by have := spectrum_map_composition_2 α; omega)⟩
  have m_q_transpose_inv : ∀ α, (M : ℝ) ≤ Q α := fun α => by
    rw [one_minus_eps_commutes_with_ad]
    calc (M : ℝ) = 1 * M * 1 := by ring
      _ ≤ q α * M * F α :=
        mul_le_mul (mul_le_mul_of_nonneg_right (integral_valued_implies_bounded_denominator α) (Nat.cast_nonneg M)) (h_one_le_f α) zero_le_one
          (by positivity)
  have q_pos_3 : ∀ α, (0 : ℝ) < Q α := fun α => by linarith [m_q_transpose_inv α]
  have log_q_upper_bound_2 : ∀ α, Real.log (Q α) ≤ Real.log (q α) + Real.log Hn + 8 * Θ := by
    intro α
    have hb : (Q α : ℝ) ≤ q α * Hn * Real.exp (8 * Θ) := by
      rw [one_minus_eps_commutes_with_ad]
      have h1 : (M : ℝ) * F α ≤
          2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ)) :=
        mul_le_mul place_log_norm_bound ((f_le_e α).trans h_e_bounded) (by positivity) (by positivity)
      have h2 : Real.exp (8 * Θ) =
          Real.exp Θ * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ)) := by
        simp only [← Real.exp_add]; ring_nf
      have h0 : 0 ≤ Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ)) :=
        mul_nonneg (by linarith) (by positivity)
      have h3 : 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ)) ≤
          Hn * Real.exp (8 * Θ) := by
        rw [h2]
        calc 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ))
            = 8 * (Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ))) := by ring
          _ ≤ Real.exp Θ * (Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ))) :=
            mul_le_mul_of_nonneg_right z_sub_x_ne_zero h0
          _ = _ := by ring
      calc (q α : ℝ) * M * F α = q α * (M * F α) := by ring
        _ ≤ q α * (Hn * Real.exp (8 * Θ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (by linarith [integral_valued_implies_bounded_denominator α])
        _ = _ := by ring
    have zero_character_bounded_denominator : (0 : ℝ) < q α := by linarith [integral_valued_implies_bounded_denominator α]
    have h_hn_nonneg : (0 : ℝ) < Hn := by linarith
    calc Real.log (Q α) ≤ Real.log (q α * Hn * Real.exp (8 * Θ)) := Real.log_le_log (q_pos_3 α) hb
      _ = _ := by
        rw [Real.log_mul (mul_pos zero_character_bounded_denominator h_hn_nonneg).ne' (Real.exp_pos _).ne', Real.log_mul zero_character_bounded_denominator.ne' h_hn_nonneg.ne',
          Real.log_exp]
  have h_pow_le_5 : ∀ α, Real.log (Q α) ≤ U := fun α => by linarith [log_q_upper_bound_2 α, hU α]
  have hq_bound : ∀ α, max lo 0 ≤ Real.log (Q α) := fun α => by
    calc max lo 0 = Real.log (Real.exp (max lo 0)) := (Real.log_exp _).symm
      _ ≤ Real.log (Q α) := by
        refine Real.log_le_log (Real.exp_pos _) ?_
        have h1 : Real.exp (max lo 0) ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' := by
          rw [mul_assoc]
          exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h_one_le_pow_17 hp1)
        linarith [m_q_transpose_inv α]
  have h_theta_ge_fifty : (50 : ℝ) ≤ Θ := by
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ sc.T :=
      le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 100).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 5000))) h_infimum_bound_2.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
    have h2 : Real.log ((2 : ℝ) ^ (100 : ℕ)) ≤ Real.log sc.T := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_gt_d9
    push_cast at h2
    linarith
  have h_cc_nonzero : 0 < η := h_infimum_bound_2.h_eta_pos_4
  have h_eta_le : η ≤ 1 / 50 := by
    have h1 := h_infimum_bound_2.eta_bound_7
    have h2 : Θ ^ (-((c' + 1 : ℕ) : ℝ)) = (Θ ^ (c' + 1))⁻¹ := by
      rw [Real.rpow_neg h_cast_nonneg_4, Real.rpow_natCast]
    have h3 : Θ ≤ Θ ^ (c' + 1) := by
      calc Θ = Θ ^ 1 := (pow_one Θ).symm
        _ ≤ Θ ^ (c' + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [h2] at h1
    calc η ≤ (Θ ^ (c' + 1))⁻¹ := h1
      _ ≤ Θ⁻¹ := inv_anti₀ (by linarith) h3
      _ ≤ 1 / 50 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_theta_ge_fifty
  have k_exp_bound : Real.exp ((k₁.toNat : ℕ) * η) ≤ 1.9 := by
    rcases le_or_gt 0 k₁ with hk | hk
    · have hc : ((k₁.toNat : ℕ) : ℝ) = (k₁ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
      rw [hc]
      exact hH.ratio
    · have hc : k₁.toNat = 0 := Int.toNat_eq_zero.2 hk.le
      rw [hc]
      norm_num
  have k_eta_bound_2 : ((k₁.toNat : ℕ) : ℝ) * η ≤ 1 := by
    have h1 := Real.add_one_le_exp (((k₁.toNat : ℕ) : ℝ) * η)
    linarith
  have h_bounded_dependence_3 : sc.T⁻¹ ≤ η := by
    calc sc.T⁻¹ = sc.T ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ ≤ η := h_infimum_bound_2.eta_lower_bound_2
  have opaque_proposition_trivial_proof : ((k₁.toNat : ℕ) : ℝ) ≤ sc.T := by
    have h1 : ((k₁.toNat : ℕ) : ℝ) * sc.T⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_left h_bounded_dependence_3 (Nat.cast_nonneg _)).trans k_eta_bound_2
    calc ((k₁.toNat : ℕ) : ℝ) = (((k₁.toNat : ℕ) : ℝ) * sc.T⁻¹) * sc.T := by field_simp
      _ ≤ 1 * sc.T := mul_le_mul_of_nonneg_right h1 valuation_subring_integral.le
      _ = sc.T := one_mul _
  have h_main_claim : sc.T ^ c' ≤ sc.T ^ (c' + 1) := pow_le_pow_right₀ analytic_approx (Nat.le_succ c')
  have h_pow_le_succ : (h * sc.T) ^ c' ≤ (h * sc.T) ^ (c' + 1) := pow_le_pow_right₀ h_mem_t (Nat.le_succ c')
  have hinv : (sc.T ^ (c' + 1))⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) h_main_claim
  subst h_height_def
  refine ⟨⟨h, η, k₁.toNat, height_bound_with_discriminant_height_and_lattice_definitions, h_cc_nonzero, h_eta_le⟩, Q, q_ne_zero_3, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨⟨h_infimum_bound_2.linear_log_cubic_bound.trans hinv, h_infimum_bound_2.h_inv_le_tau⟩, opaque_proposition_trivial_proof, k_exp_bound.trans (by linarith), ?_, ?_, ?_, h_infimum_bound_2.lo_is_nat_floor, ?_,
      h_infimum_bound_2.Y_sandwich_bound⟩
    · exact (pow_le_pow_right₀ analytic_approx (Nat.le_succ c')).trans h_infimum_bound_2.t_upper_bound
    · exact h_pow_le_succ.trans h_infimum_bound_2.lower_endpoint_bound
    · exact h_pow_le_succ.trans h_infimum_bound_2.scale_bound
    · intro P hP
      obtain ⟨p1, p2⟩ := h_infimum_bound_2.thin P hP
      refine ⟨p1, p2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · exact h_pow_le_succ.trans h_infimum_bound_2.threshold_bound_5
  ·
    have h_q_exists_3 : (sc.T ^ c' : ℝ) ≤ M := by
      have h1 : sc.T ^ c' ≤ (h * sc.T) ^ c' := pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2) c'
      have h2 : (h * sc.T) ^ c' ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' :=
        le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le not_bounded_algebraic_dep h_one_le_pow_17)
      linarith
    refine ⟨by norm_num, by norm_num; linarith, by simp, ?_, hH.m_leq_D_n, fun α => (coefficient_bounded_by_one_coefficient_interval_support_bounds (hH.ok α)).1,
      fun α => (coefficient_bounded_by_one_coefficient_interval_support_bounds (hH.ok α)).2, fun α => coefficient_support_bound (hH.ok α) hH.k0_nonneg_2 _ rfl rfl rfl,
      fun α j μ kernel_nonzero_2 => nonzero_coefficient_in_interval (hH.ok α) hH.k0_nonneg_2 _ rfl rfl kernel_nonzero_2,
      embedding_preserves_ordering e hH.bound_A_jR_ge_R hH.ack_bound_by_iterate_bounded_complex_field_properties hH.span_abbrev, ?_, ?_, ?_, ?_, ?_, one_le_h, log_bound_30, h_infimum_bound_2.size_le_t_pow.trans hr⟩
    · have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_sc_lower_bound
      push_cast
      linarith
    · intro α
      have h1 : (m : ℝ) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (q α) := by
        have h2 := h_floor_le α
        have h3 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
        push_cast at h2
        linarith
      calc ((5 : ℕ) : ℝ) ^ m * sc.T ^ c' = Real.exp (m * Real.log 5 + c' * Real.log sc.T) := by
            rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
              Real.exp_log (by positivity)]
            norm_num
        _ ≤ Real.exp (Real.log (q α)) := Real.exp_le_exp.2 h1
        _ = q α := Real.exp_log (by linarith [integral_valued_implies_bounded_denominator α])
    · intro α
      rw [one_minus_eps_commutes_with_ad]
      calc (q α : ℝ) * sc.T ^ c' ≤ q α * M := mul_le_mul_of_nonneg_left h_q_exists_3 (by positivity)
        _ ≤ q α * M * F α := le_mul_of_one_le_right (by positivity) (h_one_le_f α)
    · intro α
      have h1 : sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) not_bounded_algebraic_dep
      dsimp only
      linarith [m_q_transpose_inv α]
    · intro α
      linarith [h_pow_le_5 α]
    · intro π
      dsimp only
      rw [one_minus_eps_commutes_with_ad, one_minus_eps_commutes_with_ad, h_up_eq_e, f_lo_eq_one]
      have q_ne_zero_5 : (q (e.lo π) : ℝ) ≤ q (e.up π) := by
        have h1 := hH.distance_p1X_2L π
        have h2 : (1 : ℝ) ≤ Hn * J := one_le_mul_of_one_le_of_one_le term_odirzr (by linarith [hH.U36_one_plus_U_bound])
        have h3 := mul_le_mul_of_nonneg_right h2 (by linarith [integral_valued_implies_bounded_denominator (e.lo π)] : (0 : ℝ) ≤ q (e.lo π))
        linarith
      push_cast
      calc (Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ)) * (h * sc.T) ^ c' * 1 * (q (e.lo π) * M * 1)
          = ((Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ)) * (h * sc.T) ^ c') * (q (e.lo π) * M) := by ring
        _ ≤ E * (q (e.up π) * M) :=
          mul_le_mul fourier_parity (mul_le_mul_of_nonneg_right q_ne_zero_5 (by positivity)) (by positivity) (by positivity)
        _ = q (e.up π) * M * E := by ring
  · exact fun α => ⟨(le_max_left _ _).trans (hq_bound α), h_pow_le_5 α, fun z hz => by linarith [log_q_upper_bound_2 α, hz α]⟩
  · exact fun α => (hSup _ (hH.ok α)).1 (Q α) ((le_max_left _ _).trans (hq_bound α)) (by linarith [h_pow_le_5 α])

end spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results
