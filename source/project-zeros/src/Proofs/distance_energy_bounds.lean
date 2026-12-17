module

public import Proofs.energy_estimate_sieve
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.predicate_height_bounds
public import Proofs.admissible_parameters
public import Proofs.admissible_sieve_theorem
public import Proofs.structured_bound_free_lattice
public import Proofs.density_sieve_estimate
public import Proofs.distance_bound_embedding
public import Proofs.embedding_height_approximation
public import Proofs.admissible_function_sieve
public import Proofs.energy_bound_decay

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

namespace distance_error_bounds

private theorem approximate_transitivity {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y y' y'' : approximation_data_field_sieve_construction w Γ} {d d' : ℝ} (h : corner_distance_structure y y' d)
    (h' : corner_distance_structure y' y'' d') : corner_distance_structure y y'' (d + d') :=
  fun X hX => (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

private theorem distance_monotone {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y y' : approximation_data_field_sieve_construction w Γ} {d d' : ℝ} (h : corner_distance_structure y y' d)
    (hd : d ≤ d') : corner_distance_structure y y' d' :=
  fun X hX => (h X hX).trans hd

private theorem monotone_radius_offset {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] {y : approximation_data_field_sieve_construction w Γ} {R R' o o' : ℝ} (h : approximable_by_ball y R o)
    (hR : R ≤ R') (ho : o ≤ o') : approximable_by_ball y R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.mono hR, hd.trans ho⟩

private theorem power_of_two_factor_within_factor_two {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {q : σ → ℕ} (house_pow_le_pow_house : ∀ α, ∃ j : ℕ, q α = 2 ^ j) [∀ α, NeZero (e.rescale_modulus 2 q α)] (α : σ) :
    (q α : ℝ) ≤ 2 * (e.rescale_modulus 2 q α : ℝ) ∧ (e.rescale_modulus 2 q α : ℝ) ≤ 2 * (q α : ℝ) := by
  have kernel_nonzero_2 := NeZero.ne (e.rescale_modulus 2 q α)
  have zero_character_bounded_denominator : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
  rcases hs : e.symm α with ⟨π, i⟩ | i
  · simp only [root_continuity_and_factorization.rescale_modulus, hs] at kernel_nonzero_2 ⊢
    split_ifs at kernel_nonzero_2 ⊢ with hi
    · push_cast
      constructor <;> linarith
    · obtain ⟨j, hj⟩ := house_pow_le_pow_house α
      have h2 : 2 ∣ q α := by
        rcases j with _ | j
        · simp [hj] at kernel_nonzero_2
        · exact ⟨2 ^ j, by rw [hj, pow_succ]; ring⟩
      obtain ⟨r, hr⟩ := h2
      rw [hr, Nat.mul_div_cancel_left r (by norm_num)]
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      push_cast
      constructor <;> linarith
  · simp only [root_continuity_and_factorization.rescale_modulus, hs]
    constructor <;> linarith

private theorem log_power_of_two_factor_within_log_two {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : root_continuity_and_factorization Pl h_pl_type σ) {q : σ → ℕ} [∀ α, NeZero (q α)] (house_pow_le_pow_house : ∀ α, ∃ j : ℕ, q α = 2 ^ j)
    [∀ α, NeZero (e.rescale_modulus 2 q α)] (α : σ) :
    Real.log (q α) ≤ Real.log (e.rescale_modulus 2 q α) + Real.log 2 ∧
      Real.log (e.rescale_modulus 2 q α) ≤ Real.log (q α) + Real.log 2 := by
  obtain ⟨h1, h2⟩ := power_of_two_factor_within_factor_two e house_pow_le_pow_house α
  have hq : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hqa : (0 : ℝ) < e.rescale_modulus 2 q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (e.rescale_modulus 2 q α))
  constructor
  · have := Real.log_le_log hq h1
    rw [Real.log_mul two_ne_zero hqa.ne'] at this
    linarith
  · have := Real.log_le_log hqa h2
    rw [Real.log_mul two_ne_zero hq.ne'] at this
    linarith

private theorem main_expression_nonneg {σ Pl h_pl_type : Type} [Fintype σ] [Fintype Pl] {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ}
    {k₀ k₁ : ℤ} {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {k c : ℕ} {Θ lam ε ϖ : ℝ} {t : ℝ≥0}
    (h_swap_eq_sum : ∀ π j, f (e.lo π) j ≤ f (e.up π) j) (hη : 0 < η) (hh : 0 ≤ h) (hΘ : 0 ≤ Θ) (is_homogeneous : 0 ≤ lam)
    (hε : 0 ≤ ε) (hT : 0 ≤ sc.T) : 0 ≤ energy_estimate_expression sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t := by
  unfold energy_estimate_expression
  have hwt : 0 ≤ ∑ π, ((grid_function_type.exists_J_prime_halved (f (e.up π))).wt η m k₀ k₁ - (grid_function_type.exists_J_prime_halved (f (e.lo π))).wt η m k₀ k₁) := by
    refine Finset.sum_nonneg fun π _ => sub_nonneg.2 ?_
    unfold grid_function_type.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
    have exp_nilpotent_intertiner : 0 ≤ Real.exp ((i + 1) * η) - Real.exp (i * η) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (by nlinarith))
    refine mul_le_mul_of_nonneg_right ?_ exp_nilpotent_intertiner
    unfold grid_function_type.exists_J_prime_halved
    have := h_swap_eq_sum π i
    split_ifs with h1 h2 <;> first | (exfalso; omega) | norm_num
  have h_log_two_nonneg : 0 ≤ Real.log ((2 : ℕ) : ℝ) := Real.log_nonneg (by norm_num)
  have h1 : 0 ≤ (A : ℝ) * h * (∑ π, ((grid_function_type.exists_J_prime_halved (f (e.up π))).wt η m k₀ k₁ -
      (grid_function_type.exists_J_prime_halved (f (e.lo π))).wt η m k₀ k₁)) * Real.log ((2 : ℕ) : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) hwt) h_log_two_nonneg
  have hb : 0 ≤ lam * (ε + Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + (t : ℝ) +
      Real.sqrt (k * lam * h * ϖ) + (lam + h) * sc.T ^ (-(1 / 300 : ℝ)) := by
    have := mul_nonneg is_homogeneous (add_nonneg (add_nonneg (add_nonneg hε (Real.sqrt_nonneg ϖ))
      (Real.rpow_nonneg hη.le (1 / 4 : ℝ))) (Real.sqrt_nonneg (o₁ sc)))
    have := mul_nonneg (add_nonneg is_homogeneous hh) (Real.rpow_nonneg hT (-(1 / 300 : ℝ)))
    have := Real.sqrt_nonneg (k * lam * h * ϖ)
    have := t.coe_nonneg
    linarith
  have h2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card σ)) (pow_nonneg hΘ c)) hb
  exact add_nonneg h1 h2

private theorem o_one_lower_bound_distance_error_bounds {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) : 50 * sc.T ^ (-(1 / 2 : ℝ)) ≤ o₁ sc := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have t_pow_bound_2 : (50 : ℝ) ≤ sc.T ^ (1 / 4 : ℝ) := by
    have h1 : ((50 : ℝ) ^ (4 : ℕ)) ^ ((4 : ℕ) : ℝ)⁻¹ = 50 := Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    have h2 : ((50 : ℝ) ^ (4 : ℕ)) ^ ((4 : ℕ) : ℝ)⁻¹ ≤ sc.T ^ ((4 : ℕ) : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) (le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)) (by positivity)
    rw [h1] at h2
    have h4 : ((4 : ℕ) : ℝ)⁻¹ = 1 / 4 := by norm_num
    rwa [h4] at h2
  have hsplit : o₁ sc = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ ((1 / 2 : ℝ) - 1 / 243) := by
    unfold o₁ zmod_equidistribution_main.sieve_decay_power
    rw [← Real.rpow_add valuation_subring_integral]
    norm_num
  have hmono : sc.T ^ (1 / 4 : ℝ) ≤ sc.T ^ ((1 / 2 : ℝ) - 1 / 243) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  rw [hsplit]
  have hX : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  nlinarith

private theorem o_one_upper_bound_via_parameters {sc : sieve_parameter_context} (hT : zmod_equidistribution_main.sieve_condition sc) {o radius_val M t : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ)))
    (hδ : radius_val ≤ (sc.T)⁻¹) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) (ht : sc.T ≤ t) :
    4 * (o + 3 * radius_val + (M + 3) / sc.T) + 10 / t ≤ o₁ sc := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) (le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 8 ≤ 5000)) hT.1)
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hX := o_one_lower_bound_distance_error_bounds hT
  have hinv : (sc.T)⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h_le_submodule : (M + 3) / sc.T ≤ 4 * sc.T ^ (-(1 / 2 : ℝ)) := by
    have house_one_le_one_house_function_and_theta_polynomials : 1 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow analytic_approx (by norm_num)
    have h1 : (M + 3) / sc.T ≤ 4 * (sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-1 : ℝ)) := by
      rw [Real.rpow_neg_one, div_eq_mul_inv, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 valuation_subring_integral.le)
    rw [← Real.rpow_add valuation_subring_integral] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)) (by norm_num))
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have h_smooth_scale_invariant : 10 / t ≤ 10 * (sc.T)⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ valuation_subring_integral ht) (by norm_num)
  have h_log_height_nonneg_4 : 0 ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg valuation_subring_integral.le _
  linarith

end distance_error_bounds

open distance_error_bounds

theorem main_construction_theorem_admissible_function_sieve (hS : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (e.rescale_modulus 2 q α)] {D R o ε S S₁ radius_val : ℝ} {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0}
    (hH : hypotheses sc h η m k₀ k₁ e f A q 2 ν Hn J ϖ lam t),
    filter_condition_structure c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    zeta_root_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, zc + c * Real.log sc.T + Real.log 2 ≤ Real.log (q α)) → (∀ α, Real.log (e.rescale_modulus 2 q α) ≤ z) →
    (∀ α, Real.log (q α) ≤ z) → 1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    matrix_word_data.parameter_constraints_predicate_height_bounds S S₁ radius_val → radius_val ≤ (sc.T)⁻¹ → R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → 0 ≤ D →
    D + energy_estimate_expression sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 10 →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 → Real.log S₁ ≤ Θ →
    1 ≤ Fintype.card σ → (k : ℝ) * Θ ^ c * ϖ ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.rescale_modulus 2 q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    ∀ s : approximation_data_admissible_function_sieve w sc h η (step_indicator_matrix A f) q D R o ε,
      ∃ (wi : ℤ) (R' : ℕ), weight_nonvanishing_condition_admissible_function_sieve 2 ν Hn wi ∧
        (t : ℝ) * (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 5) ≤ R' ∧
        (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ + 6) ∧
        ∃ s₁ : approximation_data_admissible_function_sieve w sc h η (construct_energy_bound e h η lam A f) (e.rescale_modulus 2 q)
            (D + energy_estimate_expression sc h η m k₀ k₁ e f A 2 k c Θ lam ε ϖ t + 100 * S₁ ^ 6 * Real.log S)
            (R + 600 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 50 * radius_val + 10 / t)
            (ε + Θ ^ c * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 2 * o₁ sc),
          s₁.y = e.box_shift_injective_family hH.inj wi t R' hH.field_holds_lipschitz_homomorphism_fiber_function s.y ∧
          ∀ δ : ℝ, zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (step_indicator_matrix A f)) s.y lo U δ →
            zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η (construct_energy_bound e h η lam A f)) s₁.y lo (U - Real.log Hn - 20 * Real.log sc.T)
              (δ + 100 * (o + 3 * radius_val) + 2 * o₁ sc + 100 / t + Θ * Real.sqrt η) := by
  obtain ⟨c₄, h₄⟩ := main_density_estimate_admissible_function_sieve
  obtain ⟨h_witness_20, h₅⟩ := main_structured_bound hS
  obtain ⟨c₆, h₆⟩ := main_sieve_theorem_admissible_function_sieve hS
  refine ⟨c₄ + h_witness_20 + c₆ + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_pl_type _ _ _ _ e f A q _ _ D R o ε S S₁ radius_val k ν Hn J ϖ lam t hH hE ht hSup
    h_witness_70 hqa hqz coordinate_satisfies_H h_m_le_z h_m_le_theta h_sqrt_le_theta_2 h_poly_eval_zero_2 h_fl_apply h_matrix_eq hδr h_main_bound_5 h_main_bound_2 hD0 h_last_hyp_2 h_o_nonneg h_bound_127 hε0 epsilon_minus_one_mem neg_log_finite_place eighth_arg hUT h_smul_collinear h_coord_result hM1
    le_one_2 h5 h_one_le_lo_cubed h_pow_le_pow_48 s
  have h_omega_tends_zero := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have valuation_power_ratio_2 : (10 : ℝ) ^ 6 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) h_omega_tends_zero.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) valuation_power_ratio_2
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have log_ge_one : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) valuation_power_ratio_2
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h3
  have h_log_nonneg_30 : 0 ≤ Real.log sc.T := by linarith
  have h_log_two_le : Real.log 2 ≤ Real.log sc.T :=
    Real.log_le_log (by norm_num) (le_trans (by norm_num) valuation_power_ratio_2)
  have h_defect_lower_bound : 1 ≤ Θ := log_ge_one.trans hE.base_log_T_leq_log_hT
  have hc₄ : c₄ ≤ c₄ + h_witness_20 + c₆ + 1 := by omega
  have h_model_bounded : h_witness_20 ≤ c₄ + h_witness_20 + c₆ + 1 := by omega
  have c6_ne_zero : c₆ ≤ c₄ + h_witness_20 + c₆ + 1 := by omega
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ c' ≤ c₄ + h_witness_20 + c₆ + 1, (c' : ℝ) * Real.log sc.T ≤ ((c₄ + h_witness_20 + c₆ + 1 : ℕ) : ℝ) * Real.log sc.T :=
    fun c' hc' => mul_le_mul_of_nonneg_right (by exact_mod_cast hc') h_log_nonneg_30
  have h_continuous_3 : ∀ c' ≤ c₄ + h_witness_20 + c₆ + 1, sc.T ^ c' ≤ (t : ℝ) := fun c' hc' => (pow_le_pow_right₀ analytic_approx hc').trans ht
  have theta_pos_x : ∀ c' ≤ c₄ + h_witness_20 + c₆ + 1, Θ ^ c' ≤ Θ ^ (c₄ + h_witness_20 + c₆ + 1) := fun c' hc' => pow_le_pow_right₀ h_defect_lower_bound hc'
  have h_tendsto_2 : sc.T ≤ (t : ℝ) := (le_self_pow₀ analytic_approx (by omega)).trans ht
  have height_of_finite_family_nonneg : (0 : ℝ) < t := by linarith
  have norm_le_one_2 : 1 ≤ h := analytic_approx.trans (h_tendsto_2.trans hH.neighborhood_ordering_transitivity)
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := by linarith
  have h_lam_nonneg : 0 ≤ lam := by linarith [hH.group_order_times_T_power_bound]
  have h_varpi_ne_zero := hH.weight_nonneg_x
  have hn_ge_one : 1 ≤ Hn := by
    have hk := hH.cur_k_pow_60_le_T
    obtain ⟨h1, h2⟩ := hH.nodes ⟨0, by omega⟩
    have h_coeff_eq_5 : (1 : ℝ) ≤ (ν ⟨0, by omega⟩ : ℝ) := by exact_mod_cast h1
    linarith
  have log_hn_bound : 0 ≤ Real.log Hn := Real.log_nonneg hn_ge_one
  have h_card_ge_one_3 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have sqrt_card_le : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    have := Real.sqrt_le_sqrt h_card_ge_one_3
    rwa [Real.sqrt_one] at this
  have one_le_s1 : (1 : ℝ) ≤ S₁ := le_trans (by norm_num) h_matrix_eq.h_height_lower_bound_2
  have log_s1_nonneg : 0 ≤ Real.log S₁ := Real.log_nonneg one_le_s1
  have h_log_le_7 : 0 ≤ Real.log S := Real.log_nonneg (le_trans (by norm_num) h_matrix_eq.s_lower_bound_2)
  have h_sqrt_pos : 0 ≤ Real.sqrt (Fintype.card σ * z) * Real.log S₁ := mul_nonneg (Real.sqrt_nonneg _) log_s1_nonneg
  have alg_closed_map := fun α => log_power_of_two_factor_within_log_two e hH.pow_two_is_primrec α
  have place_log_norm_bound : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) coordinate_satisfies_H) h_m_le_z
  have log_term_nonneg_2 : 0 ≤ ((c₄ + h_witness_20 + c₆ + 1 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_log_nonneg_30
  have hG : sc.T ≤ sc.G := sc.t_upper_bound
  have h_maps_to_set : h ≤ sc.G := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions analytic_approx
    have h2 : h * sc.T ≤ (h * sc.T) ^ (c₄ + h_witness_20 + c₆ + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx) (by omega)
    exact h1.trans (h2.trans hE.threshold_bound_5)
  have wronskian_valuation_bounds_2 : (100 : ℝ) ≤ sc.G := le_trans (le_trans (by norm_num) valuation_power_ratio_2) hG
  have energy_bound : energy_estimate_expression sc h η m k₀ k₁ e f A 2 k c₆ Θ lam ε ϖ t ≤
      energy_estimate_expression sc h η m k₀ k₁ e f A 2 k (c₄ + h_witness_20 + c₆ + 1) Θ lam ε ϖ t :=
    mono_in_c_admissible_function_sieve_3 c6_ne_zero h_defect_lower_bound h_lam_nonneg hε0 h_varpi_ne_zero height_bound_with_discriminant_height_and_lattice_definitions
  have energy_nonneg_x : 0 ≤ energy_estimate_expression sc h η m k₀ k₁ e f A 2 k (c₄ + h_witness_20 + c₆ + 1) Θ lam ε ϖ t :=
    main_expression_nonneg (fun π j => (hH.span_abbrev π j).1) hH.h_eta_pos_4 height_bound_with_discriminant_height_and_lattice_definitions (by linarith) h_lam_nonneg hε0 valuation_subring_integral.le
  have s1_pow_log_nonneg : 0 ≤ 100 * S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_log_le_7
  have h_obtain_mid : D ≤ S / 10 ^ 10 := by linarith
  have hRS : R ≤ S₁ / 2 := by linarith
  have k_theta_bound : (k : ℝ) * Θ ^ c₆ * ϖ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (theta_pos_x c₆ c6_ne_zero) (Nat.cast_nonneg k)) h_varpi_ne_zero) le_one_2
  obtain ⟨wi, R', h_bound_65, h_fourth_component_6, p_adic_bound, log_height_rational_bound⟩ := h₆ hH (filter_condition_structure.mono c6_ne_zero hE) (h_continuous_3 c₆ c6_ne_zero) hSup eighth_arg neg_log_finite_place
    (fun α => ⟨by linarith [h_witness_70 α, (alg_closed_map α).1, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat c₆ c6_ne_zero], hqz α, hqa α⟩) coordinate_satisfies_H h_m_le_z h_m_le_theta h_sqrt_le_theta_2 h_poly_eval_zero_2 h_fl_apply h_matrix_eq hδr
    h_main_bound_5 h_main_bound_2 hD0 (le_trans (by linarith) h_last_hyp_2) h_coord_result hM1 (fun v v' => by omega) h_o_nonneg h_bound_127 hε0 epsilon_minus_one_mem k_theta_bound
    (fun α => ⟨by linarith [(h5 α).1, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat c₆ c6_ne_zero], by linarith [(h5 α).2, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat c₆ c6_ne_zero]⟩) h_one_le_lo_cubed
    (fun α => by linarith [h_pow_le_pow_48 α, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat c₆ c6_ne_zero]) hUT s
  have hcell : ∀ α, ∃ ζ : structure_with_cell_distance_bound w sc (e.rescale_modulus 2 q α) (approx_bound_fn h η (construct_energy_bound e h η lam A f) α), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ := by
    intro α
    exact (hSup _ (constructed_energy_bound_satisfies_parameter_constraints hH α)).2 (e.rescale_modulus 2 q α)
      (by linarith [h_witness_70 α, (alg_closed_map α).1])
      (by linarith [neg_log_finite_place α, (alg_closed_map α).2])
  choose ζ' hζ' using hcell
  have h_ceil_bound_10 : (t : ℝ) * sc.G ^ 5 + 2 ≤ ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have h_ceil_bound_18 : ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) ≤ sc.G ^ 7 := by
    have hx : 0 ≤ (t : ℝ) * sc.G ^ 5 := by positivity
    have h1 := Nat.ceil_lt_add_one hx
    have h2 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 :=
      calc (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 :=
            mul_le_mul_of_nonneg_right ((hH.neighborhood_ordering_transitivity).trans h_maps_to_set) (by positivity)
        _ = sc.G ^ 6 := by ring
    have h3 : 100 ≤ sc.G ^ 6 := le_trans wronskian_valuation_bounds_2 (le_self_pow₀ (by linarith) (by norm_num))
    have h5 : sc.G ^ 6 * 2 ≤ sc.G ^ 7 := by
      rw [show sc.G ^ 7 = sc.G ^ 6 * sc.G by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    push_cast
    linarith only [h1, h2, h3, h5]
  have degree_upper_bound : R' ≤ ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 := by
    have h1 : (R' : ℝ) ≤ (t : ℝ) * sc.G ^ 5 := by
      refine p_adic_bound.trans (mul_le_mul_of_nonneg_left ?_ height_of_finite_family_nonneg.le)
      linarith
    have h2 : (R' : ℝ) ≤ ((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ) := h1.trans (by linarith only [h_ceil_bound_10])
    exact_mod_cast h2
  have hrange : R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ (R' : ℝ) / t := by
    rw [le_div_iff₀ height_of_finite_family_nonneg]
    linarith only [h_fourth_component_6, height_of_finite_family_nonneg]
  have almost_every : ∀ v, approximable_by_ball (e.x_implies_M (ν v) s.y) (R' / t) (o + 3 * radius_val) := fun v =>
    monotone_radius_offset (predicate_implies_scaled_inequality_component_bounds (embedding_preserves_admissible_function_sieve e (ν v) h_matrix_eq hqz coordinate_satisfies_H h_main_bound_2 hRS h_obtain_mid s.rat)) hrange le_rfl
  have h_range_subset : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ)) / t := by
    rw [le_div_iff₀ height_of_finite_family_nonneg]
    have hM : (Fintype.card σ : ℝ) ≤ sc.G :=
      place_log_norm_bound.trans ((Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num : (1 / 1000 : ℝ) ≤ 1)).trans
        (by rw [Real.rpow_one]; exact hG))
    have term_pfijol : 2 ≤ sc.G ^ 2 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have field_descent_to_valuation : 2 ≤ sc.G ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have h_comap_aeval : sc.G * Fintype.card σ ≤ sc.G ^ 2 :=
      calc sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left hM (by linarith)
        _ = sc.G ^ 2 := by ring
    have b_mem_m : Real.sqrt (Fintype.card σ) ≤ (Fintype.card σ : ℝ) :=
      calc Real.sqrt (Fintype.card σ) = Real.sqrt (Fintype.card σ) * 1 := by ring
        _ ≤ Real.sqrt (Fintype.card σ) * Real.sqrt (Fintype.card σ) :=
          mul_le_mul_of_nonneg_left sqrt_card_le (Real.sqrt_nonneg _)
        _ = Fintype.card σ := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have h_log_le_g : Real.log sc.T ≤ sc.G := by linarith [Real.log_le_sub_one_of_pos valuation_subring_integral]
    have sl_condition : Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ sc.G * sc.G :=
      mul_le_mul (b_mem_m.trans hM) h_log_le_g h_log_nonneg_30 (by linarith)
    have term_dnwldc : 62 ≤ sc.G ^ 3 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ sc.G) (by norm_num))
    have implication_chain_2 : 61 * sc.G ^ 2 + 1 ≤ sc.G ^ 5 := by
      have z_sub_x_ne_zero := mul_le_mul_of_nonneg_left term_dnwldc (by positivity : (0 : ℝ) ≤ sc.G ^ 2)
      have h_sub_ne_zero : sc.G ^ 2 * sc.G ^ 3 = sc.G ^ 5 := by ring
      have eval_sum_result : sc.G * sc.G = sc.G ^ 2 := by ring
      linarith only [z_sub_x_ne_zero, h_sub_ne_zero, term_pfijol]
    have h7 : (sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1) * (t : ℝ) ≤
        sc.G ^ 5 * t := by
      refine mul_le_mul_of_nonneg_right ?_ height_of_finite_family_nonneg.le
      have eval_sum_result : sc.G * sc.G = sc.G ^ 2 := by ring
      linarith only [h_comap_aeval, implication_chain_2, sl_condition, eval_sum_result]
    linarith only [h7, h_ceil_bound_10]
  have h_delta_nonneg_3 : 0 ≤ radius_val := (div_nonneg zero_le_one (by linarith)).trans h_matrix_eq.delta_lower_bound
  have h_card_ratio_nonneg : 0 ≤ ((Fintype.card σ : ℝ) + 3) / sc.T := div_nonneg (by positivity) valuation_subring_integral.le
  have coord_compatible : ∀ v, approximable_by_ball (e.x_implies_M (ν v) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (s.ζ α).toapproximation_data_field_sieve_construction))
      ((((⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 : ℕ) : ℝ)) / t) (o + 3 * radius_val + (Fintype.card σ + 3) / sc.T) := fun v =>
    monotone_radius_offset (embedding_satisfies e s.ζ s.good (ν v) h_omega_tends_zero place_log_norm_bound) h_range_subset (by linarith)
  have distance_bound_2 := distance_bound_under_embedding hH.inj hH.field_holds_lipschitz_homomorphism_fiber_function wi (by have := hH.cur_k_pow_60_le_T; omega) h_bound_65.2.2 hH.good_regime_t_positive degree_upper_bound
    (fun v => monotone_radius_offset (almost_every v) le_rfl (by linarith)) coord_compatible s.Z_satisfies_relation
  have h_mono_result_4 := h₅ hH (filter_condition_structure.mono h_model_bounded hE) (h_continuous_3 h_witness_20 h_model_bounded) h_m_le_theta hSup h_bound_65 h_ceil_bound_10 h_ceil_bound_18
    (fun α => ⟨by linarith [h_witness_70 α, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h_witness_20 h_model_bounded, Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)],
      by linarith [h_witness_70 α, (alg_closed_map α).1, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h_witness_20 h_model_bounded], hqz α, hqa α⟩) h_m_le_z eighth_arg neg_log_finite_place
    (fun α => ⟨by linarith [(h5 α).1, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h_witness_20 h_model_bounded], by linarith [(h5 α).2, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h_witness_20 h_model_bounded]⟩) h_one_le_lo_cubed
    (fun α => by linarith [h_pow_le_pow_48 α, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h_witness_20 h_model_bounded]) hUT hM1 s.ζ ζ' s.good hζ'
  have h_sum_bound_3 := o_one_upper_bound_via_parameters h_omega_tends_zero h_bound_127 hδr place_log_norm_bound h_tendsto_2
  have theta_pow_le_sc : Θ ^ h_witness_20 * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) ≤
      Θ ^ (c₄ + h_witness_20 + c₆ + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (theta_pos_x h_witness_20 h_model_bounded)
      (add_nonneg (add_nonneg (Real.sqrt_nonneg ϖ) (Real.rpow_nonneg hH.h_eta_pos_4.le _)) (Real.sqrt_nonneg _)))
      (Real.sqrt_nonneg _)
  have tail_sum_nonneg_3 : 0 ≤ o₁ sc := Real.rpow_nonneg valuation_subring_integral.le _
  have hno := mul_le_mul_of_nonneg_left sqrt_card_le tail_sum_nonneg_3
  have h_exists_index : corner_distance_structure (e.box_shift_injective_family hH.inj wi t R' hH.field_holds_lipschitz_homomorphism_fiber_function s.y) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ' α).toapproximation_data_field_sieve_construction)
      ((ε + Θ ^ (c₄ + h_witness_20 + c₆ + 1) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 2 * o₁ sc) * Real.sqrt (Fintype.card σ)) := by
    refine distance_monotone (approximate_transitivity distance_bound_2 h_mono_result_4) ?_
    linarith only [theta_pow_le_sc, h_sum_bound_3, hno]
  refine ⟨wi, R', h_bound_65, h_fourth_component_6, p_adic_bound.trans (mul_le_mul_of_nonneg_left (by linarith) height_of_finite_family_nonneg.le),
    ⟨ζ', hζ', e.box_shift_injective_family hH.inj wi t R' hH.field_holds_lipschitz_homomorphism_fiber_function s.y, predicate_monotone_upper_predicate_height_bounds log_height_rational_bound le_rfl (by linarith) le_rfl, h_exists_index⟩, rfl,
    fun δ hδ => ?_⟩
  exact h₄ hH (filter_condition_structure.mono hc₄ hE) (h_continuous_3 c₄ hc₄) h_m_le_theta hSup h_bound_65 hqz h_m_le_z eighth_arg hUT neg_log_finite_place s.y almost_every hδ

end spectral_character_approximation.canonical_submodule_pair

end
