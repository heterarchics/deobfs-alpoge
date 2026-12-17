module
public import Proofs.crt_measure_norm_bounds
public import Proofs.weighted_sum_distance_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {scaled_ker_projection : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → CoefficientData g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.field_sieve_data sc scaled_ker_projection (q α) (S α).iterative_join}
  {p : transcendental_witness L} {s : σ → ℝ} {cS : ℕ}

theorem sieve_weighted_sum_lower_bound_field_galois_approximation (ST : auxiliary_structure_for_main_construction w sc g scaled_ker_projection S hi q J p s cS)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) {z : ℝ} (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (Y' : ∀ α, saturation_set → uniform_ball w.D (ST.D α * ST.h ^ 2)) (hY' : ∀ α, proper_analytic_action_data (Y' α))
    (W : saturation_set → ∀ α, uniform_ball w.D (ST.h * ST.D α)) (B : partition_block) (hB : B.Is W) :
    -(∑ α, s α * single_weight_integral_sum sc.n (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.scale_params_2.e * sc.T ^ 2)) ≤
      fin_sum_inclusion (w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) Y') (B.neg_2 w.W) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hs0 : ∀ α, 0 ≤ s α := fun α => (hs α).elim (fun h => h.ge)
    (fun h => le_trans (div_nonneg g.beta_pos_x.le (by linarith)) h.1)
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
  have hc : w.supported_by_K_only ≤ ST.scale_params_2.T := by
    have eval_sum_result : w.supported_by_K_only ^ 10 ≤ sc.T ^ 3 := ST.h_sc_conditions.2.2.2.2 ▸ ST.param_constraints.2.2.2
    rw [ST.t_eq_two_sc_t.2.2.2.2]
    by_contra hlt
    push_neg at hlt
    have h_ramsey_bound : (0 : ℝ) ≤ 2 * sc.T := by linarith
    have hlt' : (2 * sc.T) ^ 10 < w.supported_by_K_only ^ 10 := pow_lt_pow_left₀ hlt h_ramsey_bound (by norm_num)
    have h1 : sc.T ^ 3 ≤ sc.T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : sc.T ^ 10 ≤ (2 * sc.T) ^ 10 := pow_le_pow_left₀ (by linarith) (by linarith) 10
    linarith
  have hk : Setoid.ker W = B.projection_2 := hB
  have htop : B.top w.W = gamma_condition w.W W := by
    rw [partition_block.top, gamma_condition, hk]
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T ^ 3 * sc.T ^ 41 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
  have hfac : ∀ α, (Fintype.card w.D : ℝ) * Real.log ((ST.h : ℝ) * ST.D α) ≤ sc.T := by
    intro α
    have hpos : (0 : ℝ) < (ST.h : ℝ) * ST.D α := by
      have h1 : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ST.h)
      have h2 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.D α))
      positivity
    have hle : (ST.h : ℝ) * ST.D α ≤ q α :=
      calc (ST.h : ℝ) * ST.D α = (ST.h * ST.D α) * 1 := by ring
        _ ≤ (ST.h * ST.D α) * (sc.T ^ 3 * sc.T ^ 41) := by gcongr
        _ = sc.T ^ 3 * ST.h * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.q_lower_bound_2 α
    have nonvanishing_log_representation := Real.log_le_log hpos hle
    have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_left nonvanishing_log_representation hd).trans ((hq α).trans hz)
  have hcard : Real.log (Fintype.card (∀ α, uniform_ball w.D (ST.h * ST.D α))) ≤ Fintype.card σ * sc.T := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_prod, Nat.cast_pow, Nat.cast_mul]
    rw [Real.log_prod]
    · calc ∑ α, Real.log (((ST.h : ℝ) * ST.D α) ^ Fintype.card w.D)
            = ∑ α, (Fintype.card w.D : ℝ) * Real.log ((ST.h : ℝ) * ST.D α) := by
              refine Finset.sum_congr rfl fun α _ => ?_
              rw [Real.log_pow]
        _ ≤ ∑ _α : σ, sc.T := Finset.sum_le_sum fun α _ => hfac α
        _ = Fintype.card σ * sc.T := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · intro α _
      exact pow_ne_zero _ (mul_ne_zero (by exact_mod_cast NeZero.ne ST.h) (by exact_mod_cast NeZero.ne (ST.D α)))
  have h_volume_ne_top : p_adic_norm_formula (B.top w.W) ^ 2 ≤ ST.scale_params_2.T ^ 2 := by
    rw [htop, norm_sq_W_eq_H hB.unit_avoidance_subset, ST.t_eq_two_sc_t.2.2.2.2]
    calc _ ≤ Real.log (Fintype.card (∀ α, uniform_ball w.D (ST.h * ST.D α))) := entropy_upper_bound_log_card hB.unit_avoidance_subset
      _ ≤ Fintype.card σ * sc.T := hcard
      _ ≤ sc.T * sc.T := by gcongr
      _ ≤ (2 * sc.T) ^ 2 := by nlinarith
  have key := w.lower_bound_evaluation_at_basis ST.is_special_element_def hc hs' Y' hY' B h_volume_ne_top
  have hsum : ∑ α, (((s α).toNNReal : ℝ≥0) : ℝ) * single_weight_integral_sum ST.scale_params_2.n
        (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) =
      ∑ α, s α * single_weight_integral_sum sc.n (weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) := by
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Real.coe_toNNReal _ (hs0 α), ST.t_eq_two_sc_t.2.1]
  have eventually_property_c_at_top : (Fintype.card σ : ℝ) * s₀ * (100 * ST.scale_params_2.e * ST.scale_params_2.T ^ 2) =
      Fintype.card σ * s₀ * (400 * ST.scale_params_2.e * sc.T ^ 2) := by
    rw [ST.t_eq_two_sc_t.2.2.2.2]; ring
  rw [hsum, eventually_property_c_at_top] at key
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
