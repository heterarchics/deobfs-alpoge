module

public import Proofs.sieve_weighted_measure
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.step_function_partition
public import Proofs.weighted_integral_cone
public import Proofs.additive_sieve_properties
public import Proofs.gauss_sum_bounds
public import Proofs.modular_top_low_lift
public import Proofs.crt_decomposition_equiv
public import Proofs.parameter_refinement_bounds
public import Proofs.step_filtration_coefficients
public import Proofs.carry_overflow_bound
public import Proofs.shifted_convolution_bound
public import Proofs.inner_product_shift_bound
public import Proofs.admissible_density_projection
public import Proofs.independence_factorization

public import Proofs.entropy_sqrt_analytic_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting.surjection_parameter_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.jacobian_chart_compatibility_lifting.entropy_sqrt_analytic_bounds

set_option maxHeartbeats 800000 in
theorem main_inequality_with_surjection (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (q₀ : ℕ) [NeZero q₀], q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → decreasing_truncated_sequence_prop m a → (∀ j μ, a j μ ≤ 1) → g.consistent_weighting a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.pairing_map i) →
    ∀ (s Q : ℕ) [NeZero s] [NeZero Q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ Q → q₀ ^ m * s ≤ Q →
      Real.log Q ≤ sc.T / 2 →
    ∀ (J : w.field_sieve_data sc Q a) (B : product_finite_type → ZMod Q) (X : product_finite_type → ZMod (q₀ ^ m * s)), uniform_random_variable (shifted_pair B X) →
      inner_product_form (J.Y (shift_label B (lift_vec_to_O X))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨h_indicator_exists, h_extra_param_2⟩ := step_function_truncated_indicator.existence_of_dominating_eta hS
  obtain ⟨nat_seq_to_real_seq, hI⟩ := parameter_refinement_inequalities.existence_of_refined_parameters hS (h_indicator_exists + 3) (2 * c₁ + 10) (by omega) (by omega)
  refine ⟨nat_seq_to_real_seq + 4 * (4 * c₁ + 16) + 4, ?_⟩
  intro w sc g hR hG q₀ _ hq₀ mem_iunion_witness l L h_lift_mem_span h_ball_bound_2 a m hm hst padic_val_bound hon hsupp s Q _ _ one_minus_eps_commutes_with_ad h_s_q_le_eta h_log_eq J B X hBX
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨⟨he, term_dkpmwk⟩, hK, k_eta_bound_2, h_bound_122, term_rcuemq, h_beta_lattice, term_vhdacr, volume_real_thin_eq, h_bound_plus_kappa⟩ := hR
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx) h_bound_122
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hRI : main_hypothesis_bundle_main_sieve_estimate nat_seq_to_real_seq sc g := main_hypothesis_bundle_main_sieve_estimate.mono (by omega) ⟨⟨he, term_dkpmwk⟩, hK, k_eta_bound_2, h_bound_122, term_rcuemq, h_beta_lattice, term_vhdacr, volume_real_thin_eq, h_bound_plus_kappa⟩
  have h_g_in_i : (g.β * sc.T) ^ nat_seq_to_real_seq ≤ sc.G := le_trans (pow_le_pow_right₀ h_product_ge_one (by omega)) hG
  obtain ⟨sc', hω, hn, hlo, hY, hT', coroot_commutes_with_other_e, hee, hG', hτ', hR', valuation_bound_5, h_four_beta_le_delta, h_move_eq_2⟩ := hI w sc g hRI h_g_in_i
  have h_q0_ge_two : 2 ≤ q₀ := hq₀.two_le
  have h_q0_ge_one : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
  obtain ⟨k, from_membership, transfer_prop_a⟩ := exists_power_between h_q0_ge_two (A := Real.exp (3 * sc.T / 2))
    (Real.one_le_exp (by linarith))
  have h_growth_bound_8 : sc.T ≤ Real.exp (sc.T / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := sc.T / 2) (by linarith)
    nlinarith
  have h_qk_exp_bound : ((q₀ ^ k : ℕ) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Nat.cast_pow]
    calc (q₀ : ℝ) ^ k ≤ q₀ * Real.exp (3 * sc.T / 2) := transfer_prop_a
      _ ≤ Real.exp (sc.T / 2) * Real.exp (3 * sc.T / 2) :=
          mul_le_mul_of_nonneg_right (mem_iunion_witness.trans h_growth_bound_8) (Real.exp_pos _).le
      _ = Real.exp (2 * sc.T) := by rw [← Real.exp_add]; ring_nf
  have q_two_exists : Real.exp (3 * sc.T / 2) ≤ ((q₀ ^ k : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact from_membership
  have q_pos_3 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have log_q_upper_bound_2 : (Q : ℝ) ≤ Real.exp (sc.T / 2) := by
    rw [← Real.log_le_iff_le_exp q_pos_3]; exact h_log_eq
  have h_weight_bound_12 : (1 : ℝ) ≤ sc.T ^ (nat_seq_to_real_seq + 4 * (4 * c₁ + 16) + 4) := one_le_pow₀ analytic_approx
  have h_q_pow_le_q : (q₀ : ℝ) ^ m ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) h_weight_bound_12) one_minus_eps_commutes_with_ad
  have main_conjunction_third_group_holds : m ≤ k := by
    by_contra hcon
    have h1 : (q₀ : ℝ) ^ k ≤ (q₀ : ℝ) ^ m := pow_le_pow_right₀ h_q0_ge_one (by omega)
    have h2 : Real.exp (sc.T / 2) < Real.exp (3 * sc.T / 2) := Real.exp_lt_exp.2 (by linarith)
    linarith
  have hTT' : sc.T ≤ sc'.T := by rw [hT']; exact le_self_pow₀ analytic_approx (by omega)
  have h_ramsey_bound : 2 * sc.T ≤ sc'.T := by
    rw [hT']
    have h1 : sc.T ^ 2 ≤ sc.T ^ (2 * c₁ + 10) := pow_le_pow_right₀ analytic_approx (by omega)
    nlinarith
  obtain ⟨J', hJ'⟩ := main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w J hω hn hlo hY hTT' hee hG'.ge hτ'.le
    (by rw [hY, hn, hτ']; exact J.hat)
  obtain ⟨h_bounded_2, h_det_unit, hBX⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hBX
  haveI : NeZero (q₀ ^ k) := inferInstance
  obtain ⟨B₂, hB₂, surj_exists⟩ := exists_independent_rename (ZMod (q₀ ^ k)) (Z := shifted_pair B X) (Loc.shifted_pair h_bounded_2.1 h_det_unit.1)
  have pos_def_preserved : uniform_random_variable (shift_label B (lift_vec_to_O X)) ∧ Indep (shift_label B (lift_vec_to_O X)) X := by
    have h := Indep.rel_update h_bounded_2 hBX fun x : ZMod (q₀ ^ m * s) => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
    exact h
  have hL : uniform_random_variable (fun o => B₂ o + (((shift_label B (lift_vec_to_O X) o).val : ℕ) : ZMod (q₀ ^ k))) ∧
      Indep (fun o => B₂ o + (((shift_label B (lift_vec_to_O X) o).val : ℕ) : ZMod (q₀ ^ k))) (shifted_pair B X) := by
    have h := Indep.rel_update hB₂ surj_exists fun z : ZMod Q × ZMod (q₀ ^ m * s) =>
      Equiv.addRight ((((z.1 + ((z.2.val : ℤ) : ZMod Q)).val : ℕ) : ZMod (q₀ ^ k)))
    exact h
  have h_pow_nonneg_14 : 0 < q₀ ^ m := pow_pos hq₀.pos m
  have hU : ∀ o, ((((X o).val / q₀ ^ m : ℕ) : ZMod s)).val = (X o).val / q₀ ^ m := fun o =>
    ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt (X o)))
  have h_x_nonneg : ∀ o, ((((X o).val % q₀ ^ m : ℕ) : ZMod (q₀ ^ m))).val = (X o).val % q₀ ^ m := fun o =>
    ZMod.val_natCast_of_lt (Nat.mod_lt _ h_pow_nonneg_14)
  have hUX : measurable_wrt (fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) X := fun ω ω' h => by simp only [h]
  have h_proper_action_21 : uniform_random_variable (shifted_pair B X) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_bounded_2, h_det_unit, hBX⟩
  have hu : uniform_random_variable (shifted_pair (shifted_pair B X) B₂) := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨h_proper_action_21, hB₂, surj_exists.symm⟩
  have q_pow_ten_ge_two : 2 * q₀ ^ m ≤ Q := by
    have h1 : (2 : ℝ) ≤ sc.T ^ (nat_seq_to_real_seq + 4 * (4 * c₁ + 16) + 4) :=
      le_trans (by linarith) (le_self_pow₀ analytic_approx (by omega))
    have h3 : (2 : ℝ) * q₀ ^ m ≤ Q :=
      calc (2 : ℝ) * q₀ ^ m ≤ sc.T ^ (nat_seq_to_real_seq + 4 * (4 * c₁ + 16) + 4) * q₀ ^ m :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (q₀ : ℝ) ^ m * sc.T ^ (nat_seq_to_real_seq + 4 * (4 * c₁ + 16) + 4) := mul_comm _ _
        _ ≤ Q := one_minus_eps_commutes_with_ad
    exact_mod_cast h3
  obtain ⟨M, subalgebra_from_hypotheses, h_extend_scalars_2, hW⟩ := crt_entropy_invariance.main_approximation_bound_crt_entropy_invariance w h_s_q_le_eta q_pow_ten_ge_two hu _ hU _ h_x_nonneg
  obtain ⟨J₂⟩ := h_move_eq_2 a (q₀ ^ k) J.iterative_join hon padic_val_bound q_two_exists h_qk_exp_bound
  have h_lo_le_hi : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc'.T) := by
    refine h_ball_bound_2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : 1 / sc'.T ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) hTT'
    linarith
  have beta_times_t_ge_one : (1 : ℝ) ≤ g.β * sc'.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta (by linarith)
  have coeff_power_bound : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ (h_indicator_exists * (sc'.n + 1)) ≤ (q₀ : ℝ) ^ k := by
    rw [hY, hn]
    have h1 : (g.β * sc'.T) ^ (h_indicator_exists * (sc.n + 1)) ≤ (g.β * sc'.T) ^ ((h_indicator_exists + 3) * (sc.n + 1)) :=
      pow_le_pow_right₀ beta_times_t_ge_one (Nat.mul_le_mul_right _ (by omega))
    rcases lt_or_ge (sc.Y ^ sc.n) 0 with log_height_nonneg | log_height_nonneg
    · have : sc.Y ^ sc.n * (g.β * sc'.T) ^ (h_indicator_exists * (sc.n + 1)) < 0 :=
        mul_neg_of_neg_of_pos log_height_nonneg (by positivity)
      linarith [pow_pos (show (0 : ℝ) < q₀ by positivity) k]
    calc sc.Y ^ sc.n * (g.β * sc'.T) ^ (h_indicator_exists * (sc.n + 1))
        ≤ sc.Y ^ sc.n * (g.β * sc'.T) ^ ((h_indicator_exists + 3) * (sc.n + 1)) := mul_le_mul_of_nonneg_left h1 log_height_nonneg
      _ ≤ Real.exp (3 * sc.T / 2) := valuation_bound_5
      _ ≤ (q₀ : ℝ) ^ k := from_membership
  have k_le_t_2 : (q₀ : ℝ) ^ k ≤ Real.exp sc'.T := by
    have := h_qk_exp_bound; rw [Nat.cast_pow] at this
    exact this.trans (Real.exp_le_exp.2 h_ramsey_bound)
  obtain ⟨η, is_symm_matrix, h_bound_117, h_symm_matrix⟩ := h_extra_param_2 w sc' g (main_hypothesis_bundle_main_sieve_estimate.mono (by omega) hR') q₀ hq₀ (mem_iunion_witness.trans hTT') l L h_lift_mem_span h_lo_le_hi
    a m (by rw [hn]; exact hm) hst padic_val_bound hon hsupp k main_conjunction_third_group_holds coeff_power_bound k_le_t_2
    (fun η h1 h2 h3 => h_move_eq_2 η (q₀ ^ k) (hn ▸ h1) h2 h3 q_two_exists h_qk_exp_bound)
  have h_q0_2 : (0 : ℝ) < q₀ := by positivity
  have beta_q_bound : 4 * g.β * (Q : ℝ) ≤ (q₀ : ℝ) ^ k :=
    calc 4 * g.β * (Q : ℝ) ≤ 4 * g.β * Real.exp (sc.T / 2) :=
          mul_le_mul_of_nonneg_left log_q_upper_bound_2 (by linarith)
      _ ≤ Real.exp (3 * sc.T / 2) := h_four_beta_le_delta
      _ ≤ (q₀ : ℝ) ^ k := from_membership
  have beta_ne_zero : 0 < g.β := by linarith
  have h_tau_fixed : 4 * (Q : ℝ) ≤ sc.τ * (q₀ : ℝ) ^ k := by
    calc 4 * (Q : ℝ) = g.β⁻¹ * (4 * g.β * Q) := by field_simp
      _ ≤ g.β⁻¹ * (q₀ : ℝ) ^ k := mul_le_mul_of_nonneg_left beta_q_bound (inv_nonneg.2 beta_ne_zero.le)
      _ ≤ sc.τ * (q₀ : ℝ) ^ k := mul_le_mul_of_nonneg_right term_dkpmwk (by positivity)
  have h_pow_ineq_3 : 4 * (q₀ : ℝ) ^ m ≤ sc'.τ * (q₀ : ℝ) ^ k := by
    rw [hτ']; linarith [mul_le_mul_of_nonneg_left h_q_pow_le_q (show (0 : ℝ) ≤ 4 by norm_num)]
  have hN := modular_top_low_decomposition.main_bound_with_lift w main_conjunction_third_group_holds J₂ is_symm_matrix h_bound_117 h_pow_ineq_3 h_symm_matrix subalgebra_from_hypotheses
  have h_comap_eq := funext h_extend_scalars_2
  rw [← h_comap_eq] at hN
  have cont_diff_at := hW (J₂.Y _) (J₂.fix _ hL.1)
  have h_red := main_construction_data_additive_combinatorics_sieve.field_sieve_data.ball_bounds w J₂ hL.1
  set p : ℝ := ((q₀ ^ m : ℕ) : ℝ) / (Q : ℝ) with hp
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ Real.sqrt (Real.binEntropy p) := Real.sqrt_nonneg _
  have he'0 : 0 ≤ sc'.e := sc'.chain_edge_lengths_positive.le
  have h_prod_measure : 0 ≤ sc'.T := by linarith
  have e_prime_nonneg : 0 ≤ 1 / sc'.T + 1000 * sc'.e * sc'.T + 50 * sc'.e * Real.sqrt sc'.T +
      2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) := by positivity
  have h_lift_preserves_pair : inner_product_form (J₂.Y fun o => B₂ o + (((shift_label B (lift_vec_to_O X) o).val : ℕ) : ZMod (q₀ ^ k)))
      (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (shifted_pair B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) B₂)) ≤
      1 / sc'.T + 1000 * sc'.e * sc'.T + 50 * sc'.e * Real.sqrt sc'.T +
        2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) := by
    have h1 : 2 * norm_from_origin (J₂.Y fun o => B₂ o + (((shift_label B (lift_vec_to_O X) o).val : ℕ) : ZMod (q₀ ^ k))) *
        Real.sqrt (Real.binEntropy p) ≤ 2 * (2 * Real.sqrt sc'.T) * Real.sqrt (Real.binEntropy p) :=
      mul_le_mul_of_nonneg_right (by linarith) height_bound_with_discriminant_height_and_lattice_definitions
    linarith only [cont_diff_at, hN, h1]
  have measurable_shift : measurable_wrt (shift_label B (lift_vec_to_O X)) (shifted_pair B X) := fun ω ω' h => by
    have h1 : B ω = B ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    simp only [shift_label, lift_vec_to_O, h1, h2]
  have measurable_shifted_3 : measurable_wrt (shifted_pair B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) (shifted_pair B X) := fun ω ω' h => by
    have h1 : B ω = B ω' := congrArg Prod.fst h
    have h2 : X ω = X ω' := congrArg Prod.snd h
    simp only [shifted_pair, h1, h2]
  have h_measurable_21 : measurable_wrt (shifted_pair (shift_label B (lift_vec_to_O X)) (shifted_pair B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))) (shifted_pair B X) :=
    fun ω ω' h => by
      have h1 := measurable_shift ω ω' h
      have h2 := measurable_shifted_3 ω ω' h
      simp only [shifted_pair] at h1 h2 ⊢
      rw [h1, h2]
  have h_indep_shift : Indep (shift_label B (lift_vec_to_O X)) B₂ := Indep.mono surj_exists.symm measurable_shift (independent_family_measure.indep_self _)
  have hcard : (Fintype.card (ZMod (q₀ ^ k)) : ℝ) ≤ Real.exp sc'.T := by
    rw [ZMod.card]; exact h_qk_exp_bound.trans (Real.exp_le_exp.2 h_ramsey_bound)
  have algebra_map_in_graded_ideal : (Q : ℝ) / ((q₀ ^ k : ℕ) : ℝ) ≤ sc'.τ / 4 := by
    rw [hτ', div_le_div_iff₀ (by rw [Nat.cast_pow]; positivity) (by norm_num), Nat.cast_pow]
    linarith only [h_tau_fixed]
  have hO := carry_overflow_bound.carry_count_bound_carry_overflow_bound hB₂ (V := fun o => (shift_label B (lift_vec_to_O X) o).val) (Q := Q) (fun o => ZMod.val_lt _)
  have hpr : probability_x (fun o => lift_vec_to_O (fun o => B₂ o + (((shift_label B (lift_vec_to_O X) o).val : ℕ) : ZMod (q₀ ^ k))) o ≠
      (fun b : ZMod (q₀ ^ k) => ((b.val : ℕ) : ℤ)) (B₂ o) + ((1 : ℕ) : ℤ) * lift_vec_to_O (shift_label B (lift_vec_to_O X)) o) ≤ sc'.τ / 4 := by
    refine le_trans (le_of_eq ?_) (hO.trans algebra_map_in_graded_ideal)
    congr 1
    funext o
    simp only [lift_vec_to_O, Nat.cast_one, one_mul]
  have hd := jacobian_chart_compatibility_lifting.shifted_convolution_distance_bound_zeta_approximation_and_discrepancy w J₂ J' le_rfl (fun P _ => Nat.coprime_one_left P) hB₂.1 hcard pos_def_preserved.1 h_indep_shift
    (fun b : ZMod (q₀ ^ k) => ((b.val : ℕ) : ℤ)) hL.1 hpr
  have hUV : Indep (shifted_pair B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) B₂ :=
    Indep.mono surj_exists.symm measurable_shifted_3 (independent_family_measure.indep_self _)
  have h_shifted_indep := Indep.mono surj_exists.symm h_measurable_21 (independent_family_measure.indep_self B₂)
  have indep_shifted_6 : Indep (fun o => B₂ o + (((shift_label B (lift_vec_to_O X) o).val : ℕ) : ZMod (q₀ ^ k)))
      (shifted_pair B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) := Indep.mono hL.2 (independent_family_measure.indep_self _) measurable_shifted_3
  have nonneg_product_13 := (indep_conditional_expectation_orthogonality (W := w.A.toadmissible_structure_entropy_decomposition_determinant) indep_shifted_6 (J₂.fix _ hL.1)).2
  have loc_shifted_pair : Loc (shifted_pair B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) := Loc.shifted_pair h_bounded_2.1 (h_det_unit.1.pair_relation_base hUX)
  have h_sub_map_le_sub : H (shifted_pair B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s)) ≤ 2 * sc.T := by
    have h1 := entropy_pair_subadditivity h_bounded_2.1 (h_det_unit.1.pair_relation_base hUX)
    have h2 := entropy_deterministic_map h_det_unit.1 hUX
    have h3 : H B = Real.log Q := by rw [h_bounded_2.H, ZMod.card]
    have h4 : H X ≤ Real.log Q := by
      rw [h_det_unit.H, ZMod.card]
      exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)) (by exact_mod_cast h_s_q_le_eta)
    linarith only [h1, h2, h3, h4, h_log_eq, analytic_approx]
  have special_repr_impl : H B₂ ≤ 2 * sc.T := by
    rw [hB₂.H, ZMod.card, Real.log_le_iff_le_exp (by rw [Nat.cast_pow]; positivity)]
    exact h_qk_exp_bound
  have hΛ : (1 : ℝ) ≤ sc.T ^ (c₁ + 2) := one_le_pow₀ analytic_approx
  have commutator_in_r := jacobian_chart_compatibility_lifting.shift_invariance_bounds.main_inequality_three_families w.A loc_shifted_pair hB₂.1 pos_def_preserved.1.1 hUV h_shifted_indep (J₂.mean _ hL.1) (J'.mean _ pos_def_preserved.1)
    (J'.fix _ pos_def_preserved.1) hΛ e_prime_nonneg h_sub_map_le_sub special_repr_impl hd h_lift_preserves_pair (by rw [nonneg_product_13]; linarith only [e_prime_nonneg])
  have hfin : inner_product_form (J.Y (shift_label B (lift_vec_to_O X))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤
      inner_product_form (J'.Y (shift_label B (lift_vec_to_O X))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))) := by
    rw [hJ']
    have support_subset_x : Indep B fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s) := Indep.mono hBX (independent_family_measure.indep_self _) hUX
    rw [(indep_pair_map_add_and_orthogonal (W := w.A.toadmissible_structure_entropy_decomposition_determinant) support_subset_x).1]
    have h1 := additive_pairing (J.Y (shift_label B (lift_vec_to_O X))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B)
      (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun o => (((X o).val / q₀ ^ m : ℕ) : ZMod s))
    have h2 := (indep_conditional_expectation_orthogonality (W := w.A.toadmissible_structure_entropy_decomposition_determinant) (Indep.mono pos_def_preserved.2 (independent_family_measure.indep_self _) hUX) (J.fix _ pos_def_preserved.1)).2
    linarith only [h1, h2]
  have hp0 : 0 ≤ p := by positivity
  have h_val_le_one_4 : p ≤ (sc.T ^ (4 * (4 * c₁ + 16)))⁻¹ := by
    have h_continuous_3 : sc.T ^ (4 * (4 * c₁ + 16)) ≤ sc.T ^ (nat_seq_to_real_seq + 4 * (4 * c₁ + 16) + 4) :=
      pow_le_pow_right₀ analytic_approx (by omega)
    have hm : (q₀ : ℝ) ^ m * sc.T ^ (4 * (4 * c₁ + 16)) ≤ Q :=
      le_trans (mul_le_mul_of_nonneg_left h_continuous_3 (by positivity)) one_minus_eps_commutes_with_ad
    rw [hp, Nat.cast_pow, div_le_iff₀ q_pos_3, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hm
  have hnum := analytic_bound_with_binomial_entropy (cF := h_indicator_exists) h_sc_lower_bound hT' coroot_commutes_with_other_e hp0 h_val_le_one_4
  linarith only [hfin, commutator_in_r, hnum]

end spectral_character_approximation.jacobian_chart_compatibility_lifting.surjection_parameter_bound
