module

public import Proofs.surjection_inequality_bound
public import Proofs.approximation_modulus_split
public import Proofs.entropy_sqrt_analytic_bounds
public import Proofs.weighted_integral_cone
public import Proofs.gauss_sum_bounds
public import Proofs.measure_convolution_sieve
public import Proofs.additive_sieve_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

set_option maxHeartbeats 800000 in
theorem modular_decay_bound (hS : uniform_nonempty_property) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → decreasing_truncated_sequence_prop m a → (∀ j μ, a j μ ≤ 1) → g.consistent_weighting a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.pairing_map i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q →
    ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 →
    ∀ (J : w.field_sieve_data sc Q a) (B : product_finite_type → ZMod Q) (X : product_finite_type → ZMod q), uniform_random_variable (shifted_pair B X) →
      inner_product_form (J.Y (shift_label B (lift_vec_to_O X))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨pi_form_sum, hE⟩ := surjection_parameter_bound.main_inequality_with_surjection hS (c₁ + 1)
  refine ⟨pi_form_sum + 4 * (c₁ + 5) + 2, ?_⟩
  intro w sc g hR hG q₀ hq₀ mem_iunion_witness l L h_lift_mem_span h_ball_bound_2 a m hm hst padic_val_bound hon hsupp q _ hq Q _ hQ h_log_eq J B X hBX
  haveI : NeZero q₀ := ⟨hq₀.ne_zero⟩
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have hc : 4 * (c₁ + 5) + 1 ≤ pi_form_sum + 4 * (c₁ + 5) + 2 := by omega
  have h_weight_bound_12 : (1 : ℝ) ≤ sc.T ^ (pi_form_sum + 4 * (c₁ + 5) + 2) := one_le_pow₀ analytic_approx
  have pos_power_term : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_diff_at_3 : (q₀ : ℝ) ^ m ≤ q := le_trans (le_mul_of_one_le_right (by positivity) h_weight_bound_12) hq
  have h_q_in_omega_set : q₀ ^ m ≤ q := by exact_mod_cast h_diff_at_3
  have hs0 : 0 < q / q₀ ^ m := Nat.div_pos h_q_in_omega_set (pow_pos hq₀.pos m)
  haveI : NeZero (q / q₀ ^ m) := ⟨hs0.ne'⟩
  obtain ⟨X', h_proper_analytic_36, h_crt_encoding⟩ := modulus_approximation_decomposition.density_selection_theorem (d := q₀ ^ m) (s := q / q₀ ^ m) h_q_in_omega_set rfl hBX
  have h_mem_3 : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right pos_power_term.le (one_le_pow₀ analytic_approx)) hQ
  have h_s_q_le_eta : q₀ ^ m * (q / q₀ ^ m) ≤ Q := by
    have : q₀ ^ m * (q / q₀ ^ m) ≤ q := Nat.mul_div_le q (q₀ ^ m)
    have hq' : q ≤ Q := by exact_mod_cast h_mem_3
    omega
  have one_minus_eps_commutes_with_ad : ((q₀ ^ m : ℕ) : ℝ) * sc.T ^ pi_form_sum ≤ Q := by
    rw [Nat.cast_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by omega)) (by positivity)) (hq.trans h_mem_3)
  have homogeneous_form_eval_diophantine_approximation_main_2 := hE w sc g (main_hypothesis_bundle_main_sieve_estimate.mono (by omega) hR)
    (le_trans (pow_le_pow_right₀ (by
      obtain ⟨⟨-, -⟩, -, -, h_bound_122, -⟩ := hR
      have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx) h_bound_122
      exact one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx) (by omega)) hG)
    q₀ hq₀ mem_iunion_witness l L h_lift_mem_span h_ball_bound_2 a m hm hst padic_val_bound hon hsupp (q / q₀ ^ m) Q (by rw [← Nat.cast_pow]; exact one_minus_eps_commutes_with_ad) h_s_q_le_eta
    h_log_eq J B X' h_proper_analytic_36
  obtain ⟨h_bounded_2, h_det_unit, h_indep_pair_18⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hBX
  obtain ⟨-, h_circle_map_eq, h_prob_indep_12⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 h_proper_analytic_36
  have hY := (Indep.rel_update h_bounded_2 h_indep_pair_18 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have hY' := (Indep.rel_update h_bounded_2 h_prob_indep_12 fun x : ZMod (q₀ ^ m * (q / q₀ ^ m)) =>
    Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have he := hR.1.1
  have h_pow_le_pow_54 : (sc.T ^ (4 * (c₁ + 5) + 1)) ≤ sc.T ^ (pi_form_sum + 4 * (c₁ + 5) + 2) := pow_le_pow_right₀ analytic_approx (by omega)
  have h_matrix_analytic : (sc.T ^ (pi_form_sum + 4 * (c₁ + 5) + 2))⁻¹ ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ :=
    inv_anti₀ (by positivity) h_pow_le_pow_54
  have h_tau0_nonneg : ((q₀ ^ m : ℕ) : ℝ) / q ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ := by
    refine le_trans ?_ h_matrix_analytic
    rw [Nat.cast_pow, div_le_iff₀ pos_power_term, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hq
  have hK1 : (1 : ℝ) ≤ sc.T ^ (4 * (c₁ + 5) + 1) := one_le_pow₀ analytic_approx
  have q_div_q_le_quarter : ((q₀ ^ m : ℕ) : ℝ) / q ≤ 1 / 4 := by
    refine h_tau0_nonneg.trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (le_trans h_sc_lower_bound (le_self_pow₀ analytic_approx (by omega))))
  have h_destructured_2 : probability_x (fun ω => lift_vec_to_O (shift_label B (lift_vec_to_O X)) ω ≠ lift_vec_to_O (shift_label B (lift_vec_to_O X')) ω) ≤ ((q₀ ^ m : ℕ) : ℝ) / q := by
    refine le_trans (additive_combinatorics_sieve.monotone_additive_combinatorics_sieve_4 fun ω h => ?_) h_crt_encoding
    intro hc
    apply h
    simp only [lift_vec_to_O, shift_label] at hc ⊢
    rw [hc]
  have hdist := main_construction_data_additive_combinatorics_sieve.field_sieve_data.dist_bound_with_small_disagreement w J J hY hY' q_div_q_le_quarter h_destructured_2
  have log_lead_exists : norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) ≤ Real.sqrt sc.T := by
    have := additive_combinatorics_sieve.character_sum_log_bound w.A.toadmissible_structure_entropy_decomposition_determinant h_bounded_2 (fun x => x) (T := sc.T) (by linarith)
    simpa using this
  have hab := cross_inner_product_approx (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) (J.Y (shift_label B (lift_vec_to_O X))) (J.Y (shift_label B (lift_vec_to_O X')))
  rw [inner_symm_normed_cone_structure (kernel_quotient_path_construction _ _) (J.Y _), inner_symm_normed_cone_structure (kernel_quotient_path_construction _ _) (J.Y _)] at hab
  have moller_character_formula : 0 ≤ dist (J.Y (shift_label B (lift_vec_to_O X))) (J.Y (shift_label B (lift_vec_to_O X'))) := dist_nonneg
  have hmul := mul_le_mul log_lead_exists hdist moller_character_formula (Real.sqrt_nonneg _)
  have homogeneous_component_preserved_under_move := (le_abs_self _).trans hab
  have h_all_e_in_k2 : sc.e ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega)))
  have he0 : 0 ≤ sc.e := sc.chain_edge_lengths_positive.le
  have obtain_result_2 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [sc.linear_log_cubic_bound, one_div_le_one_div_of_le (by norm_num) analytic_approx]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_le_bound_2
      _ ≤ sc.e / sc.T := pow_le_of_le_one h0 h1 (by norm_num)
      _ ≤ sc.e := div_le_self he0 analytic_approx
  have hx0 : 0 ≤ 2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ := by
    have := sc.tau_positive_2; positivity
  have hxK : 2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ := by
    have h1 : sc.e ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ := he.trans h_matrix_analytic
    have h2 : (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ = (sc.T ^ (4 * (c₁ + 5)))⁻¹ * sc.T⁻¹ := by
      rw [pow_succ, mul_inv]
    have h3 : sc.T⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) h_sc_lower_bound
    have h4 : 0 ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ := by positivity
    have h5 : (sc.T ^ (4 * (c₁ + 5)))⁻¹ * sc.T⁻¹ ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ * (1 / 100) :=
      mul_le_mul_of_nonneg_left h3 h4
    linarith
  have hnum := entropy_sqrt_analytic_bounds.sqrt_bound_with_error_terms h_sc_lower_bound he0 h_all_e_in_k2 hx0 hxK
  calc inner_product_form (J.Y (shift_label B (lift_vec_to_O X))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B)
      ≤ inner_product_form (J.Y (shift_label B (lift_vec_to_O X'))) (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) +
        norm_from_origin (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B) * dist (J.Y (shift_label B (lift_vec_to_O X))) (J.Y (shift_label B (lift_vec_to_O X'))) := by linarith [homogeneous_component_preserved_under_move]
    _ ≤ (sc.T ^ (c₁ + 1))⁻¹ + Real.sqrt sc.T * (20 * sc.e + 20 * entropy_growth_bound (2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ) sc.T) :=
        add_le_add homogeneous_form_eval_diophantine_approximation_main_2 hmul
    _ ≤ (sc.T ^ c₁)⁻¹ := hnum

end spectral_character_approximation.jacobian_chart_compatibility_lifting
