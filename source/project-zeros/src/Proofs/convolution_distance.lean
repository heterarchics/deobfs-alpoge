module

public import Proofs.sieve_weighted_measure
public import Proofs.transport_shift_bounds
public import Proofs.zmod_lift_independence
public import Proofs.error_amplification_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.convolution_distance

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve)

theorem convolution_distance_bound {sc : sieve_parameter_context} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc q a) (J' : w.field_sieve_data sc q' a) {Δ : Type} [Fintype Δ] {c : product_finite_type → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : product_finite_type → ZMod q'} (hX' : uniform_random_variable X')
    (deriv_cont_on : Indep X' c) (κ : Δ → ℤ) {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) {τ₀ : ℝ} (h_tau0_nonneg : τ₀ + sc.τ ≤ 1 / 2)
    (hpr : probability_x (fun o => lift_vec_to_O X o ≠ κ (c o) + lift_vec_to_O X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c) (J'.Y X' ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c) ≤
      50 * sc.e + 4 * entropy_growth_bound (τ₀ + sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.tau_positive_2
  have h_res_eq_zero : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_ae_nonsingular : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.A.field_map P (J.Y X) ⊞₂ w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c))
        (w.A.field_map P (J'.Y X') ⊞₂ w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c)) ≤ 2 * sc.e + 4 * entropy_growth_bound (τ₀ + sc.τ) sc.T := by
    have n₁ : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
    have n₂ : sc.ω.weight_exception_sum_bound sc.e _ := J'.names X' hX'
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω n₁ n₂)
      (by linarith [le_trans sc.linear_log_cubic_bound (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have h_remaining_assumption : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 h_diag) (Nat.cast_nonneg _)).trans sc.log_bound_34
    obtain ⟨E', proper_analytic_data_20, h_w_surj, h_k_exists_2, -⟩ := field_reduction_single hX' deriv_cont_on (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have h_ratio_bound_2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_res_eq_zero]
      push_cast
      have h_find_spec : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
      linarith only [h_find_spec, J'.hat]
    obtain ⟨E, h_e_def_3⟩ : ∃ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have h_approx_cond_14 := Indep.rel_update proper_analytic_data_20 h_w_surj (fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n)))
    have trunc_error_bound : uniform_random_variable E := by rw [h_e_def_3]; exact h_approx_cond_14.1
    have span_eps_eq_span_h : exceptional_set_density_prop (sc.τ / 10) E (fun o => κ (c o) + lift_vec_to_O X' o) := by
      refine ⟨trunc_error_bound, ?_⟩
      refine le_trans (modular_update_probability.entropy_monotone_in_event (A := fun ω => E ω ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (fun o => κ (c o) + lift_vec_to_O X' o) ω)
        (B := fun ω => E' ω ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O X') ω) fun ω hA hB => hA ?_) (by linarith)
      simp only [slice_by_fixed_q] at hB ⊢
      rw [h_e_def_3]
      beta_reduce
      rw [hB]
      push_cast
      ring
    obtain ⟨E₀, h_disjoint_surj_4⟩ := J.extension_existence_modulus w hX P hP
    have det_w_nonzero : exceptional_set_density_prop (sc.τ / 10 + τ₀) E₀ (fun o => κ (c o) + lift_vec_to_O X' o) := exceptional_set_density_prop.parameter_addition h_disjoint_surj_4 hpr
    have kernel_nonzero_2 : probability_x (fun ω => E₀ ω ≠ E ω) ≤ τ₀ + sc.τ := (exceptional_set_density_prop.disagreement_bound_field_sieve_construction det_w_nonzero span_eps_eq_span_h).trans (by linarith)
    have hcf := w.dist_bound_nearby_mod_p P J.iterative_join J.le_one (exceptional_set_density_prop.unit_interval_measure h_disjoint_surj_4) trunc_error_bound kernel_nonzero_2 h_tau0_nonneg h_remaining_assumption
    have exceptional_set_density : exceptional_set_density_prop sc.τ E' (lift_vec_to_O X') := ⟨proper_analytic_data_20, by linarith⟩
    have d₁ := h₁ E₀ (exceptional_set_density_prop.mono h_disjoint_surj_4 (by linarith))
    have d₂ := h₂ E' exceptional_set_density
    have hcone : w.parallel_set P sc.n a E ⊞₂ kernel_quotient_path_construction (w.A.res P) c = w.parallel_set P sc.n a E' ⊞₂ kernel_quotient_path_construction (w.A.res P) c := by
      simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
      rw [← (w.core P).localized_construction hc, ← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds]
      congr 1
      have hs := additive_combinatorics_sieve.Cone.cone_independent_shift_invariance (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.iterative_join
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) proper_analytic_data_20 h_w_surj
      simp only [one_smul] at hs
      rw [h_e_def_3]
      exact hs
    rw [projection_commutes_with_local_section P hc]
    calc dist (w.A.field_map P (J.Y X) ⊞₂ kernel_quotient_path_construction (w.A.res P) c) (w.A.field_map P (J'.Y X') ⊞₂ kernel_quotient_path_construction (w.A.res P) c)
        ≤ dist (w.A.field_map P (J.Y X) ⊞₂ kernel_quotient_path_construction (w.A.res P) c) (w.parallel_set P sc.n a E₀ ⊞₂ kernel_quotient_path_construction (w.A.res P) c) +
          dist (w.parallel_set P sc.n a E₀ ⊞₂ kernel_quotient_path_construction (w.A.res P) c) (w.parallel_set P sc.n a E ⊞₂ kernel_quotient_path_construction (w.A.res P) c) +
          dist (w.parallel_set P sc.n a E ⊞₂ kernel_quotient_path_construction (w.A.res P) c) (w.A.field_map P (J'.Y X') ⊞₂ kernel_quotient_path_construction (w.A.res P) c) :=
          dist_triangle4 _ _ _ _
      _ ≤ (sc.e + 0) + (4 * entropy_growth_bound (τ₀ + sc.τ) sc.T + 0) + (sc.e + 0) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · refine le_trans (op_lipschitz _ _ _ _) ?_
            rw [dist_self]; exact add_le_add d₁ le_rfl
          · refine le_trans (op_lipschitz _ _ _ _) ?_
            rw [dist_self]; exact add_le_add hcf le_rfl
          · rw [hcone]
            refine le_trans (op_lipschitz _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e + 4 * entropy_growth_bound (τ₀ + sc.τ) sc.T := by ring
  have hH : H c ≤ sc.G := by
    have h1 := entropy_upper_bound_log_card hc
    have h2 : Real.log (Fintype.card Δ) ≤ sc.T := by
      rcases Nat.eq_zero_or_pos (Fintype.card Δ) with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]; linarith [sc.sc_T_lower_bound]
      · calc Real.log (Fintype.card Δ) ≤ Real.log (Real.exp sc.T) :=
              Real.log_le_log (by exact_mod_cast h0) hcard
          _ = sc.T := Real.log_exp _
    linarith [sc.t_upper_bound]
  have hG : 100 ≤ sc.G := le_trans sc.sc_T_lower_bound sc.t_upper_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 := le_trans sc.linear_log_cubic_bound (by rw [div_le_one (by linarith [sc.sc_T_lower_bound])]; linarith [sc.sc_T_lower_bound])
  have hF0 : (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c).step_mean = 0 := (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have growth_lower_bound : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := local_field_predicate_bound w hc hsq he he1 (by rw [growth_lower_bound]; exact hH)
  rw [growth_lower_bound] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have key := w.approx_homomorphism_lipschitz_transfer sc (J.approx X hX) (J'.approx X' hX') hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_ae_nonsingular
  linarith

end spectral_character_approximation.zmod_equidistribution_main.convolution_distance
