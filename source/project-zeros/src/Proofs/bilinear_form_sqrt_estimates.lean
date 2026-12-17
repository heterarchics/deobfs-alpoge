module
public import Proofs.smooth_element_existence
public import Proofs.weighted_integral_cone
public import Proofs.cone_divergence_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.bilinear_form_and_sqrt_sum_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context}

theorem bilinear_form_scalar_mul_bilinear_form_and_sqrt_sum_estimates (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    weighted_integral_sum_additive_combinatorics_sieve n (c • a) (c • a) = (c : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve n a a := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem lt_one_bilinear_form_and_sqrt_sum_estimates (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) : zmod_equidistribution_main.sieve_decay_power sc 5 < 1 := by
  unfold zmod_equidistribution_main.sieve_decay_power
  have eval_sum_result : (1 : ℝ) < 10 ^ 5000 := one_lt_pow₀ (by norm_num) (by norm_num)
  have hT : 1 < sc.T := lt_of_lt_of_le eval_sum_result eval2_homogeneous_scaling_compatible_embedding_lifting.1
  exact Real.rpow_lt_one_of_one_lt_of_neg hT (by norm_num)

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m : ℕ} {Q Q' : ℕ} [NeZero Q] [NeZero Q']

theorem main_inequality_estimate_bilinear_form_and_sqrt_sum_estimates (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (v : option_int_type) (boolean_component_weight : ∀ u : ℤ, v = some u → |u| ≤ 2) (ρ₀ : ℝ≥0)
    (hρ : (m : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (m + 1) → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.field_sieve_data sc Q (g α)) (hQ : 3 ^ m * (m + 1) * (Q' : ℝ) * sc.T ^ 10 ≤ Q)
    (hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q') (nonvanishing_log_representation : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : product_finite_type → ∀ _ : Φ × Fin (m + 1), ZMod Q') (hX : uniform_random_variable X) :
    Real.sqrt (∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n (g α) (g α)) -
        zmod_equidistribution_main.sieve_decay_power sc 5 ≤
      norm_from_origin ((sieve_equidistribution.indicator_map (fun _ => Q') v ρ₀ (sieve_equidistribution.scaled_zmod_module (Q := fun _ => Q) ρ₀ J)).Y X) := by
  have h_approx_cond_14 := sieve_equidistribution.main_sieve_estimate_sieve_equidistribution (Q := fun _ => Q) (Q' := fun _ => Q') eval2_homogeneous_scaling_compatible_embedding_lifting v boolean_component_weight ρ₀ hρ J
    (fun α => (J α).iterative_join) (fun α => (J α).le_one) (fun _ _ => hQ) (fun _ => hQ') (fun _ => nonvanishing_log_representation) hnm
  obtain ⟨P, h_weighted_homog_sum, hP⟩ := prime_weight_structure.weight_exception_sum_bound.exists sc.ω (h_approx_cond_14 X hX) (lt_one_bilinear_form_and_sqrt_sum_estimates eval2_homogeneous_scaling_compatible_embedding_lifting)
  have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P h_weighted_homog_sum
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hlo : sc.lo ≤ (P : ℝ) := (sc.scaled_component_has P h_weighted_homog_sum).1
  have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P h_weighted_homog_sum).2
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have hτ1 : sc.τ ≤ 1 := by
    have h1 := sc.tau_le_bound_2
    have he : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith [sc.linear_log_cubic_bound, (div_le_one (by linarith : (0 : ℝ) < sc.T)).2 (by linarith : (1 : ℝ) ≤ sc.T)]
    have he0 : 0 ≤ sc.e / sc.T := div_nonneg sc.chain_edge_lengths_positive.le (by linarith)
    exact h1.trans (pow_le_one₀ he0 he)
  have h_find_spec : ((P : ℕ) ^ sc.n : ℝ) ≤ sc.Y ^ sc.n :=
    pow_le_pow_left₀ (by positivity) h_diag _
  have h_q_prime_pos_2 : (0 : ℝ) < Q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q')
  have scaled_inequality : ((P : ℕ) ^ sc.n : ℝ) * sc.T ≤ sc.τ * Q' := by
    have : 0 ≤ sc.Y ^ sc.n * sc.T := by
      have : 0 ≤ sc.Y := le_trans (by positivity) h_diag
      positivity
    nlinarith [mul_le_mul_of_nonneg_right h_find_spec (by linarith : (0 : ℝ) ≤ sc.T)]
  have integrality_iff_real_cast : (P : ℕ) ^ sc.n ≤ Q' := by
    have h : ((P : ℕ) ^ sc.n : ℝ) ≤ Q' := by
      have h_tau_2 : sc.τ * Q' ≤ Q' := by nlinarith
      have hP0 : (0 : ℝ) ≤ (P : ℕ) ^ sc.n := by positivity
      nlinarith
    exact_mod_cast h
  have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, trunc_error_bound, h_coord_pair⟩ := independent_mod_reduction (q := fun _ : Φ × Fin (m + 1) => Q') (X := fun α o => X o α)
    hX (m := (P : ℕ) ^ sc.n) (fun _ => integrality_iff_real_cast)
  have h_nilpotent_3 : ∀ α, probability_x (fun o => E α o ≠ slice_by_fixed_q _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T := by
    intro α
    refine (h_coord_pair α).trans ?_
    rw [div_le_div_iff₀ h_q_prime_pos_2 (by linarith)]
    exact_mod_cast scaled_inequality
  have hd := hP (fun o α => E α o) trunc_error_bound h_nilpotent_3
  have hnt := smooth_element_existence (w := w) P h7 sc.n (sieve_equidistribution.scaled_weight_family ρ₀ g) (fun φ i => ?_) (fun o α => E α o) trunc_error_bound v
  rotate_left
  · exact additive_combinatorics_sieve.galois_sieve_regularity.cone_scalar_mul_invariant (J (φ, i)).iterative_join _
  rw [← entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4 P]
  have gram_det_result : ∑ φ, cone_pairing_sum (P : ℕ) sc.n (sieve_equidistribution.scaled_weight_family ρ₀ g φ) (sieve_equidistribution.scaled_weight_family ρ₀ g φ) =
      ∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n (g α) (g α) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun φ _ => ?_
    unfold cone_pairing_sum sieve_equidistribution.scaled_weight_family
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : ∀ j μ, ((((m - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)) j μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
      intro j μ h
      refine (J (φ, i)).supp j μ ?_
      intro h0
      apply h
      simp [h0]
    rw [cone_eq w.rational_linear_map_integrality hlo hs hs, bilinear_form_scalar_mul_bilinear_form_and_sqrt_sum_estimates]
  rw [gram_det_result] at hnt
  have hsq : Real.sqrt (∑ α, ((((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀ : ℝ≥0) : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n (g α) (g α)) =
      norm_from_origin ((w.core P).core_morphism_map (sieve_equidistribution.conditional_main_term (w := w) P sc.n (sieve_equidistribution.scaled_weight_family ρ₀ g) (fun o α => E α o) v)) := by
    rw [← hnt, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)]
  rw [hsq]
  have distance_triangle_ineq := dist_triangle ((w.core P).core_morphism_map (sieve_equidistribution.conditional_main_term (w := w) P sc.n (sieve_equidistribution.scaled_weight_family ρ₀ g) (fun o α => E α o) v))
    (w.A.field_map P ((sieve_equidistribution.indicator_map (fun _ => Q') v ρ₀ (sieve_equidistribution.scaled_zmod_module (Q := fun _ => Q) ρ₀ J)).Y X)) 0
  rw [dist_comm] at hd
  unfold norm_from_origin
  linarith

end spectral_character_approximation.main_sieve_estimate.block_matrix_cone_estimates.bilinear_form_and_sqrt_sum_estimates
