module
public import Proofs.decomposition_strategy_data
public import Proofs.sieve_weighted_measure
public import Proofs.additive_comb_sieve
public import Proofs.transport_shift_bounds
public import Proofs.rational_approx_predicate
public import Proofs.zmod_lift_independence
public import Proofs.cone_construction_properties
public import Proofs.cone_cross_entropy_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {to_onnf_abbrev : Parameters} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem dist_negated_sign_bound (hT : zmod_equidistribution_main.sieve_condition sc) {a : ℕ → ℝ → ℝ≥0} {Q : ℕ} [NeZero Q] (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (J : w.field_sieve_data sc Q a) {B : product_finite_type → ZMod Q} (hB : uniform_random_variable B) :
    dist (J.Y fun o => -B o) (J.Y B) ≤ 100 * sc.e := by
  have hτ : 0 < sc.τ := sc.tau_positive_2
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_polarization : uniform_random_variable fun o => -B o := uniform_random_variable.comp hB (probabilistic_independence_bounds.equiv_is_valid (Equiv.neg (ZMod Q)))
  have hB0 : probability_x (fun o => B o = 0) = 1 / Q := by
    have h := hB.2 0
    rw [ZMod.card] at h
    exact h
  have h_ae_nonsingular : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.A.field_map P (J.Y fun o => -B o)) (w.A.field_map P (J.Y B)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.weight_exception_sum_bound sc.e _ := J.names (fun o => -B o) h_polarization
    have n₂ : sc.ω.weight_exception_sum_bound sc.e _ := J.names B hB
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω n₁ n₂)
      (by linarith [le_trans sc.linear_log_cubic_bound (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    set m : ℕ := (P : ℕ) ^ sc.n with hm
    have hm1 : (1 : ℝ) ≤ m := by
      have : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
      exact_mod_cast this
    have h_m_ne_zero_2 : (m : ℝ) / Q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_log_height_nonneg_2, hm]
      push_cast
      have h_find_spec : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
      linarith only [h_find_spec, J.hat]
    have h_q_ge_one : (1 : ℝ) / Q ≤ sc.τ / 10 := le_trans (div_le_div_of_nonneg_right hm1 h_log_height_nonneg_2.le) h_m_ne_zero_2
    obtain ⟨E, trunc_error_bound, h_coord_pair⟩ := v_mod_p_reduction (m := m) hB
    set c : ZMod m := ((Q : ℤ) : ZMod m) with hc
    have proper_analytic_data_12 : uniform_random_variable fun o => c - E o := uniform_random_variable.comp trunc_error_bound (probabilistic_independence_bounds.equiv_is_valid (Equiv.subLeft c))
    have span_eps_eq_span_h : exceptional_set_density_prop sc.τ E (lift_vec_to_O B) := ⟨trunc_error_bound, by linarith⟩
    have h_ht_bound_2 : exceptional_set_density_prop sc.τ (fun o => c - E o) (lift_vec_to_O fun o => -B o) := by
      refine ⟨proper_analytic_data_12, ?_⟩
      have hsum := modular_update_probability.measure_subadditivity_union (B := fun o => E o ≠ slice_by_fixed_q m (lift_vec_to_O B) o) (C := fun o => B o = 0)
        (A := fun o => c - E o ≠ slice_by_fixed_q m (lift_vec_to_O fun o => -B o) o) ?_
      · rw [hB0] at hsum
        linarith
      · intro o hB' hC hA
        apply hA
        push_neg at hB' hC
        simp only [slice_by_fixed_q, lift_vec_to_O] at hB' ⊢
        rw [ZMod.neg_val, if_neg hC, hB', hc]
        have hle : (B o).val ≤ Q := (ZMod.val_lt (B o)).le
        push_cast [hle]
        ring
    have d₁ := h₁ _ h_ht_bound_2
    have d₂ := h₂ E span_eps_eq_span_h
    have hcone : w.parallel_set P sc.n a (fun o => c - E o) = w.parallel_set P sc.n a E := by
      simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
      congr 1
      have hneg := additive_combinatorics_sieve.Cone.cone_negation_invariance (w.sys P h7) J.iterative_join proper_analytic_data_12
      have norm_sq_eq_3 : uniform_random_variable fun o => -(c - E o) := uniform_random_variable.comp proper_analytic_data_12 (probabilistic_independence_bounds.equiv_is_valid (Equiv.neg (ZMod m)))
      have infimum_related_value := additive_combinatorics_sieve.Cone.cone_lipschitz_bound (w.sys P h7) J.iterative_join (ϱ := 1) (fun μ _ => J.le_one 0 μ) norm_sq_eq_3 trunc_error_bound
      have hdiff : (fun o => -(c - E o) - E o) = fun _ => -c := funext fun o => by ring
      have h_alg_indep_apply : H (fun o => -(c - E o) - E o) = 0 := by
        rw [hdiff]
        refine le_antisymm ?_ (entropy_nonneg_of_random_variable _)
        have h1 := entropy_deterministic_map (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.loc_const ()) (Z' := fun _ : product_finite_type => -c) (fun _ _ _ => rfl)
        have h2 := entropy_upper_bound_log_card (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.loc_const ())
        simp only [Fintype.card_unit, Nat.cast_one, Real.log_one] at h2
        linarith
      rw [h_alg_indep_apply, Real.sqrt_zero, mul_zero] at infimum_related_value
      rw [← hneg]
      exact dist_le_zero.mp infimum_related_value
    calc dist (w.A.field_map P (J.Y fun o => -B o)) (w.A.field_map P (J.Y B))
        ≤ dist (w.A.field_map P (J.Y fun o => -B o)) (w.parallel_set P sc.n a fun o => c - E o) +
          dist (w.parallel_set P sc.n a fun o => c - E o) (w.A.field_map P (J.Y B)) := dist_triangle _ _ _
      _ ≤ sc.e + sc.e := by
          refine add_le_add d₁ ?_
          rw [hcone, dist_comm]; exact d₂
      _ = 2 * sc.e := by ring
  have hc : Loc fun _ : product_finite_type => () := entropy_decomposition_determinant.probabilistic_independence_bounds.modular_update_probability.loc_const ()
  have hH : H (fun _ : product_finite_type => ()) ≤ sc.G := by
    have h1 := entropy_upper_bound_log_card hc
    simp only [Fintype.card_unit, Nat.cast_one, Real.log_one] at h1
    linarith [sc.sc_T_lower_bound, sc.t_upper_bound]
  have hG : 100 ≤ sc.G := le_trans sc.sc_T_lower_bound sc.t_upper_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have he1 : sc.e ≤ 1 := le_trans sc.linear_log_cubic_bound (by rw [div_le_one (by linarith [sc.sc_T_lower_bound])]; linarith [sc.sc_T_lower_bound])
  have hF0 : (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun _ : product_finite_type => ()).step_mean = 0 := (w.A.toadmissible_structure_entropy_decomposition_determinant.F_d_vanishes (kernel_quotient_valid hc)).1
  have hsq : 1 ≤ √sc.G := by rw [Real.one_le_sqrt]; linarith
  have growth_lower_bound : √sc.G ^ 2 = sc.G := Real.sq_sqrt (by linarith)
  have hFa := local_field_predicate_bound w hc hsq he he1 (by rw [growth_lower_bound]; exact hH)
  rw [growth_lower_bound] at hFa
  have hsG : √sc.G ≤ sc.G :=
    calc √sc.G = √sc.G * 1 := by ring
      _ ≤ √sc.G * √sc.G := mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
      _ = sc.G := Real.mul_self_sqrt (by linarith)
  have h_ae_def_condition : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.A.field_map P (J.Y fun o => -B o) ⊞₂ w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun _ : product_finite_type => ()))
        (w.A.field_map P (J.Y B) ⊞₂ w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun _ : product_finite_type => ())) ≤ 2 * sc.e := by
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω h_ae_nonsingular le_rfl ?_
    intro P _ hd
    refine le_trans (op_lipschitz _ _ _ _) ?_
    rw [dist_self, add_zero]
    exact hd
  have key := w.approx_homomorphism_lipschitz_transfer sc (J.approx _ h_polarization) (J.approx B hB) hF0 hFa
    (by rw [le_div_iff₀ he]; linarith only [he1, hG]) (le_of_eq (mul_div_assoc _ _ _)) (by positivity)
    (by linarith only [hsG, hG]) h_ae_def_condition
  rw [W_const_eq_zero, op_zero_right, op_zero_right] at key
  linarith

end spectral_character_approximation.pairing_pattern_structure.cross_modular_distance.distance_entropy_approximation
