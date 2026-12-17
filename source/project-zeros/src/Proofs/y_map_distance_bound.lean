module

public import Proofs.zmod_sieve_equidistribution
public import Proofs.shear_matrix_equidistribution
public import Proofs.transport_shift_bounds
public import Proofs.error_amplification_sieve
public import Proofs.entropy_sqrt_inequalities
public import Proofs.zmod_lift_independence
public import Proofs.modular_measure_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.zmod_equidistribution_main.distance_bounds_composed_maps

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q Q Q' : ℕ} [NeZero q] [NeZero Q] [NeZero Q'] {a g : ℕ → ℝ → ℝ≥0}

theorem y_map_distance_bound {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (J : w.field_sieve_data sc m₁ a) (J' : w.field_sieve_data sc m₂ a)
    {Δ : Type} [Fintype Δ] {c : product_finite_type → Δ} (hc : Loc c) (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T)
    {X' : product_finite_type → ZMod m₂} (hX' : uniform_random_variable X') (deriv_cont_on : Indep X' c) (κ : Δ → ℤ) {X : product_finite_type → ZMod m₁} (hX : uniform_random_variable X)
    {τ₀ : ℝ} (h_tau0_nonneg : 2 * τ₀ + 2 * sc.τ ≤ 1 / 2) (hpr : probability_x (fun o => lift_vec_to_O X o ≠ κ (c o) + lift_vec_to_O X' o) ≤ τ₀) :
    dist (J.Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c) (J'.Y X' ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c) ≤
      22 * sc.e + 4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := by
  have hτ : 0 < sc.τ := sc.tau_positive_2
  have tau0_nonneg : 0 ≤ τ₀ := le_trans (modular_update_probability.nonneg_modular_update_probability _) hpr
  have zero_character_bounded_denominator : (0 : ℝ) < m₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₁)
  have h_res_eq_zero : (0 : ℝ) < m₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m₂)
  have h_ae_nonsingular : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.A.field_map P (J.Y X) ⊞₂ w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c))
        (w.A.field_map P (J'.Y X') ⊞₂ w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c)) ≤
          2 * sc.e + 4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T := by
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
    have h_find_spec : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ (by positivity) h_diag _
    have integrality_iff_real_cast : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / m₁ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ zero_character_bounded_denominator]
      linarith only [h_find_spec, J.hat]
    have h_ratio_bound_2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / m₂ ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_res_eq_zero]
      linarith only [h_find_spec, J'.hat]
    obtain ⟨E', proper_analytic_data_20, h_w_surj, h_k_exists_2, -⟩ := field_reduction_single hX' deriv_cont_on (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    obtain ⟨E'', h_inclusion_matrix⟩ := v_mod_p_reduction (m := (P : ℕ) ^ sc.n) hX
    obtain ⟨E, h_e_def_3⟩ : ∃ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) := ⟨_, rfl⟩
    have trunc_error_bound : uniform_random_variable E := by
      rw [h_e_def_3]
      exact (Indep.rel_update proper_analytic_data_20 h_w_surj fun d => Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))).1
    have span_eps_eq_span_h : probability_x (fun ω => E ω ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O X) ω) ≤ sc.τ / 10 + τ₀ := by
      have hsum := modular_update_probability.measure_subadditivity_union (B := fun ω => E' ω ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O X') ω)
        (C := fun ω => lift_vec_to_O X ω ≠ κ (c ω) + lift_vec_to_O X' ω)
        (A := fun ω => E ω ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O X) ω) ?_
      · linarith
      · intro ω hB hC hA
        apply hA
        push_neg at hB hC
        simp only [slice_by_fixed_q] at hB ⊢
        rw [h_e_def_3]
        beta_reduce
        rw [hC, hB]
        push_cast
        ring
    have h_mul_ne_zero_2 : probability_x (fun ω => E'' ω ≠ E ω) ≤ 2 * τ₀ + 2 * sc.τ := by
      have := exceptional_set_density_prop.disagreement_bound_field_sieve_construction h_inclusion_matrix (⟨trunc_error_bound, span_eps_eq_span_h⟩ : exceptional_set_density_prop (sc.τ / 10 + τ₀) E (lift_vec_to_O X))
      linarith
    have d₁ := h₁ E'' ⟨h_inclusion_matrix.1, by linarith [h_inclusion_matrix.2]⟩
    have d₂ := h₂ E' ⟨proper_analytic_data_20, by linarith⟩
    have derivation_lift_to_poly := w.dist_bound_nearby_mod_p P J.iterative_join J.le_one h_inclusion_matrix.1 trunc_error_bound h_mul_ne_zero_2 h_tau0_nonneg h_remaining_assumption
    have hcone : w.parallel_set P sc.n a E ⊞₂ kernel_quotient_path_construction (w.A.res P) c = w.parallel_set P sc.n a E' ⊞₂ kernel_quotient_path_construction (w.A.res P) c := by
      simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
      rw [← (w.core P).localized_construction hc, ← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds]
      congr 1
      rw [h_e_def_3]
      have := additive_combinatorics_sieve.Cone.cone_independent_shift_invariance (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.iterative_join
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) proper_analytic_data_20 h_w_surj
      simpa only [one_smul] using this
    rw [projection_commutes_with_local_section P hc]
    have t₁ : dist (w.A.field_map P (J.Y X) ⊞₂ kernel_quotient_path_construction (w.A.res P) c) (w.parallel_set P sc.n a E'' ⊞₂ kernel_quotient_path_construction (w.A.res P) c) ≤
        sc.e + 0 := by
      refine le_trans (op_lipschitz _ _ _ _) ?_
      rw [dist_self]
      exact add_le_add d₁ le_rfl
    have t₂ : dist (w.parallel_set P sc.n a E'' ⊞₂ kernel_quotient_path_construction (w.A.res P) c) (w.parallel_set P sc.n a E ⊞₂ kernel_quotient_path_construction (w.A.res P) c) ≤
        4 * entropy_growth_bound (2 * τ₀ + 2 * sc.τ) sc.T + 0 := by
      refine le_trans (op_lipschitz _ _ _ _) ?_
      rw [dist_self]
      exact add_le_add derivation_lift_to_poly le_rfl
    have t₃ : dist (w.parallel_set P sc.n a E ⊞₂ kernel_quotient_path_construction (w.A.res P) c) (w.A.field_map P (J'.Y X') ⊞₂ kernel_quotient_path_construction (w.A.res P) c) ≤
        sc.e + 0 := by
      rw [hcone]
      refine le_trans (op_lipschitz _ _ _ _) ?_
      rw [dist_self, dist_comm]
      exact add_le_add d₂ le_rfl
    have t := dist_triangle4 (w.A.field_map P (J.Y X) ⊞₂ kernel_quotient_path_construction (w.A.res P) c) (w.parallel_set P sc.n a E'' ⊞₂ kernel_quotient_path_construction (w.A.res P) c)
      (w.parallel_set P sc.n a E ⊞₂ kernel_quotient_path_construction (w.A.res P) c) (w.A.field_map P (J'.Y X') ⊞₂ kernel_quotient_path_construction (w.A.res P) c)
    linarith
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

theorem y_map_distance_two_over_T (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (log_q_bound_6 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : sieve_condition sc) (torsion_character_quotient_representation : w.field_sieve_data sc Q a) (h_approximation_conditions_2 : w.field_sieve_data sc Q' a) {W : product_finite_type → ZMod Q'}
    {B : product_finite_type → ZMod Q} {X : product_finite_type → ZMod q} (proper_analytic_action_15 : uniform_random_variable fun o => (W o, (B o, X o))) :
    dist (h_approximation_conditions_2.Y (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W)
      (torsion_character_quotient_representation.Y (fun o => B o + ((X o).val : ZMod Q)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant W) ≤ 2 / sc.T := by
  classical
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_degree_bound_3 : (0 : ℝ) < Q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q')
  have t_plus_s1_ne : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ (by linarith)
  have h_mem_3 : q ≤ Q := by
    have : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (Nat.cast_nonneg q) t_plus_s1_ne).trans hQ
    exact_mod_cast this
  have h_transpose_mul_inv : Q ≤ Q' := by
    have : (Q : ℝ) ≤ Q' := (le_mul_of_one_le_right (Nat.cast_nonneg Q) t_plus_s1_ne).trans hQ'
    exact_mod_cast this
  have hp : uniform_random_variable (shifted_pair W (fun o => (B o, X o))) := proper_analytic_action_15
  obtain ⟨h_unique_2, h_proper_action_21, h_surj_4⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hp
  have hp₂ : uniform_random_variable (shifted_pair B X) := h_proper_action_21
  obtain ⟨h_bounded_2, -, h_indep_pair_18⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hp₂
  have deriv_u_eq_one : uniform_random_variable fun o => B o + ((X o).val : ZMod Q) := by
    have := (Indep.rel_update h_bounded_2 h_indep_pair_18 fun x : ZMod q => Equiv.addRight ((x.val : ℕ) : ZMod Q)).1
    simpa using this
  have h_proper_analytic_14 : uniform_random_variable fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q') := by
    have := (Indep.rel_update h_unique_2 h_surj_4 fun r : ZMod Q × ZMod q =>
      Equiv.addRight (((r.2.val : ℕ) : ZMod Q') + ((r.1.val : ℕ) : ZMod Q'))).1
    simpa [add_assoc] using this
  have hVW : Indep (fun o => B o + ((X o).val : ZMod Q)) W := by
    refine (Indep.mono h_surj_4 (fun ω ω' e => e) ?_).symm
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    simp only [e.1, e.2]
  have hcard : (Fintype.card (ZMod Q') : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _
    calc (Q' : ℝ) = Real.exp (Real.log Q') := (Real.exp_log h_degree_bound_3).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (log_q_bound_6.trans h1)
  have hpr : probability_x (fun o => lift_vec_to_O (fun o => W o + ((X o).val : ZMod Q') + ((B o).val : ZMod Q')) o ≠
      ((W o).val : ℤ) + lift_vec_to_O (fun o => B o + ((X o).val : ZMod Q)) o) ≤ (q : ℝ) / Q + (Q : ℝ) / Q' := by
    have h₁ := modular_arithmetic_and_measure_bounds.measure_large_value_bound h_bounded_2 q
    have h₂ := modular_arithmetic_and_measure_bounds.measure_large_value_bound h_unique_2 Q
    refine le_trans (modular_update_probability.measure_subadditivity_union (B := fun o => Q ≤ (B o).val + q) (C := fun o => Q' ≤ (W o).val + Q) ?_)
      (add_le_add h₁ h₂)
    intro o hB hC hA
    apply hA
    push_neg at hB hC
    have hx := (X o).val_lt
    have e₁ : (((X o).val : ℕ) : ZMod Q).val = (X o).val := ZMod.val_natCast_of_lt (by omega)
    have e₂ : (B o + (((X o).val : ℕ) : ZMod Q)).val = (B o).val + (X o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₁]; omega), e₁]
    have e₃ : (((X o).val : ℕ) : ZMod Q').val = (X o).val := ZMod.val_natCast_of_lt (by omega)
    have e₄ : (((B o).val : ℕ) : ZMod Q').val = (B o).val := ZMod.val_natCast_of_lt (by omega)
    have e₅ : (W o + (((X o).val : ℕ) : ZMod Q')).val = (W o).val + (X o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₃]; omega), e₃]
    have e₆ : (W o + (((X o).val : ℕ) : ZMod Q') + (((B o).val : ℕ) : ZMod Q')).val =
        (W o).val + (X o).val + (B o).val := by
      rw [ZMod.val_add_of_lt (by rw [e₅, e₄]; omega), e₅, e₄]
    simp only [lift_vec_to_O]
    rw [e₆, e₂]
    push_cast
    ring
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / sc.T := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r ≤ 1 / 100 := by rw [hr]; exact one_div_le_one_div_of_le (by norm_num) h_sc_lower_bound
  have two_r_t_eq_rho : r * sc.T = 1 := by rw [hr]; field_simp
  have house_pow_le_pow_house : ∀ k : ℕ, (sc.T ^ k)⁻¹ = r ^ k := fun k => by rw [hr, one_div, inv_pow]
  have comm_cond : (q : ℝ) / Q ≤ r ^ 10 := by
    rw [← house_pow_le_pow_house, div_le_iff₀ h_log_height_nonneg_2]
    calc (q : ℝ) = q * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
      _ ≤ Q * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = (sc.T ^ 10)⁻¹ * Q := mul_comm _ _
  have alg_indep_result : (Q : ℝ) / Q' ≤ r ^ 10 := by
    rw [← house_pow_le_pow_house, div_le_iff₀ h_degree_bound_3]
    calc (Q : ℝ) = Q * sc.T ^ 10 * (sc.T ^ 10)⁻¹ := by field_simp
      _ ≤ Q' * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hQ' (by positivity)
      _ = (sc.T ^ 10)⁻¹ * Q' := mul_comm _ _
  have r_pow_le : r ^ 10 ≤ r ^ 8 := pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num)
  have h_r_pow_bound : r ^ 8 ≤ r ^ 2 / 6 := by
    have reduction_coordinate_height_dichotomy : r ^ 6 ≤ r := pow_le_of_le_one hr0.le (by linarith) (by norm_num)
    have : r ^ 8 = r ^ 6 * r ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos hr0 2]
  have he : sc.e ≤ r := by rw [hr]; exact sc.linear_log_cubic_bound
  have h_ramification_tower : sc.e / sc.T ≤ r ^ 2 := by
    rw [div_eq_mul_one_div, ← hr, sq]
    exact mul_le_mul_of_nonneg_right he hr0.le
  have h_tendsto_5 : sc.τ ≤ r ^ 8 := by
    have h1 := sc.tau_le_bound_2
    have h2 : (sc.e / sc.T) ^ 4 ≤ (r ^ 2) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le) h_ramification_tower 4
    have h3 : (r ^ 2) ^ 4 = r ^ 8 := by ring
    linarith
  have h_tau_im_pos : 0 < sc.τ := sc.tau_positive_2
  set x := 2 * ((q : ℝ) / Q + (Q : ℝ) / Q') + 2 * sc.τ with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h_x_le_pow8 : x ≤ 6 * r ^ 8 := by rw [hx]; linarith
  have hx2 : x ≤ r ^ 2 := by linarith
  have hxh : x ≤ 1 / 2 := by nlinarith [pow_pos hr0 2]
  have hsx : √x ≤ r := by
    calc √x ≤ √(r ^ 2) := Real.sqrt_le_sqrt hx2
      _ = r := Real.sqrt_sq hr0.le
  have h_prod_ne_zero : x * sc.T ≤ √x := by
    have h_valuation_bound_5 := Real.sqrt_nonneg x
    calc x * sc.T = √x * (√x * sc.T) := by rw [← mul_assoc, Real.mul_self_sqrt hx0]
      _ ≤ √x * (r * sc.T) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsx valuation_subring_integral.le) h_valuation_bound_5
      _ = √x := by rw [two_r_t_eq_rho, mul_one]
  have hf := entropy_linear_bound_under_constraints hx0 (u := 2 * r ^ 2) (by positivity) hxh
    (by nlinarith [pow_pos hr0 8]) h_prod_ne_zero
  have h_e2_nonneg : sc.e ≤ r ^ 20 := by
    have h := hT.2.2
    rw [show (-20 : ℝ) = ((-20 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
      show (20 : ℤ) = ((20 : ℕ) : ℤ) by norm_num, zpow_natCast, house_pow_le_pow_house] at h
    exact h
  have e2_intertwining : sc.e ≤ r ^ 2 := h_e2_nonneg.trans (pow_le_pow_of_le_one hr0.le (by linarith) (by norm_num))
  have key := y_map_distance_bound h_approximation_conditions_2 torsion_character_quotient_representation h_unique_2.1 hcard deriv_u_eq_one hVW (fun d : ZMod Q' => (d.val : ℤ)) h_proper_analytic_14
    (τ₀ := (q : ℝ) / Q + (Q : ℝ) / Q') (by rw [← hx]; linarith) hpr
  rw [← hx] at key
  have h_ramsey_bound : 2 / sc.T = 2 * r := by rw [hr]; ring
  rw [h_ramsey_bound]
  nlinarith [pow_pos hr0 2]

end spectral_character_approximation.zmod_equidistribution_main.distance_bounds_composed_maps

