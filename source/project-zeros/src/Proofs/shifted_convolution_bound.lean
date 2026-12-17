module

public import Proofs.sieve_weighted_measure
public import Proofs.transport_shift_bounds
public import Proofs.zmod_lift_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve)

theorem shifted_convolution_distance_bound_zeta_approximation_and_discrepancy {sc : sieve_parameter_context} {q q' : ℕ} [NeZero q] [NeZero q'] {a : ℕ → ℝ → ℝ≥0}
    (J : w.field_sieve_data sc q a) (J' : w.field_sieve_data sc q' a) {ceiling_of_N : ℕ} (h_n_inl : 1 ≤ ceiling_of_N)
    (hcop : ∀ P ∈ sc.ω.S, Nat.Coprime ceiling_of_N P) {Δ : Type} [Fintype Δ] {c : product_finite_type → Δ} (hc : Loc c)
    (hcard : (Fintype.card Δ : ℝ) ≤ Real.exp sc.T) {X' : product_finite_type → ZMod q'} (hX' : uniform_random_variable X')
    (deriv_cont_on : Indep X' c) (κ : Δ → ℤ) {X : product_finite_type → ZMod q} (hX : uniform_random_variable X)
    (hpr : probability_x (fun o => lift_vec_to_O X o ≠ κ (c o) + ceiling_of_N * lift_vec_to_O X' o) ≤ sc.τ / 4) :
    dist (J.Y X ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c) (J'.Y X' ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c) ≤ 50 * sc.e := by
  have hτ : 0 < sc.τ := sc.tau_positive_2
  have h_res_eq_zero : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have h_ae_nonsingular : sc.ω.weight_exception_sum_bound (1 / 2) fun P =>
      dist (w.A.field_map P (J.Y X) ⊞₂ w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c))
        (w.A.field_map P (J'.Y X') ⊞₂ w.A.field_map P (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant c)) ≤ 2 * sc.e := by
    have n₁ : sc.ω.weight_exception_sum_bound sc.e _ := J.names X hX
    have n₂ : sc.ω.weight_exception_sum_bound sc.e _ := J'.names X' hX'
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω n₁ n₂)
      (by linarith [le_trans sc.linear_log_cubic_bound (one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound)]) ?_
    rintro P hP ⟨h₁, h₂⟩
    have h_diag : (P : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.prime_lower_bound_2 P hP
    obtain ⟨E', proper_analytic_data_20, h_w_surj, h_k_exists_2, -⟩ := field_reduction_single hX' deriv_cont_on (fun _ => (0 : ℤ)) (b := 0)
      (fun _ => by simp) ((P : ℕ) ^ sc.n)
    have h_ratio_bound_2 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ h_res_eq_zero]
      push_cast
      have h_find_spec : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) h_diag _
      linarith only [h_find_spec, J'.hat]
    have coprime_pow : Nat.Coprime ceiling_of_N ((P : ℕ) ^ sc.n) := Nat.Coprime.pow_right _ (hcop P hP)
    obtain ⟨β, h_beta_bound_12⟩ : ∃ β : (ZMod ((P : ℕ) ^ sc.n))ˣ, (β : ZMod ((P : ℕ) ^ sc.n)) = (ceiling_of_N : ZMod _) :=
      ⟨ZMod.unitOfCoprime ceiling_of_N coprime_pow, ZMod.coe_unitOfCoprime ceiling_of_N coprime_pow⟩
    have hb := Indep.rel_update proper_analytic_data_20 h_w_surj (fun _ => Units.mulLeft β)
    have h_lattice_mem : uniform_random_variable (fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω) := hb.1
    have theta_matrix_eq : Indep (fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω) c := hb.2
    obtain ⟨E, h_e_def_3⟩ : ∃ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n),
        E = fun ω => (β : ZMod ((P : ℕ) ^ sc.n)) * E' ω + ((κ (c ω) : ℤ) : ZMod ((P : ℕ) ^ sc.n)) :=
      ⟨_, rfl⟩
    have h_approx_cond_14 := Indep.rel_update proper_analytic_data_20 h_w_surj
      (fun d => (Units.mulLeft β).trans (Equiv.addRight ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))))
    have trunc_error_bound : uniform_random_variable E := by rw [h_e_def_3]; exact h_approx_cond_14.1
    have span_eps_eq_span_h : exceptional_set_density_prop sc.τ E (lift_vec_to_O X) := by
      refine ⟨trunc_error_bound, ?_⟩
      have hsum := modular_update_probability.measure_subadditivity_union (B := fun ω => E' ω ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O X') ω)
        (C := fun ω => lift_vec_to_O X ω ≠ κ (c ω) + ceiling_of_N * lift_vec_to_O X' ω)
        (A := fun ω => E ω ≠ slice_by_fixed_q ((P : ℕ) ^ sc.n) (lift_vec_to_O X) ω) ?_
      · linarith
      · intro ω hB hC hA
        apply hA
        push_neg at hB hC
        simp only [slice_by_fixed_q] at hB ⊢
        rw [h_e_def_3]
        beta_reduce
        rw [hC, hB, h_beta_bound_12]
        push_cast
        ring
    have exceptional_set_density : exceptional_set_density_prop sc.τ E' (lift_vec_to_O X') := ⟨proper_analytic_data_20, by linarith⟩
    have d₁ := h₁ E span_eps_eq_span_h
    have d₂ := h₂ E' exceptional_set_density
    have hcone : w.parallel_set P sc.n a E ⊞₂ kernel_quotient_path_construction (w.A.res P) c = w.parallel_set P sc.n a E' ⊞₂ kernel_quotient_path_construction (w.A.res P) c := by
      simp only [main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
      rw [← (w.core P).localized_construction hc, ← (w.core P).additive_probabilistic_independence_bounds, ← (w.core P).additive_probabilistic_independence_bounds]
      congr 1
      have hs := additive_combinatorics_sieve.Cone.cone_independent_shift_invariance (w.sys P h7) (fun d => ((κ d : ℤ) : ZMod ((P : ℕ) ^ sc.n))) J.iterative_join
        (ϱ := 1) (fun μ _ => J.le_one 0 μ) h_lattice_mem theta_matrix_eq
      have hu := additive_combinatorics_sieve.Cone.cone_unit_scalar_invariance (w.sys P h7) J.iterative_join β proper_analytic_data_20
      simp only [one_smul] at hs
      rw [hu] at hs
      rw [h_e_def_3]
      exact hs
    rw [projection_commutes_with_local_section P hc]
    calc dist (w.A.field_map P (J.Y X) ⊞₂ kernel_quotient_path_construction (w.A.res P) c) (w.A.field_map P (J'.Y X') ⊞₂ kernel_quotient_path_construction (w.A.res P) c)
        ≤ dist (w.A.field_map P (J.Y X) ⊞₂ kernel_quotient_path_construction (w.A.res P) c) (w.parallel_set P sc.n a E ⊞₂ kernel_quotient_path_construction (w.A.res P) c) +
          dist (w.parallel_set P sc.n a E ⊞₂ kernel_quotient_path_construction (w.A.res P) c) (w.A.field_map P (J'.Y X') ⊞₂ kernel_quotient_path_construction (w.A.res P) c) :=
          dist_triangle _ _ _
      _ ≤ (sc.e + 0) + (sc.e + 0) := by
          refine add_le_add (le_trans (op_lipschitz _ _ _ _) ?_) ?_
          · rw [dist_self]; exact add_le_add d₁ le_rfl
          · rw [hcone]
            refine le_trans (op_lipschitz _ _ _ _) ?_
            rw [dist_self, dist_comm]; exact add_le_add d₂ le_rfl
      _ = 2 * sc.e := by ring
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

end spectral_character_approximation.jacobian_chart_compatibility_lifting
