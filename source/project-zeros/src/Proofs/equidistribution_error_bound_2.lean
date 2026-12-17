module
public import Proofs.box_lift_integral_sums
public import Proofs.modular_approximation_bounds
public import Proofs.outer_measure_shift
public import Proofs.rational_approximation_existence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.global_zeta_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.matrix_word_data

theorem exponent_comparison_bound {s G T R₁ D₁ L : ℝ} {c₁ c : ℕ} (hs1 : 1 ≤ s) (hG : 100 ≤ G) (analytic_approx : 1 ≤ T)
    (r_one_le_g_pow7 : R₁ ≤ G ^ 7) (obtain_extra_2 : D₁ = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 2) (h_ring_mem : 0 ≤ R₁)
    (hc : 100 * (c₁ + 15) ≤ c) (hΛ : (s * G * T) ^ c ≤ L) : (s * (R₁ + D₁ + 1) * T) ^ 100 ≤ L := by
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G := by linarith
  obtain ⟨Y, h_y_def_3⟩ : ∃ Y : ℝ, Y = s * G * T := ⟨_, rfl⟩
  rw [← h_y_def_3] at hΛ
  have hsG : G ≤ s * G := le_mul_of_one_le_left (by positivity) hs1
  have h_mul_le_8 : s * G ≤ s * G * T := le_mul_of_one_le_right (by positivity) analytic_approx
  have h_r_bound_le_qy : (100 : ℝ) ≤ Y := by rw [h_y_def_3]; linarith
  have log_height_nonneg : (1 : ℝ) ≤ Y := by linarith
  obtain ⟨M, h_def_7⟩ : ∃ M : ℝ, M = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) + 2 := ⟨_, rfl⟩
  have h_g_one_2 : G ^ 2 ≤ G ^ 7 := pow_le_pow_right₀ wronskian_valuation_bounds_2 (by norm_num)
  have pow_lower_bound_2 : (1 : ℝ) ≤ G ^ 7 := one_le_pow₀ wronskian_valuation_bounds_2
  have hc0 : (0 : ℝ) ≤ ((c₁ + 2 : ℕ) : ℝ) + 3 := by positivity
  have omega1_relation : 0 ≤ M := by rw [h_def_7]; positivity
  have h1 : R₁ + D₁ + 1 ≤ M * G ^ 7 := by
    have hD : D₁ ≤ 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 7 := by
      rw [obtain_extra_2]; gcongr
    have e1 : M * G ^ 7 = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 7 + 2 * G ^ 7 := by rw [h_def_7]; ring
    rw [e1]; linarith
  have h_intro_44 : s ≤ s ^ 7 := le_self_pow₀ hs1 (by norm_num)
  have aw_sq_bound : T ≤ T ^ 7 := le_self_pow₀ analytic_approx (by norm_num)
  have h2 : s * (R₁ + D₁ + 1) * T ≤ M * Y ^ 7 := by
    have e1 : Y ^ 7 = s ^ 7 * G ^ 7 * T ^ 7 := by rw [h_y_def_3]; ring
    rw [e1]
    have hs0 : 0 ≤ s := by linarith
    have valuation_subring_integral : 0 ≤ T := by linarith
    calc s * (R₁ + D₁ + 1) * T ≤ s * (M * G ^ 7) * T := by gcongr
      _ = M * (s * G ^ 7 * T) := by ring
      _ ≤ M * (s ^ 7 * G ^ 7 * T ^ 7) := by gcongr
  have h3 : M ≤ Y ^ (c₁ + 8) := by
    have hb := one_add_mul_le_pow (a := (99 : ℝ)) (by norm_num) (c₁ + 5)
    have e2 : (1 + 99 : ℝ) = 100 := by norm_num
    rw [e2] at hb
    have lam_ge_hundred : (100 : ℝ) ^ (c₁ + 8) = 100 ^ 3 * 100 ^ (c₁ + 5) := by ring
    have term_gitmxf : (100 : ℝ) ^ (c₁ + 8) ≤ Y ^ (c₁ + 8) := pow_le_pow_left₀ (by norm_num) h_r_bound_le_qy _
    have h4 : M ≤ (100 : ℝ) ^ (c₁ + 8) := by
      rw [lam_ge_hundred, h_def_7]; push_cast at hb ⊢; linarith
    linarith
  have h_log_height_nonneg_4 : 0 ≤ s * (R₁ + D₁ + 1) * T := by
    have : 0 ≤ D₁ := by rw [obtain_extra_2]; positivity
    have hs0 : 0 ≤ s := by linarith
    have valuation_subring_integral : 0 ≤ T := by linarith
    positivity
  have h4 : s * (R₁ + D₁ + 1) * T ≤ Y ^ (c₁ + 15) := by
    have h_pow_lt_one : (0 : ℝ) ≤ Y ^ 7 := by positivity
    calc s * (R₁ + D₁ + 1) * T ≤ M * Y ^ 7 := h2
      _ ≤ Y ^ (c₁ + 8) * Y ^ 7 := by gcongr
      _ = Y ^ (c₁ + 15) := by rw [← pow_add]
  calc (s * (R₁ + D₁ + 1) * T) ^ 100 ≤ (Y ^ (c₁ + 15)) ^ 100 := by gcongr
    _ = Y ^ (100 * (c₁ + 15)) := by rw [← pow_mul, mul_comm]
    _ ≤ Y ^ c := pow_le_pow_right₀ log_height_nonneg hc
    _ ≤ L := hΛ

open Classical in
theorem polynomial_nonvanishing_eventually (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} (e : root_continuity_and_factorization Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (Q α) (st α))
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) →
    ∀ {H : ℝ}, 1 ≤ H → (∀ v, (|ν v| : ℝ) ≤ H) → Real.log H ≤ sc.T ^ (1 / 100 : ℝ) →
    H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) →
    ∀ σ' : ℝ≥0, 1 ≤ σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, good_point_condition_predicate_height_bounds ν (s, 1) → (|s| : ℝ) ≤ H → sc.e ≤ (sc.T ^ c)⁻¹ →
    ∀ B : product_finite_type → Box Q, uniform_random_variable B →
      sc.ω.weight_exception_sum_bound (1 / 8) (fun P =>
        ∀ E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), valid_modular_assignment sc.τ E (fun α => lift_vec_to_O fun o => B o α) →
          (Function.Injective fun v => ((ν v : ℤ) : algebraic_closure_zmod P)) → (∀ v, (((s - ν v : ℤ)) : algebraic_closure_zmod P) ≠ 0) →
          ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F,
            (∀ v, z (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P)) =
              σ' • (w.parallel_set P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω +
                  ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo ()) ω) ⊞₂
                w.parallel_set P sc.n (st (e.lo ())) (E (e.lo ())))) →
            dist (w.A.field_map P ((to_multilinear_map hν (s, 1) σ' R fun v =>
                lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y B))
              (((k : ℝ≥0) * σ')⁻¹ • limit_of_frobenius_twists (P : ℕ)
                (Finset.univ.image fun v => (((ν v : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) z
                (((s : ℤ) : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) ≤
              (sc.T ^ c₁)⁻¹ + 20 / σ') := by
  classical
  obtain ⟨combined_param, hA⟩ := outer_measure_and_shift_bounds.main_approximation_existence_outer_measure_and_shift_bounds (c₁ + 2)
  refine ⟨max combined_param (100 * (c₁ + 30)), ?_⟩
  intro c hc σ _ _ w sc e Q _ st J k ν hν k_at_least_three h_length_bound_2 H hH diff_helper log_bound_30 hQ σ' hσ' hΛ R hR1 valuation_compat s hs h_exp_bound_35 he B hB
  have hermitian_matrix_eq : combined_param ≤ c := le_trans (le_max_left _ _) hc
  have h_support_ge_100_2 : 100 * (c₁ + 30) ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := by linarith
  have hs1 : (1 : ℝ) ≤ (σ' : ℝ) := by exact_mod_cast hσ'
  have hs0 : (0 : ℝ) < (σ' : ℝ) := by linarith
  have h_symplectic_invariance : sc.T ^ (1 / 100 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  set o : ℝ := (sc.T ^ (c₁ + 2))⁻¹ with h_submodule_base_change
  have iterated_tower_bounds_2 : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have h_t_pow_le_3 : sc.T ^ 2 ≤ sc.T ^ (c₁ + 2) := pow_le_pow_right₀ analytic_approx (by omega)
  have h_weight_bound_12 : (1 : ℝ) ≤ sc.T ^ c₁ := one_le_pow₀ analytic_approx
  have h_o_nonneg : 0 ≤ o := by positivity
  have o_le_inv_t_sq : o ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (by positivity) h_t_pow_le_3
  have h_inv_sq_bound : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by rw [one_div]; exact inv_anti₀ (by norm_num) iterated_tower_bounds_2
  have h_eq_image : o ≤ 1 := by linarith
  have val_one_implies_zero : 4 * o ≤ (sc.T ^ c₁)⁻¹ := by
    have h1 : o = (sc.T ^ c₁)⁻¹ * (sc.T ^ 2)⁻¹ := by rw [h_submodule_base_change, pow_add, mul_inv]
    have h2 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    rw [h1]; nlinarith
  have hA' := fun v => hA c hermitian_matrix_eq e J (u := ν v) hH (diff_helper v) hQ he B hB
  set R₁ : ℝ := ((R : ℝ) - 4) / σ' - o with h_r1_def
  set D₁ : ℝ := 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * sc.G ^ 2 with def_d_one
  have h_ball_bound_2 : (σ' : ℝ) * (R₁ + o) = R - 4 := by
    rw [show R₁ + o = ((R : ℝ) - 4) / σ' by rw [h_r1_def]; ring]; field_simp
  have h_implication : sc.G ≤ sc.G ^ 4 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
  have implication_chain_2 : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
  have prop_preserved_equiv : sc.G ^ 5 - 2 ≤ ((R : ℝ) - 4) / σ' := by
    rw [le_div_iff₀ hs0]; nlinarith
  have g_plus_one_le_r : 2 * sc.G + 1 ≤ R₁ := by
    have : 100 * sc.G ≤ sc.G ^ 5 := by nlinarith
    rw [h_r1_def]; nlinarith
  have r_one_le : 1 ≤ R₁ := by linarith
  have h_d1_nonneg : 0 ≤ D₁ := by positivity
  have r_ge_four : (0 : ℝ) ≤ (R : ℝ) - 4 := by
    have hsG : sc.G ^ 5 ≤ (σ' : ℝ) * sc.G ^ 5 := le_mul_of_one_le_left (by positivity) hs1
    have h5 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ wronskian_valuation_bounds_2 (by norm_num)
    linarith
  have r_one_le_g_pow7 : R₁ ≤ sc.G ^ 7 := by
    have : ((R : ℝ) - 4) / σ' ≤ (R : ℝ) - 4 := div_le_self r_ge_four hs1
    rw [h_r1_def]; linarith
  have k_le_t_2 : (k : ℝ) ≤ sc.T := h_length_bound_2.trans h_symplectic_invariance
  have h_log_le_sc : Real.log H ≤ sc.T := log_bound_30.trans h_symplectic_invariance
  have sigma_prime_bound : (σ' : ℝ) * (R₁ + o) + 4 ≤ R := by linarith
  have h_r_le_sigma : (R : ℝ) ≤ σ' * (R₁ + o) + 5 := by linarith
  have h_ring_mem : 0 ≤ R₁ := by linarith
  obtain ⟨r, -, hr1, norm_inv_two_real_le_one⟩ := spectral_character_approximation.canonical_submodule_pair.approximation_bounds.approximation_existence_entropy_density_box_inequalities (w := w) (sc := sc) (Γ := Box Q)
    (by omega : 0 < k) k_le_t_2 hν hH diff_helper h_log_le_sc hs ⟨by simpa using h_exp_bound_35, by simpa using hH⟩ hσ' r_one_le h_d1_nonneg h_o_nonneg h_eq_image
    sigma_prime_bound h_r_le_sigma (exponent_comparison_bound hs1 (hT.trans h_ideal_gen_prop) analytic_approx r_one_le_g_pow7 def_d_one h_ring_mem (by omega) hΛ) (fun v => lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)) B hB
    (fun v => (hA' v).1 R₁ D₁ g_plus_one_le_r (by rw [def_d_one]))
  have hM := sc.ω.weight_condition_finset_sum Finset.univ (fun _ => o) _ (fun v _ => (hA' v).2)
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω norm_inv_two_real_le_one hM) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have unit_ball_eq_one : (k : ℝ) * o ≤ 1 / 100 := by
      have h1 : (k : ℝ) * o ≤ sc.T * (sc.T ^ 2)⁻¹ := by
        have : (0 : ℝ) ≤ k := by positivity
        calc (k : ℝ) * o ≤ sc.T * o := by gcongr
          _ ≤ sc.T * (sc.T ^ 2)⁻¹ := by gcongr
      have h2 : sc.T * (sc.T ^ 2)⁻¹ = sc.T⁻¹ := by
        field_simp
      have h3 : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
      linarith
    have h_one_in_sup : 1 / sc.T ≤ 1 / 100 := by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    linarith
  · intro P _ hP E hE hinj h_sum_bound_5 z hz
    obtain ⟨hP1, hP2⟩ := hP
    have hsn : ∀ v, ((s : ℤ) : algebraic_closure_zmod P) ≠ ((ν v : ℤ) : algebraic_closure_zmod P) := by
      intro v h
      apply h_sum_bound_5 v
      push_cast
      rw [h, sub_self]
    have log_bound_8 := hP1 hinj ((s : ℤ) : algebraic_closure_zmod P) hsn (by simp) _ z hz
    have boolean_component_weight : ∀ v, dist (w.A.field_map P ((lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y B))
          (w.parallel_set P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
            E (e.lo ()) ω) ⊞₂ w.parallel_set P sc.n (st (e.lo ())) (E (e.lo ()))) +
          |(w.parallel_set P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
            E (e.lo ()) ω) ⊞₂ w.parallel_set P sc.n (st (e.lo ())) (E (e.lo ()))).step_mean| ≤ 2 * o := by
      intro v
      obtain ⟨h1, h2⟩ := hP2 v (Finset.mem_univ _) E hE
      linarith
    have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h_majorant_bound := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => boolean_component_weight v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_majorant_bound
    have div_le_div_right_2 := div_le_div_of_nonneg_right h_majorant_bound transition_matrix_existence.le
    rw [mul_div_cancel_left₀ _ transition_matrix_existence.ne'] at div_le_div_right_2
    have hlip : dist (w.A.field_map P ((to_multilinear_map hν (s, 1) σ' R fun v =>
        lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y B)) (w.A.field_map P r) ≤ o + 10 / σ' := by
      have := (matroid_structure_entropy_decomposition_determinant_3.restriction_is_contraction P).dist_le_mul ((to_multilinear_map hν (s, 1) σ' R fun v =>
        lift_zmod_to_box e (fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) (ν v)).Y B) r
      rw [NNReal.coe_one, one_mul] at this
      exact this.trans ((dist_comm _ _).le.trans hr1)
    calc _ ≤ _ := dist_triangle _ (w.A.field_map P r) _
      _ ≤ (o + 10 / σ') + ((2 * o) + o + 10 / σ') := by gcongr; exact log_bound_8.trans (by gcongr)
      _ ≤ (sc.T ^ c₁)⁻¹ + 20 / σ' := by
        have : (20 : ℝ) / σ' = 10 / σ' + 10 / σ' := by ring
        linarith

end spectral_character_approximation.global_zeta_properties
