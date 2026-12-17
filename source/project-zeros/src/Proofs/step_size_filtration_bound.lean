module

public import Proofs.filtration_partial_truncation
public import Proofs.filtration_measurable_map
public import Proofs.convex_combination_expansion
public import Proofs.outer_measure_bounds
public import Proofs.cardinality_subset_bound
public import Proofs.bounded_count_existence
public import Proofs.galois_valuation_combining
public import Proofs.field_sieve_approximation_3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open spectral_index_splitting in
theorem step_size_bound_filtration_truncation (hH : field_galois_approximation.uniform_nonempty_property L) : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ (F : E.filtration_data_diophantine_approximation_main_10) (k : ℕ),
    k < F.r → dist (E.S.base_point (E.A • matrix_patch F (k + 1))) (E.S.base_point (E.A • matrix_patch F k)) ≤ E.g.β / E.sc.T := by
  classical
  obtain ⟨c₀, hc₀⟩ := spectral_character_approximation.lattice_approximation_and_height_bounds.bounded_count_existence hH
  refine ⟨c₀ + 10, ?_⟩
  intro E hE F k hk
  obtain ⟨hcR, hZc, -⟩ := hE
  have hr := F.r_eq
  have h_ker_finrank_eq : k < F.S.r := by omega
  have hm1 : 1 ≤ F.m' := F.m_ge_one.trans F.m_leq_D_n
  have hn : (spectral_character_approximation.sieve_parameter_context.depth E.sc F.m').n = F.m' := spectral_character_approximation.sieve_parameter_context.depth_n_equals_m hm1 F.m_le_sc_n
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith
  have h_sc_lower_bound : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  have z_lower_bound : E.Z ^ 10 ≤ E.sc.T := (pow_le_pow_right₀ jac_det_field (by omega : 10 ≤ c₀ + 10)).trans hZc
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ jac_det_field (by norm_num : (10 : ℕ) ≠ 0)).trans z_lower_bound
  have h_extra_27 := E.beta_T_bounds.2.1
  have h_bound_122 : E.sc.T ^ E.nat_matrix_to_real ≤ E.g.β := h_extra_27.2.2.1
  have hlo : (E.g.β * E.sc.T) ^ E.nat_matrix_to_real ≤ E.sc.lo := h_extra_27.2.2.2.1
  have one_le_exp_beta : (1 : ℝ) ≤ E.g.β := (one_le_pow₀ (by linarith)).trans h_bound_122
  have beta_in_t : (1 : ℝ) ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta (by linarith)
  have h_tau_fixed_2 : E.g.β⁻¹ ≤ E.sc.τ := E.beta_T_bounds.1.1.2
  have h_pow_le_lo : (E.g.β * E.sc.T) ^ 10 ≤ E.sc.lo := (pow_le_pow_right₀ beta_in_t (by omega)).trans hlo
  have h_lo_nonneg_2 : (E.g.β * E.sc.T) ^ c₀ ≤ E.sc.lo := (pow_le_pow_right₀ beta_in_t (by omega)).trans hlo
  have h_beta_sq_le_lo : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ beta_in_t (by omega)).trans hlo
  have h_lo_le_one : (1 : ℝ) ≤ E.sc.lo := (one_le_pow₀ beta_in_t).trans h_pow_le_lo
  have lo_sq_bound : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    simp only [main_structure_spectral_character_approximation.Υ, Nat.cast_pow]; exact E.sc_lo_sq_bound
  have lo_le_upsilon : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ h_lo_le_one (by norm_num)).trans lo_sq_bound
  have h_pow_bound_18 : E.sc.T ^ c₀ ≤ (E.Υ : ℝ) :=
    ((pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) one_le_exp_beta) c₀).trans h_lo_nonneg_2).trans lo_le_upsilon
  have log_height_nonneg : 0 ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty] at h0
      have h1 := E.sc.ω.gaussian_sum_one_dim_bound
      rw [h0, Finset.sum_empty] at h1
      exact zero_ne_one h1
    have h2 := (E.sc.scaled_component_has P hP).2
    have h3 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := card_le_Z E
  have lam_pow_bound : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.lower_bound_on_M
  have h_poly_cond : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
    have hm : (E.m₁ : ℝ) ≤ E.alg_closure_zmod_p_unitary_approximation_setup := by exact_mod_cast E.m1_le_closure
    have h1 : Real.log ((E.p.1.P : ℕ) : ℝ) ≤ E.g.K * E.g.η := by
      rw [← E.eta_decay_rate, E.frame_K_transformation]; push_cast
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)) E.g.h_eta_pos_4.le
    calc ((E.p.1.P : ℕ) : ℝ) = Real.exp (Real.log ((E.p.1.P : ℕ) : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (E.g.K * E.g.η) := Real.exp_le_exp.2 h1
      _ ≤ E.Z := E.exp_neg_keta_le_three_pow
  have wronskian_vanishing_membership : ((E.p.1.P : ℕ) : ℝ) ≤ E.sc.T := h_poly_cond.trans hZT
  have hSP : F.S.P = E.P := F.theta_projection_eigenvalue
  have h_cast_left : (F.S.N k : ℝ) = (E.P : ℝ) * E.Υ * F.S.N (k + 1) := by
    rw [F.S.S_N_recurrence k h_ker_finrank_eq, hSP, F.eq_4_x]; push_cast [main_structure_spectral_character_approximation.Υ]; ring
  have h_lin_indep_3 : (F.S.r : ℝ) ≤ E.Z := by rw [hr]; exact (Nat.cast_le.2 F.r_le).trans F.m_le_z_2
  have h_card_bound_29 : (Fintype.card (Option (Spec k F.S.r ⊕ Unit)) : ℝ) ≤ 2 * E.Z := by
    have h1 : Fintype.card (Option (Spec k F.S.r ⊕ Unit)) = F.S.r + 1 := by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega
    rw [h1]; push_cast; linarith
  have h_last_result : E.Z ^ 3 ≤ E.Z ^ 10 := pow_le_pow_right₀ jac_det_field (by norm_num)
  have h_scalar_eq : 2 * E.Z ^ 2 ≤ E.Z ^ 3 := by
    have e : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h_z_sq_bound : E.Z ≤ E.Z ^ 2 := le_self_pow₀ jac_det_field (by norm_num)
  have finrank_eq_card_x : (Fintype.card (Option (Spec k F.S.r ⊕ Unit)) : ℝ) ≤ E.sc.T := by
    linarith [h_card_bound_29, h_scalar_eq, h_last_result, z_lower_bound, h_z_sq_bound]
  have hcard : (Fintype.card E.w.D : ℝ) * Fintype.card (Option (Spec k F.S.r ⊕ Unit)) ≤ E.sc.T := by
    calc _ ≤ E.Z * (2 * E.Z) := mul_le_mul hd h_card_bound_29 (Nat.cast_nonneg _) (by linarith)
      _ = 2 * E.Z ^ 2 := by ring
      _ ≤ E.sc.T := (h_scalar_eq.trans h_last_result).trans z_lower_bound
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (mul_pos E.g.beta_pos_x (by linarith)).le
  have h_poly_ineq_5 : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (vec_mod_q E.w.D q) : ℝ) = Real.exp ((Fintype.card E.w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [vec_mod_q, Fintype.card_pi, ZMod.card]
  have h_poly_ineq_3 : ∀ (q : ℕ) [NeZero q], (Fintype.card (vec_mod_q E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [h_poly_ineq_5, ← Real.log_pow, Real.exp_log (pow_pos hq _)]
  have h_destruct : (Fintype.card (vec_mod_q E.w.D (F.S.N (k + 1))) : ℝ) ≤ Real.exp E.sc.T := by
    rw [h_poly_ineq_5]; exact Real.exp_le_exp.2 (F.adm (k + 1) (by omega)).2
  have h_card_bound_61 : (Fintype.card (split_module_type F k) : ℝ) ≤ Real.exp E.sc.T := card_subset_exp_bound F hk z_lower_bound
  have h_bounded_dep_3 : ∀ γ : Spec k F.S.r ⊕ Unit, E.sc.Y ^ (spectral_character_approximation.sieve_parameter_context.depth E.sc F.m').n * (E.g.β * E.sc.T) ^ c₀ ≤
      (reindexed_Q F k γ : ℝ) ∧ (Fintype.card E.w.D : ℝ) * Real.log (reindexed_Q F k γ) ≤ E.sc.T := by
    intro γ
    have ha := F.adm _ (spec_index_bounded_by_r F hk (some γ))
    rw [hn]
    exact ⟨(mul_le_mul_of_nonneg_left h_lo_nonneg_2 (pow_nonneg log_height_nonneg _)).trans ha.1, ha.2⟩
  have h_card_bound_4 : (reindexed_Q F k (.inr ()) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N k ∧
      (Fintype.card E.w.D : ℝ) * Real.log (F.S.N k) ≤ E.sc.T := by
    refine ⟨?_, (F.adm k hk.le).2⟩
    show (F.S.N (k + 1) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N k
    rw [h_cast_left]
    have valuation_bound_submodule_2 : (0 : ℝ) ≤ F.S.N (k + 1) := Nat.cast_nonneg _
    have h_one_le_prod_3 : E.sc.T ^ c₀ ≤ (E.P : ℝ) * E.Υ := h_pow_bound_18.trans (le_mul_of_one_le_left (by positivity) (by linarith))
    calc (F.S.N (k + 1) : ℝ) * E.sc.T ^ c₀ ≤ F.S.N (k + 1) * ((E.P : ℝ) * E.Υ) := mul_le_mul_of_nonneg_left h_one_le_prod_3 valuation_bound_submodule_2
      _ = (E.P : ℝ) * E.Υ * F.S.N (k + 1) := by ring
  have h_supported_by_k_2 : 1 ≤ E.w.supported_by_K_only := by linarith [E.w.entropy_admissible.hundred]
  have cube_bound : E.w.supported_by_K_only ^ 3 ≤ E.Z := (pow_le_pow_right₀ h_supported_by_k_2 (by norm_num)).trans E.bound_le_S
  have h4 : 4 * (Fintype.card E.w.D : ℝ) * E.w.supported_by_K_only ^ 3 * (F.S.P : ℝ) * F.S.N (k + 1) ≤ E.sc.τ * F.S.N k := by
    have card_bound_ineq_2 : 4 * (Fintype.card E.w.D : ℝ) * E.w.supported_by_K_only ^ 3 ≤ E.sc.τ * E.Υ := by
      have h1 : (Fintype.card E.w.D : ℝ) * E.w.supported_by_K_only ^ 3 ≤ E.Z * E.Z :=
        mul_le_mul hd cube_bound (by positivity) (by linarith)
      have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 10 ≤ E.sc.τ * E.Υ :=
        mul_le_mul h_tau_fixed_2 (h_pow_le_lo.trans lo_le_upsilon) (by positivity) (by linarith [E.sc.tau_positive_2])
      have h3 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 10 = E.g.β ^ 9 * E.sc.T ^ 10 := by
        have : E.g.β ≠ 0 := by linarith
        field_simp
      have h5 : E.sc.T ^ 10 ≤ E.g.β ^ 9 * E.sc.T ^ 10 := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_exp_beta)
      have reduction_coordinate_height_dichotomy : 4 * (E.Z * E.Z) ≤ E.sc.T ^ 10 := by
        have e0 : E.Z * E.Z ≤ E.sc.T * E.sc.T := mul_le_mul hZT hZT (by linarith) (by linarith)
        have e1 : 4 * (E.Z * E.Z) ≤ E.sc.T * E.sc.T * E.sc.T := by
          calc 4 * (E.Z * E.Z) ≤ 4 * (E.sc.T * E.sc.T) := by linarith
            _ ≤ E.sc.T * (E.sc.T * E.sc.T) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = E.sc.T * E.sc.T * E.sc.T := by ring
        have e2 : E.sc.T * E.sc.T * E.sc.T = E.sc.T ^ 3 := by ring
        rw [e2] at e1
        exact e1.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
      rw [h3] at h2
      linarith [h1, reduction_coordinate_height_dichotomy, h5, h2]
    rw [h_cast_left, show (F.S.P : ℝ) = (E.P : ℝ) by rw [hSP]]
    have hPN : (0 : ℝ) ≤ (E.P : ℝ) * F.S.N (k + 1) := by positivity
    calc 4 * (Fintype.card E.w.D : ℝ) * E.w.supported_by_K_only ^ 3 * (E.P : ℝ) * F.S.N (k + 1) =
          (4 * (Fintype.card E.w.D : ℝ) * E.w.supported_by_K_only ^ 3) * ((E.P : ℝ) * F.S.N (k + 1)) := by ring
      _ ≤ (E.sc.τ * E.Υ) * ((E.P : ℝ) * F.S.N (k + 1)) := mul_le_mul_of_nonneg_right card_bound_ineq_2 hPN
      _ = E.sc.τ * ((E.P : ℝ) * E.Υ * F.S.N (k + 1)) := by ring
  have hs_component := triple_decomposition F hk
  have four_k_eq : uniform_random_variable (F.X.X k) := independent_family_measure.indep_fst hs_component
  have from_membership : k + 1 ≤ F.S.r := by omega
  have proper_action_data : uniform_random_variable (F.X.X' k) :=
    (indep_pi_iff.1 (independent_family_measure.indep_fst (F.X.measurable_split_coordinates (k + 1) from_membership))).1 ⟨k, by omega⟩
  have hNames := span_neq_distinct_points F hk
  have h_open_immersion : ∀ γ, uniform_random_variable (lift_to_Q F k γ) := fun γ => (indep_pi_iff.1 hNames).1 γ
  have reindexed_eq : ∀ α, uniform_random_variable (select_prime_by_index F k (u0_lower_bound k F.S.r α)) := by
    rintro (_ | γ)
    · show uniform_random_variable (select_prime_by_index F k k); rw [helper_at_diagonal]; exact four_k_eq
    · exact h_open_immersion γ
  have h_proper_analytic_34 : ∀ α, uniform_random_variable (select_prime_by_index F (k + 1) (u0_lower_bound k F.S.r α)) := by
    rintro (_ | γ)
    · show uniform_random_variable (select_prime_by_index F (k + 1) k); rw [helper_at_offset_one]; exact proper_action_data
    · rw [helper_shift_invariance]; exact h_open_immersion γ
  have h_main_2 : ∀ j, spectral_character_approximation.chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B F.m' (F.e j) :=
    fun j => ⟨hm1, F.m_le_sc_n, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, filtration_error_term_satisfies_bounded_automorphism_family F j⟩
  have pred_trace : ∀ ceil_t_pow, (ceil_t_pow = k ∨ ceil_t_pow = k + 1) → (∀ α, uniform_random_variable (select_prime_by_index F ceil_t_pow (u0_lower_bound k F.S.r α))) →
      E.w.good_reduction_element (spectral_character_approximation.sieve_parameter_context.depth E.sc F.m') (step_at_integer F k) (fun α => E.w.twisted_module_map 1 (select_prime_by_index F ceil_t_pow (u0_lower_bound k F.S.r α))) (matrix_patch F ceil_t_pow) := by
    intro ceil_t_pow degree_le_x hU
    have h := E.ℛ.h_main_bound_8 F.m' (fun α : Option (Spec k F.S.r ⊕ Unit) => F.e (u0_lower_bound k F.S.r α))
      (fun α => F.S.N (u0_lower_bound k F.S.r α)) (fun α => select_prime_by_index F ceil_t_pow (u0_lower_bound k F.S.r α)) (fun _ => 1) finrank_eq_card_x
      (fun α => h_main_2 _) (fun α => F.adm _ (spec_index_bounded_by_r F hk α)) hU (fun _ => le_rfl)
    simp only [one_smul] at h
    rw [convex_combination_componentwise F hk degree_le_x]
    exact h
  have hx1 := pred_trace (k + 1) (Or.inr rfl) h_proper_analytic_34
  have hx0 := pred_trace k (Or.inl rfl) reindexed_eq
  have hV1 : (fun α : Option (Spec k F.S.r ⊕ Unit) => E.w.twisted_module_map 1 (select_prime_by_index F (k + 1) (u0_lower_bound k F.S.r α))) =
      fun α => α.elim (E.w.twisted_module_map 1 (F.X.X' k)) fun γ => E.w.twisted_module_map 1 (lift_to_Q F k γ) := by
    funext α
    rcases α with _ | γ
    · show E.w.twisted_module_map 1 (select_prime_by_index F (k + 1) k) = E.w.twisted_module_map 1 (F.X.X' k)
      rw [helper_at_offset_one]
    · show E.w.twisted_module_map 1 (select_prime_by_index F (k + 1) (u0_lower_bound k F.S.r (some γ))) = E.w.twisted_module_map 1 (lift_to_Q F k γ)
      rw [helper_shift_invariance]; rfl
  have hV0 : (fun α : Option (Spec k F.S.r ⊕ Unit) => E.w.twisted_module_map 1 (select_prime_by_index F k (u0_lower_bound k F.S.r α))) =
      fun α => α.elim (E.w.twisted_module_map 1 (F.X.X k)) fun γ => E.w.twisted_module_map 1 (lift_to_Q F k γ) := by
    funext α
    rcases α with _ | γ
    · show E.w.twisted_module_map 1 (select_prime_by_index F k k) = E.w.twisted_module_map 1 (F.X.X k)
      rw [helper_at_diagonal]
    · rfl
  rw [hV1] at hx1
  rw [hV0] at hx0
  have galois_embedding : ∀ P ∈ (spectral_character_approximation.sieve_parameter_context.depth E.sc F.m').ω.S, ∃ poly_map : (Spec k F.S.r ⊕ Unit) × (L ≃ₐ[ℚ] L) → product_finite_type →
      ZMod ((P : ℕ) ^ (spectral_character_approximation.sieve_parameter_context.depth E.sc F.m').n),
      E.w.evasion_condition_field_sieve_construction_2 P (spectral_character_approximation.sieve_parameter_context.depth E.sc F.m').n ((spectral_character_approximation.sieve_parameter_context.depth E.sc F.m').τ / 4) poly_map (fun γ => E.w.twisted_module_map 1 (lift_to_Q F k γ)) := by
    intro P hP
    have hPs : P ∈ E.w.multiplicative_submultiplicative := E.beta_T_bounds.2.2.1.2.1 (Finset.mem_coe.mpr hP)
    set matrix_entrywise_norm_bound_p_adic_valuation_galois_2 : ℝ := E.g.β * E.sc.T with b_def
    have hB : 100 ≤ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 := by
      rw [b_def]
      exact le_trans (by linarith : (100 : ℝ) ≤ 1 * E.sc.T) (mul_le_mul_of_nonneg_right one_le_exp_beta (by linarith))
    have etale_lifting_3 : (10000 : ℝ) ≤ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ^ 2 := by
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 * matrix_entrywise_norm_bound_p_adic_valuation_galois_2 := mul_le_mul hB hB (by norm_num) (by linarith)
        _ = matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ^ 2 := by ring
    set M : ℕ := ⌊matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ^ 2⌋₊ with matrix_def_proof
    have hM1 : matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM2 : (M : ℝ) ≤ matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ^ 2 := Nat.floor_le (sq_nonneg _)
    have m_pos_2 : (0 : ℝ) < M := by linarith
    have m_positive : 0 < M := by exact_mod_cast m_pos_2
    have h_diag : ((P : ℕ) : ℝ) ≤ E.sc.Y := (E.sc.scaled_component_has P hP).2
    have h_find_spec : (0 : ℝ) < ((P : ℕ) : ℝ) ^ (spectral_character_approximation.sieve_parameter_context.depth E.sc F.m').n := pow_pos (by exact_mod_cast P.2.pos) _
    obtain ⟨poly_map, span_eps_eq_span_h⟩ := E.w.existence_of_modular_bound hPs (spectral_character_approximation.sieve_parameter_context.depth E.sc F.m').n (q := reindexed_Q F k)
      ((P : ℕ) ^ (spectral_character_approximation.sieve_parameter_context.depth E.sc F.m').n * M) (Nat.le_mul_of_pos_right _ m_positive)
      (fun γ => by
        have h₁ := (F.adm _ (spec_index_bounded_by_r F hk (some γ))).1
        have h₂ : ((P : ℕ) : ℝ) ^ (spectral_character_approximation.sieve_parameter_context.depth E.sc F.m').n * M ≤ E.sc.Y ^ F.m' * E.sc.lo := by
          rw [hn]
          exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h_diag _) (hM2.trans h_beta_sq_le_lo) m_pos_2.le
            (pow_nonneg log_height_nonneg _)
        have h₃ : ((((P : ℕ) ^ (spectral_character_approximation.sieve_parameter_context.depth E.sc F.m').n * M : ℕ)) : ℝ) ≤ (reindexed_Q F k γ : ℝ) := by
          push_cast; exact h₂.trans h₁
        exact_mod_cast h₃)
      (lift_to_Q F k) hNames
    refine ⟨poly_map, span_eps_eq_span_h.1, fun α τ' => (span_eps_eq_span_h.2 α τ').trans ?_⟩
    push_cast
    rw [mul_comm (Fintype.card E.w.D : ℝ), mul_div_mul_left _ _ h_find_spec.ne',
      div_le_div_iff₀ m_pos_2 (by norm_num)]
    have beta_ne_zero : 0 < E.g.β := by linarith
    have v_le_bound_expr : (Fintype.card E.w.D : ℝ) * 4 ≤ E.g.β⁻¹ * (matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ^ 2 / 2) := by
      have : E.g.β⁻¹ * (matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ^ 2 / 2) = E.g.β * E.sc.T ^ 2 / 2 := by
        rw [b_def]; field_simp
      rw [this]
      have ceiling_quotient_formula : (Fintype.card E.w.D : ℝ) * 4 ≤ 4 * E.sc.T := by linarith [hd, hZT]
      have degree_formula_local_embedding_approximation : 8 * E.sc.T ≤ E.sc.T * E.sc.T := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have unit_shift_lemma : E.sc.T * E.sc.T ≤ E.g.β * E.sc.T ^ 2 := by
        rw [← sq]; exact le_mul_of_one_le_left (sq_nonneg _) one_le_exp_beta
      linarith
    calc (Fintype.card E.w.D : ℝ) * 4 ≤ E.g.β⁻¹ * (matrix_entrywise_norm_bound_p_adic_valuation_galois_2 ^ 2 / 2) := v_le_bound_expr
      _ ≤ E.sc.τ * M := mul_le_mul h_tau_fixed_2 (by linarith) (by positivity) (by linarith [inv_pos.mpr beta_ne_zero])
  let theta_automorphic_forms : additive_combinatorics_sieve.Field.field_galois_approximation.structured_data E.w (spectral_character_approximation.sieve_parameter_context.depth E.sc F.m') E.g c₀ (Spec k F.S.r) Unit (split_module_type F k)
      (vec_mod_q E.w.D (F.S.N (k + 1))) (F.S.N k) (reindexed_Q F k) :=
    { j := ()
      τ := F.τ
      card := hcard
      a := step_at_integer F k
      iterative_join := fun t => by rw [hn]; exact (filtration_error_term_satisfies_bounded_automorphism_family F _ t.2).1
      consistent_weighting_4 := fun t => (filtration_error_term_satisfies_bounded_automorphism_family F _ t.2).2.1
      le_one := fun t => (filtration_error_term_satisfies_bounded_automorphism_family F _ t.2).2.2
      scaled_power_matrix := E.g.β * E.Z
      beta_le_complexity := le_mul_of_one_le_right (by linarith) jac_det_field
      masking_complexity_bound := mul_le_mul_of_nonneg_left (hZT.trans (le_self_pow₀ (by linarith) (by norm_num))) (by linarith)
      int := fun m μ => error_term_monotone F k m μ
      distance_p1X_2L := fun m μ h => by
        have := error_difference_sandwich_bounds F k m μ (by linarith) h
        rw [hA] at this
        exact ⟨this.1, this.2.1⟩
      eq := fun τ' h => error_term_stabilizes_off F k h
      X := F.X.X k
      T₀ := T₀ F k
      T₁ := F.X.X (k + 1)
      card_le_exp_t_2 := h_card_bound_61
      card_le_exp_t := h_destruct
      unit_interval_measure := hs_component
      U := lift_to_Q F k
      proper_action_2 := h_open_immersion
      measurable_inl_x := fun a => by
        rcases a with i | i
        · rw [element_at_fin_lower_component]
          intro ω ω' h
          exact congrFun (congrArg Prod.fst h) i
        · rw [element_at_fin_upper_component]
          intro ω ω' h
          exact congrFun (congrArg Prod.snd h) i
      measurable_on_inr := fun b => by
        obtain ⟨⟩ := b
        rw [element_at_unit_component]
        exact independent_family_measure.indep_self _
      h_galois_bound_3 := h_bounded_dep_3
      galois_embedding := galois_embedding
      h_galois_bound_4 := h_card_bound_4 }
  have hw := weight_formula_mid_range F hZT
  have intro_hypothesis_6 : theta_automorphic_forms.parameter_conditions (E.exponential_threshold_diophantine_approximation_main_10 F.i) (growth_bound_term E F.i) := fun m μ h => by
    have := error_difference_sandwich_bounds F k m μ (by linarith) h
    exact ⟨this.2.2.1, this.2.2.2⟩
  have hu : E.p.1.ι (F.τ • ((F.S.P : ℕ) : 𝓞 L)) = 0 := by
    have h1 : F.τ • ((F.S.P : ℕ) : 𝓞 L) = ((F.S.P : ℕ) : 𝓞 L) := by
      first
        | simp
        | exact map_natCast (MulSemiringAction.toRingHom _ _ F.τ) _
    rw [h1, hSP]
    exact additive_combinatorics_sieve.Field.prime_in_ker _
  have hu0 : E.p.1.ι (F.τ • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
  have hl : Real.log (1 + NumberField.house ((((F.S.P : ℕ) : 𝓞 L)) : L)) ≤ E.sc.T := by
    have h1 : NumberField.house ((((F.S.P : ℕ) : 𝓞 L)) : L) = (F.S.P : ℝ) := by
      have := NumberField.house_intCast (K := L) (F.S.P : ℤ)
      simpa using this
    rw [h1]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + F.S.P by positivity)
    have h3 : (F.S.P : ℝ) ≤ E.sc.T := by rw [hSP]; exact wronskian_vanishing_membership
    linarith
  have h_last_bound_3 : Real.log (1 + NumberField.house (((0 : 𝓞 L)) : L)) ≤ E.sc.T := by
    have h1 : NumberField.house (((0 : 𝓞 L)) : L) = 0 := by simp [NumberField.house]
    rw [h1]; simp; linarith
  have h_loc_transformed : Loc (E.w.twisted_module_map 1 (F.X.X' k)) := Loc.comp proper_action_data.1 (fun z : vec_mod_q E.w.D (F.S.N k) => lift_vec_to_O (E.w.basis_poly_term 1) z)
  have h_loc_inl : Loc (E.w.twisted_module_map 1 (F.X.X k)) := Loc.comp four_k_eq.1 (fun z : vec_mod_q E.w.D (F.S.N k) => lift_vec_to_O (E.w.basis_poly_term 1) z)
  have hp1 : probability_x (fun o => E.w.twisted_module_map 1 (F.X.X' k) o ≠
      E.w.twisted_module_map 1 (F.X.X k) o + ((F.S.P : ℕ) : 𝓞 L) * E.w.twisted_module_map 1 (lift_to_Q F k (.inr ())) o) ≤ E.sc.τ / 4 := by
    rw [element_at_unit_component]; exact mod_p_real F hk h4
  have hp0 : probability_x (fun o => E.w.twisted_module_map 1 (F.X.X k) o ≠
      E.w.twisted_module_map 1 (F.X.X k) o + (0 : 𝓞 L) * E.w.twisted_module_map 1 (lift_to_Q F k (.inr ())) o) ≤ E.sc.τ / 4 := by
    have : probability_x (fun o => E.w.twisted_module_map 1 (F.X.X k) o ≠
        E.w.twisted_module_map 1 (F.X.X k) o + (0 : 𝓞 L) * E.w.twisted_module_map 1 (lift_to_Q F k (.inr ())) o) = 0 := by simp [probability_x]
    rw [this]; linarith [E.sc.tau_positive_2]
  have hS := hc₀ E.w E.cp E.p E.S
  exact hS (spectral_character_approximation.sieve_parameter_context.depth E.sc F.m') E.g (additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.full_approximation_property_field_sieve_construction.mono E.w (by omega) E.beta_T_bounds) wronskian_vanishing_membership
    (Spec k F.S.r) Unit (split_module_type F k) (vec_mod_q E.w.D (F.S.N (k + 1))) (F.S.N k) (reindexed_Q F k) theta_automorphic_forms
    (E.exponential_threshold_diophantine_approximation_main_10 F.i) (growth_bound_term E F.i) hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 intro_hypothesis_6
    ((F.S.P : ℕ) : 𝓞 L) 0 hu hu0 hl h_last_bound_3 (E.w.twisted_module_map 1 (F.X.X' k)) (E.w.twisted_module_map 1 (F.X.X k)) h_loc_transformed h_loc_inl hp1 hp0
    (matrix_patch F (k + 1)) (matrix_patch F k) hx1 hx0

end spectral_character_approximation.main_structure_spectral_character_approximation.filtration_truncation

end
