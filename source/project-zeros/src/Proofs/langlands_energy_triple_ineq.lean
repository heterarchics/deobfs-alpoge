module

public import Proofs.energy_estimate_sieve
public import Proofs.box_lift_integral_sums
public import Proofs.weighted_integral_sum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space
open quadratic_form_integral_bounds

theorem sqrt_energy_triple_inequality_under_langlands {σ Pl h_pl_type : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] {sc : sieve_parameter_context}
    {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {e : root_continuity_and_factorization Pl h_pl_type σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} (hH : hypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t)
    (hη : η ≤ 1 / 100) :
    3 / 4 * Real.sqrt (global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (step_indicator_matrix A f))) ≤
        Real.sqrt (global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (construct_energy_bound e h η lam A f))) ∧
      Real.sqrt (global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (construct_energy_bound e h η lam A f))) ≤
        Real.sqrt (global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (step_indicator_matrix A f))) ∧
      global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (step_indicator_matrix A f)) ≤ m * Fintype.card σ ∧
      lam * (global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (step_indicator_matrix A f)) - global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (construct_energy_bound e h η lam A f))) / 2 ≤
        A * h * (∑ π, ((grid_function_type.exists_J_prime_halved (f (e.up π))).wt η m k₀ k₁ - (grid_function_type.exists_J_prime_halved (f (e.lo π))).wt η m k₀ k₁)) +
          2 * h * η * Fintype.card σ := by
  classical
  clear hη
  have hh : 0 < h := lt_of_lt_of_le (NNReal.coe_pos.2 hH.good_regime_t_positive) hH.neighborhood_ordering_transitivity
  have h_cc_nonzero : 0 < η := hH.h_eta_pos_4
  have is_homogeneous : 0 < lam := by linarith [hH.group_order_times_T_power_bound]
  have hA2 : (1 / 2 : ℝ) ≤ A := by exact_mod_cast hH.bound_A_jR_ge_R
  have hA1 : (A : ℝ) ≤ 1 := by exact_mod_cast hH.ack_bound_by_iterate_bounded_complex_field_properties
  have transition_matrix_existence : (0 : ℝ) ≤ k₀ := by exact_mod_cast hH.k0_nonneg_2
  have hr : Real.exp (k₁ * η) ≤ 19 / 10 := by
    have h1 := hH.ratio
    have u_pow_pos : (1.9 : ℝ) = 19 / 10 := by norm_num
    rw [u_pow_pos] at h1
    exact h1
  have from_membership : (k₁ : ℝ) * η ≤ 9 / 10 := by linarith [Real.add_one_le_exp ((k₁ : ℝ) * η)]
  set S := Finset.Ico k₀ k₁ with h_s_def_2
  have hcard : (S.card : ℝ) * η ≤ 9 / 10 := by
    rw [h_s_def_2, Int.card_Ico]
    rcases le_or_gt k₀ k₁ with hle | hlt
    · have h1 : (((k₁ - k₀).toNat : ℤ) : ℝ) = (k₁ : ℝ) - k₀ := by
        rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
      have h2 : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by exact_mod_cast h1
      rw [h2, sub_mul]; linarith [mul_nonneg transition_matrix_existence h_cc_nonzero.le]
    · rw [Int.toNat_eq_zero.2 (by omega)]; norm_num
  have fourier_parity : ∀ k ∈ S, Real.exp ((k + 1) * η) ≤ 19 / 10 := by
    intro k hk
    rw [h_s_def_2] at hk
    have hk' := Finset.mem_Ico.1 hk
    have h1 : (k : ℝ) + 1 ≤ k₁ := by exact_mod_cast (show k + 1 ≤ k₁ by omega)
    exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 h_cc_nonzero.le)).trans hr
  have approx_implies_eq : ∀ k : ℤ, (root_continuity_and_factorization.transform_state h η lam k : ℝ) = h * Real.exp ((k + 1) * η) / lam := fun k =>
    Real.coe_toNNReal _ (div_nonneg (mul_nonneg hh.le (Real.exp_pos _).le) is_homogeneous.le)
  have phi_bound : ∀ k : ℤ, (0 : ℝ) ≤ root_continuity_and_factorization.transform_state h η lam k := fun k => (root_continuity_and_factorization.transform_state h η lam k).2
  have h_phi_le : ∀ k ∈ S, (root_continuity_and_factorization.transform_state h η lam k : ℝ) ≤ 1 / 8 := by
    intro k hk
    rw [approx_implies_eq, div_le_iff₀ is_homogeneous]
    linarith [mul_le_mul_of_nonneg_left (fourier_parity k hk) hh.le, hH.group_order_times_T_power_bound]
  have hlφ : ∀ k : ℤ, lam * (root_continuity_and_factorization.transform_state h η lam k : ℝ) = h * Real.exp ((k + 1) * η) := by
    intro k; rw [approx_implies_eq]; field_simp
  have h_eval_sum_in_a : ∀ α j k, (step_indicator_matrix A f α j k : ℝ) = A * (if j < f α k then 1 else 0) := by
    intro α j k
    simp only [step_indicator_matrix, scale_predicate, grid_function_type.exists_J_prime_halved]
    split_ifs <;> simp
  have h_last_hyp_2 : ∀ α j k, k ∉ S → step_indicator_matrix A f α j k = 0 := by
    intro α j k hk
    by_contra kernel_nonzero_2
    exact hk (Finset.mem_Ico.2 ((hH.ok α).2.2.2 j k kernel_nonzero_2))
  have h_mem_s : ∀ π k, f (e.lo π) k < f (e.up π) k → k ∈ S := by
    intro π k hlt
    by_contra hk
    have h0 := h_last_hyp_2 (e.up π) (f (e.lo π) k) k hk
    have h1 : (step_indicator_matrix A f (e.up π) (f (e.lo π) k) k : ℝ) = A := by
      rw [h_eval_sum_in_a, if_pos hlt, mul_one]
    rw [h0, NNReal.coe_zero] at h1
    linarith
  have h_intro_39 : ∀ α j k, k ∉ S → construct_energy_bound e h η lam A f α j k = 0 := by
    intro α j k hk
    by_cases hα : ∃ p, e (Sum.inl p) = α
    · obtain ⟨⟨π, i⟩, rfl⟩ := hα
      have hc : ¬ (j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k) := fun hc => hk (h_mem_s π k hc.2)
      fin_cases i
      · show construct_energy_bound e h η lam A f (e.up π) j k = 0
        rw [edge_up_value_decomposition e h η lam A f π j k, if_neg hc]
        exact h_last_hyp_2 _ j k hk
      · show construct_energy_bound e h η lam A f (e.lo π) j k = 0
        rw [edge_lo_value_decomposition e h η lam A f π j k, if_neg hc]
        exact h_last_hyp_2 _ j k hk
    · push_neg at hα
      rw [non_edge_value_simplification e h η lam A f α hα]
      exact h_last_hyp_2 α j k hk
  have hP : global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (step_indicator_matrix A f)) =
      η * ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (step_indicator_matrix A f α j k : ℝ) ^ 2 := by
    unfold global_zeta_properties.sum_st_diagonal approx_bound_fn
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => quadratic_form_equals_eta_times_sum hh h_cc_nonzero sc.n (step_indicator_matrix A f α) S (h_last_hyp_2 α)
  have hP' : global_zeta_properties.sum_st_diagonal sc.n (approx_bound_fn h η (construct_energy_bound e h η lam A f)) =
      η * ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (construct_energy_bound e h η lam A f α j k : ℝ) ^ 2 := by
    unfold global_zeta_properties.sum_st_diagonal approx_bound_fn
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ =>
      quadratic_form_equals_eta_times_sum hh h_cc_nonzero sc.n (construct_energy_bound e h η lam A f α) S (h_intro_39 α)
  have log_height_bound : ∀ π k j,
      ((step_indicator_matrix A f (e.up π) j k : ℝ) ^ 2 - (construct_energy_bound e h η lam A f (e.up π) j k : ℝ) ^ 2) +
        ((step_indicator_matrix A f (e.lo π) j k : ℝ) ^ 2 - (construct_energy_bound e h η lam A f (e.lo π) j k : ℝ) ^ 2) =
      if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        2 * A * (root_continuity_and_factorization.transform_state h η lam k : ℝ) - 2 * (root_continuity_and_factorization.transform_state h η lam k : ℝ) ^ 2 else 0 := by
    intro π k j
    rw [edge_up_value_decomposition e h η lam A f π j k, edge_lo_value_decomposition e h η lam A f π j k]
    by_cases hc : j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k
    · rw [if_pos hc, if_pos hc, if_pos hc]
      obtain ⟨hc1, norm_inv_two_complex_le_one⟩ := hc
      have hu : (step_indicator_matrix A f (e.up π) j k : ℝ) = A := by
        rw [h_eval_sum_in_a, if_pos (by omega), mul_one]
      have hl : (step_indicator_matrix A f (e.lo π) j k : ℝ) = 0 := by
        rw [h_eval_sum_in_a, if_neg (by omega), mul_zero]
      have hφA : root_continuity_and_factorization.transform_state h η lam k ≤ step_indicator_matrix A f (e.up π) j k := by
        rw [← NNReal.coe_le_coe, hu]; linarith [h_phi_le k (h_mem_s π k norm_inv_two_complex_le_one)]
      rw [NNReal.coe_sub hφA, NNReal.coe_add, hu, hl]
      ring
    · rw [if_neg hc, if_neg hc, if_neg hc]
      ring
  have q_form_prop : ∀ π k, ∑ j ∈ Finset.range sc.n, (if j = f (e.lo π) k ∧ f (e.lo π) k < f (e.up π) k then
        2 * A * (root_continuity_and_factorization.transform_state h η lam k : ℝ) - 2 * (root_continuity_and_factorization.transform_state h η lam k : ℝ) ^ 2 else 0) =
      if f (e.lo π) k < f (e.up π) k then
        2 * A * (root_continuity_and_factorization.transform_state h η lam k : ℝ) - 2 * (root_continuity_and_factorization.transform_state h η lam k : ℝ) ^ 2 else 0 := by
    intro π k
    by_cases hg : f (e.lo π) k < f (e.up π) k
    · rw [if_pos hg]
      simp only [hg, and_true]
      rw [Finset.sum_ite_eq' (Finset.range sc.n) (f (e.lo π) k), if_pos]
      rw [Finset.mem_range]
      have := hH.f_eval_valuation_le_one (e.up π) k
      have := hH.m_leq_D_n
      omega
    · rw [if_neg hg]
      exact Finset.sum_eq_zero fun j _ => if_neg fun hc => hg hc.2
  have hpi : ∀ π,
      (∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (step_indicator_matrix A f (e.up π) j k : ℝ) ^ 2 -
          ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (construct_energy_bound e h η lam A f (e.up π) j k : ℝ) ^ 2) +
        (∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (step_indicator_matrix A f (e.lo π) j k : ℝ) ^ 2 -
          ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (construct_energy_bound e h η lam A f (e.lo π) j k : ℝ) ^ 2) =
      ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (root_continuity_and_factorization.transform_state h η lam k : ℝ) - 2 * (root_continuity_and_factorization.transform_state h η lam k : ℝ) ^ 2 else 0) := by
    intro π
    calc _ = ∑ j ∈ Finset.range sc.n, ∑ k ∈ S,
            (((step_indicator_matrix A f (e.up π) j k : ℝ) ^ 2 - (construct_energy_bound e h η lam A f (e.up π) j k : ℝ) ^ 2) +
              ((step_indicator_matrix A f (e.lo π) j k : ℝ) ^ 2 - (construct_energy_bound e h η lam A f (e.lo π) j k : ℝ) ^ 2)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = ∑ k ∈ S, ∑ j ∈ Finset.range sc.n,
            (((step_indicator_matrix A f (e.up π) j k : ℝ) ^ 2 - (construct_energy_bound e h η lam A f (e.up π) j k : ℝ) ^ 2) +
              ((step_indicator_matrix A f (e.lo π) j k : ℝ) ^ 2 - (construct_energy_bound e h η lam A f (e.lo π) j k : ℝ) ^ 2)) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => by
          rw [Finset.sum_congr rfl fun j _ => log_height_bound π k j, q_form_prop π k]
  have hinj : Function.Injective (fun π : Pl => e.up π) := fun a b hab =>
    congrArg Prod.fst (Sum.inl_injective (e.injective hab))
  have hsplit : ∀ Z : σ → ℝ, (∀ α, (∀ p, e (Sum.inl p) ≠ α) → Z α = 0) →
      ∑ α, Z α = ∑ π, (Z (e.up π) + Z (e.lo π)) := by
    intro Z one_point_weighted_sum_probabilistic_independence_bounds
    have hι : Function.Injective (fun p : Pl × Fin 2 => e (Sum.inl p)) :=
      e.injective.comp Sum.inl_injective
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun p : Pl × Fin 2 => e (Sum.inl p))) ?_]
    · rw [Finset.sum_image (by intro x _ y _ hxy; exact hι hxy), Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun π _ => Fin.sum_univ_two _
    · intro α _ hα
      apply one_point_weighted_sum_probabilistic_independence_bounds
      intro p hp
      exact hα (Finset.mem_image.2 ⟨p, Finset.mem_univ _, hp⟩)
  have h_sum_inequality : ∀ Z : σ → ℝ, (∀ α, 0 ≤ Z α) → ∑ π, Z (e.up π) ≤ ∑ α, Z α := by
    intro Z one_point_weighted_sum_probabilistic_independence_bounds
    calc ∑ π, Z (e.up π) = ∑ α ∈ Finset.univ.image (fun π : Pl => e.up π), Z α :=
          (Finset.sum_image (by intro x _ y _ hxy; exact hinj hxy)).symm
      _ ≤ ∑ α, Z α := Finset.sum_le_univ_sum_of_nonneg one_point_weighted_sum_probabilistic_independence_bounds
  have hXY : (∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (step_indicator_matrix A f α j k : ℝ) ^ 2) -
      (∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (construct_energy_bound e h η lam A f α j k : ℝ) ^ 2) =
      ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (root_continuity_and_factorization.transform_state h η lam k : ℝ) - 2 * (root_continuity_and_factorization.transform_state h η lam k : ℝ) ^ 2 else 0) := by
    rw [← Finset.sum_sub_distrib, hsplit _ ?_]
    · exact Finset.sum_congr rfl fun π _ => hpi π
    · intro α hα
      rw [sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [non_edge_value_simplification e h η lam A f α hα j k]
  set Q := ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (step_indicator_matrix A f α j k : ℝ) ^ 2 with q_zero_eq
  set Q' := ∑ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (construct_energy_bound e h η lam A f α j k : ℝ) ^ 2 with h_q'_def
  set gaussian_summability_and_fourier_approximation := ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then
        2 * A * (root_continuity_and_factorization.transform_state h η lam k : ℝ) - 2 * (root_continuity_and_factorization.transform_state h η lam k : ℝ) ^ 2 else 0) with h_interp_expr
  have h_log_height_nonneg_2 : 0 ≤ Q := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have h_g_nonneg_2 : 0 ≤ gaussian_summability_and_fourier_approximation := Finset.sum_nonneg fun π _ => Finset.sum_nonneg fun k hk => by
    split_ifs
    · exact quadratic_nonnegativity (phi_bound k) (by linarith [h_phi_le k hk])
    · exact le_refl 0
  have h_phi_q_bound : ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) ≤ Q := by
    refine le_trans (Finset.sum_le_sum fun π _ => ?_)
      (h_sum_inequality (fun α => ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (step_indicator_matrix A f α j k : ℝ) ^ 2)
        fun α => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => sq_nonneg _)
    beta_reduce
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hg
    · have hmem : f (e.lo π) k ∈ Finset.range sc.n := by
        rw [Finset.mem_range]
        have := hH.f_eval_valuation_le_one (e.up π) k
        have := hH.m_leq_D_n
        omega
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => sq_nonneg _) hmem)
      show (A : ℝ) ^ 2 = (step_indicator_matrix A f (e.up π) (f (e.lo π) k) k : ℝ) ^ 2
      rw [h_eval_sum_in_a, if_pos hg, mul_one]
    · exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have div_bound_leq : gaussian_summability_and_fourier_approximation ≤ 7 / 16 * Q := by
    calc gaussian_summability_and_fourier_approximation ≤ ∑ π, ∑ k ∈ S, 7 / 16 * (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) :=
          Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun k hk => by
            split_ifs
            · exact sum_of_bound hA2 (phi_bound k) (h_phi_le k hk)
            · norm_num
      _ = 7 / 16 * ∑ π, ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then (A : ℝ) ^ 2 else 0) := by
          simp only [Finset.mul_sum]
      _ ≤ 7 / 16 * Q := mul_le_mul_of_nonneg_left h_phi_q_bound (by norm_num)
  have h_max_bound_4 : ∀ α, ∑ j ∈ Finset.range sc.n, ∑ k ∈ S, (step_indicator_matrix A f α j k : ℝ) ^ 2 ≤ S.card * m := by
    intro α
    rw [Finset.sum_comm]
    calc ∑ k ∈ S, ∑ j ∈ Finset.range sc.n, (step_indicator_matrix A f α j k : ℝ) ^ 2
        ≤ ∑ k ∈ S, (m : ℝ) := Finset.sum_le_sum fun k _ => by
          calc ∑ j ∈ Finset.range sc.n, (step_indicator_matrix A f α j k : ℝ) ^ 2
              ≤ ∑ j ∈ Finset.range sc.n, (if j < f α k then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun j _ => by
                  rw [h_eval_sum_in_a]
                  split_ifs
                  · rw [mul_one]; exact pow_le_one₀ (NNReal.coe_nonneg A) hA1
                  · norm_num
            _ ≤ m := sum_indicator_le_m (hH.f_eval_valuation_le_one α k)
      _ = S.card * m := by rw [Finset.sum_const, nsmul_eq_mul]
  have log_q_upper_bound_2 : Q ≤ Fintype.card σ * (S.card * m) := by
    calc Q ≤ ∑ _α : σ, ((S.card : ℝ) * m) := Finset.sum_le_sum fun α _ => h_max_bound_4 α
      _ = Fintype.card σ * (S.card * m) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hW : ∀ π, (grid_function_type.exists_J_prime_halved (f (e.up π))).wt η m k₀ k₁ - (grid_function_type.exists_J_prime_halved (f (e.lo π))).wt η m k₀ k₁ =
      ∑ k ∈ S, (if f (e.lo π) k < f (e.up π) k then Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) := by
    intro π
    rw [wt_eq_sum_exp_steps _ (hH.f_eval_valuation_le_one (e.up π)), wt_eq_sum_exp_steps _ (hH.f_eval_valuation_le_one (e.lo π)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hp := hH.span_abbrev π k
    split_ifs with hg
    · have h1 : f (e.up π) k = f (e.lo π) k + 1 := by omega
      rw [h1]; push_cast; ring
    · have h1 : f (e.up π) k = f (e.lo π) k := by omega
      rw [h1]; ring
  have hiv : ∀ π, ∀ k ∈ S, lam * η * (if f (e.lo π) k < f (e.up π) k then
        2 * A * (root_continuity_and_factorization.transform_state h η lam k : ℝ) - 2 * (root_continuity_and_factorization.transform_state h η lam k : ℝ) ^ 2 else 0) / 2 ≤
      A * h * (if f (e.lo π) k < f (e.up π) k then Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) +
        h * η * (19 / 10 * η) := by
    intro π k hk
    split_ifs with hg
    · have compatible_subring : Real.exp ((k + 1) * η) = Real.exp (k * η) * Real.exp η := by
        rw [← Real.exp_add]; congr 1; ring
      have opens_base : Real.exp (k * η) = Real.exp ((k + 1) * η) * Real.exp (-η) := by
        rw [← Real.exp_add]; congr 1; ring
      exact quadratic_bound_with_exp_params h_cc_nonzero hh (NNReal.coe_nonneg A) hA1 (phi_bound k) (hlφ k) (fourier_parity k hk) (Real.exp_pos _) compatible_subring opens_base
    · have hpos := mul_pos (mul_pos hh h_cc_nonzero) (mul_pos (by norm_num : (0 : ℝ) < 19 / 10) h_cc_nonzero)
      simp only [mul_zero, zero_div, zero_add]
      exact hpos.le
  have hsum : lam * η * gaussian_summability_and_fourier_approximation / 2 ≤ ∑ π, ∑ k ∈ S, (A * h * (if f (e.lo π) k < f (e.up π) k then
        Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) + h * η * (19 / 10 * η)) := by
    rw [h_interp_expr, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun π _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun k hk => hiv π k hk
  have h_algebra_map_eq : ∑ π, ∑ k ∈ S, (A * h * (if f (e.lo π) k < f (e.up π) k then
        Real.exp ((k + 1) * η) - Real.exp (k * η) else 0) + h * η * (19 / 10 * η)) =
      A * h * ∑ π, ((grid_function_type.exists_J_prime_halved (f (e.up π))).wt η m k₀ k₁ - (grid_function_type.exists_J_prime_halved (f (e.lo π))).wt η m k₀ k₁) +
        Fintype.card Pl * (S.card * (h * η * (19 / 10 * η))) := by
    simp only [hW, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  have h_card_le_3 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective _ hinj
  have h_intro_assumption_3 : 0 ≤ h * η := (mul_pos hh h_cc_nonzero).le
  have norm_inv_two_complex_le_one := product_bound_inequality_quadratic_form_integral_bounds h_intro_assumption_3 hcard (Nat.cast_nonneg (Fintype.card Pl)) h_card_le_3
  have h_transpose_mul_inv : 9 / 16 * Q ≤ Q' := by linarith
  rw [hP, hP']
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sqrt_inequality_from_ratio h_cc_nonzero.le h_transpose_mul_inv
  · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) h_cc_nonzero.le)
  · exact eta_Q_bound_by_mc h_cc_nonzero.le log_q_upper_bound_2 hcard (Nat.cast_nonneg m) (Nat.cast_nonneg _)
  · have hL : lam * (η * Q - η * Q') / 2 = lam * η * gaussian_summability_and_fourier_approximation / 2 := by rw [← hXY]; ring
    rw [hL]
    linarith [hsum, h_algebra_map_eq, norm_inv_two_complex_le_one]

end spectral_character_approximation.canonical_submodule_pair.diophantine_approximation_main_results
