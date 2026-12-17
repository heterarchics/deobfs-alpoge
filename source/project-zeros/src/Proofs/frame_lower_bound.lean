module
public import Proofs.modified_measure_construction
public import Proofs.crt_decomposition_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space crt_decomposition_independence_2

theorem frame_lower_bound_inequality (hH : uniform_nonempty_property) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (ch : Finset σ) (q' ceiling_of_N : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (ceiling_of_N α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, ceiling_of_N α = product_primes_containing Q A α) →
      (∀ α ∈ ch, (ceiling_of_N α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1)) (E : ∀ k : σ × Fin N, product_finite_type → ZMod (ceiling_of_N k.1))
      (X' : ∀ k : σ × Fin N, product_finite_type → ZMod (q' k.1)), uniform_random_variable (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.apply_pl_b_to_v (Q j) (w.build_mf_from_j_x N J (combine_zmod_values ch X₁ E X'))
        (w.modified_measure_construction (scaling_factor_spectral_character_approximation sc g) Ω (Q j) (A j) X₁ E) - ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) ≤
      w.apply_pl_b_to_v (Q j) (w.build_mf_from_j_x N J (combine_zmod_values ch X₁ E X')) ((scaling_factor_spectral_character_approximation sc g).toNNReal • w.build_mf_from_x1_e ch X₁ E) := by
  refine ⟨6, ?_⟩
  intro c' hc' w hI sc g S z hM σ _ _ N a q Ω _ hF J ch q' ceiling_of_N _ _ m Q A hQ pair_second_component hA h_n_inl h_log_le_transfer X₁ E X' hU j
  classical
  obtain ⟨hY, h_det_is_unit_2, surj_witness_2⟩ := witt_vector_coefficient_identity_witt_vector_teichmuller_eval hU
  set cc : ℝ≥0 := (scaling_factor_spectral_character_approximation sc g).toNNReal with hcc
  let U : ∀ k : σ × Fin N, product_finite_type → ZMod (Q j : ℕ) × ℕ := fun k ω =>
    if k.1 ∈ A j then ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) else (0, 0)
  let R : ∀ k : σ × Fin N, product_finite_type → ℕ × ℕ := fun k ω =>
    if k.1 ∈ A j then ((X₁ k ω).val % Ω k.1, ((X₁ k ω).val + (E k ω).val) % (ceiling_of_N k.1 / Q j))
    else if k.1 ∈ ch then ((X₁ k ω).val, (E k ω).val) else (0, 0)
  have hUY : ∀ k, measurable_wrt (U k) (shifted_pair (X₁ k) (shifted_pair (E k) (X' k))) := fun k ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h
    simp only [U, h.1, h.2.1]
  have h_approximable_result : ∀ k, measurable_wrt (R k) (shifted_pair (X₁ k) (shifted_pair (E k) (X' k))) := fun k ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h
    simp only [R, h.1, h.2.1]
  have h_diag : ∀ k, measurable_wrt (shifted_pair (X₁ k) (E k)) (shifted_pair (X₁ k) (shifted_pair (E k) (X' k))) := fun k ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1⟩
  have h_indep_subset : mutually_independent U := family_independence_from_indexed hY hUY
  have h_ev_eq : mutually_independent R := family_independence_from_indexed hY h_approximable_result
  have h_surj_4 : mutually_independent fun k => shifted_pair (U k) (R k) := family_independence_from_indexed hY fun k => weak_dependence_of_pair (hUY k) (h_approximable_result k)
  have hPi : mutually_independent fun k => shifted_pair (X₁ k) (E k) := family_independence_from_indexed hY h_diag
  have mem_inf_left : ∀ k, Loc (shifted_pair (X₁ k) (shifted_pair (E k) (X' k))) := fun k => (h_det_is_unit_2 k).1
  have h_measure_bound_5 : ∀ k, Loc (U k) := fun k => (mem_inf_left k).pair_relation_base (hUY k)
  have radius_bound : ∀ k, Loc (R k) := fun k => (mem_inf_left k).pair_relation_base (h_approximable_result k)
  have hPl : ∀ k, Loc (shifted_pair (X₁ k) (E k)) := fun k => (mem_inf_left k).pair_relation_base (h_diag k)
  have hsplit : ∀ k : σ × Fin N, k.1 ∈ A j → NeZero (ceiling_of_N k.1 / Q j) ∧
      Indep (U k) (R k) ∧ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k)) =
        kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (U k) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (R k) := by
    intro k hk
    have hch := hA j hk
    have hs := prime_times_coprime_quotient hQ A hk
    rw [← h_n_inl k.1 hch] at hs
    have hD : NeZero (ceiling_of_N k.1 / Q j) := ⟨fun h0 => by
      rw [h0, mul_zero] at hs; exact NeZero.ne (ceiling_of_N k.1) hs.1.symm⟩
    have : NeZero (Q j : ℕ) := ⟨(Q j).2.ne_zero⟩
    have sym_implies : 0 < Ω k.1 := Nat.pos_of_ne_zero fun h0 => by
      have hd := hF.h_dvd_q k.1
      rw [h0, zero_dvd_iff] at hd
      exact NeZero.ne (q k.1) hd
    obtain ⟨hi, hf⟩ := indep_after_crt_decomposition (surj_witness_2 k) (Q j) (ceiling_of_N k.1 / Q j) (Ω k.1) sym_implies (hF.h_dvd_q k.1) hs.1 hs.2
    have C_eps_plus_T_pow_plus_r2_term_plus_exp : U k = fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) :=
      funext fun ω => by simp [U, hk]
    have inverse_complexity_factor : R k = fun ω => ((X₁ k ω).val % Ω k.1, ((X₁ k ω).val + (E k ω).val) % (ceiling_of_N k.1 / Q j)) :=
      funext fun ω => by simp [R, hk]
    refine ⟨hD, by rw [C_eps_plus_T_pow_plus_r2_term_plus_exp, inverse_complexity_factor]; exact hi, ?_⟩
    rw [C_eps_plus_T_pow_plus_r2_term_plus_exp, inverse_complexity_factor, ← (indep_pair_map_add_and_orthogonal hi).1]
    refine W_eq_of_mutual_equiv hf fun ω ω' h => ?_
    simp only [shifted_pair, Prod.mk.injEq] at h ⊢
    simp [h.1, h.2]
  have h_subset_closure : ∀ k, Indep (U k) (R k) := by
    intro k
    by_cases hk : k.1 ∈ A j
    · exact (hsplit k hk).2.1
    · have C_eps_plus_T_pow_plus_r2_term_plus_exp : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hk]
      rw [C_eps_plus_T_pow_plus_r2_term_plus_exp]
      exact indep_trivial _ (radius_bound k)
  have h_ae_linear : Indep (fun ω k => U k ω) (fun ω k => R k ω) := indep_of_pointwise_indep h_surj_4 h_indep_subset h_ev_eq h_subset_closure
  have bound_holds : ∀ k : σ × Fin N, k.1 ∈ ch → kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k)) =
      kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (U k) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (R k) := by
    intro k hk
    by_cases h_mul_le_mul_21 : k.1 ∈ A j
    · exact (hsplit k h_mul_le_mul_21).2.2
    · have C_eps_plus_T_pow_plus_r2_term_plus_exp : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, h_mul_le_mul_21]
      have inverse_complexity_factor : R k = fun ω => ((X₁ k ω).val, (E k ω).val) := by
        funext ω; simp [R, h_mul_le_mul_21, hk]
      rw [C_eps_plus_T_pow_plus_r2_term_plus_exp, W_const_eq_zero, midpoint_zero_left, inverse_complexity_factor]
      refine W_eq_of_mutual_equiv (fun ω ω' h => ?_) fun ω ω' h => ?_
      · simp only [Prod.mk.injEq] at h
        simp only [shifted_pair, Prod.mk.injEq]
        exact ⟨ZMod.val_injective _ h.1, ZMod.val_injective _ h.2⟩
      · simp only [shifted_pair, Prod.mk.injEq] at h
        simp [h.1, h.2]
  have commute_bound : ∀ (k : σ × Fin N) {Γ : Type} (V : product_finite_type → Γ), Loc V → measurable_wrt V (shifted_pair (X₁ k) (shifted_pair (E k) (X' k))) →
      ∀ c : ℝ≥0, (c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V).step_mean = 0 ∧
        stabilizer_of_coloring (shifted_pair (X₁ k) (shifted_pair (E k) (X' k))) (c • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant V) := fun k Γ V hV poly_degree_bound c =>
    ⟨by rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (loc_implies_of_construction hV).step_mean, mul_zero],
      (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ ((W_Z_satisfies_predicate hV).mono poly_degree_bound)⟩
  have hcell : cc • w.build_mf_from_x1_e ch X₁ E = span_of_finset_pairwise Finset.univ (fun k => cc • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (U k)) ⊞₂
      span_of_finset_pairwise Finset.univ (fun k => cc • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (R k)) := by
    obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant) hPi
      (x := fun k => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair (X₁ k) (E k))) fun k => ⟨loc_implies_of_construction (hPl k), W_Z_satisfies_predicate (hPl k)⟩
    unfold main_construction_data_additive_combinatorics_sieve.build_mf_from_x1_e
    rw [additive_combinatorics_sieve.scalar_mul_sum_commutes, filter_sum_eq_if_sum cone_indep_bounds (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => cone_indep_bounds.smul _ _ (hmem k),
      (block_2 hY (fun k => commute_bound k _ (h_measure_bound_5 k) (hUY k) cc) fun k => commute_bound k _ (radius_bound k) (h_approximable_result k) cc).1]
    refine finset_sum_congr_modular_pair_constructions fun k _ => ?_
    split_ifs with hk
    · rw [bound_holds k hk, smul_dist_add]
    · have h_mul_le_mul_21 : k.1 ∉ A j := fun h => hk (hA j h)
      have C_eps_plus_T_pow_plus_r2_term_plus_exp : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, h_mul_le_mul_21]
      have inverse_complexity_factor : R k = fun _ => ((0 : ℕ), (0 : ℕ)) := funext fun ω => by simp [R, h_mul_le_mul_21, hk]
      rw [C_eps_plus_T_pow_plus_r2_term_plus_exp, inverse_complexity_factor, W_const_eq_zero, W_const_eq_zero, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3, midpoint_zero_left]
  have h_subsolution : w.modified_measure_construction (scaling_factor_spectral_character_approximation sc g) Ω (Q j) (A j) X₁ E =
      span_of_finset_pairwise Finset.univ (fun k => cc • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (U k)) := by
    obtain ⟨𝒦, cone_indep_bounds, hmem, -⟩ := exists_normed_set_containing_family (W := w.A.toadmissible_structure_entropy_decomposition_determinant) h_indep_subset
      (x := fun k => kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (U k)) fun k => ⟨loc_implies_of_construction (h_measure_bound_5 k), W_Z_satisfies_predicate (h_measure_bound_5 k)⟩
    have C_eps_plus_T_pow_plus_r2_term_plus_exp : ∀ k : σ × Fin N, k.1 ∈ A j → U k =
        fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) :=
      fun k hk => funext fun ω => by simp [U, hk]
    unfold main_construction_data_additive_combinatorics_sieve.modified_measure_construction
    rw [filter_sum_eq_if_sum cone_indep_bounds (fun k : σ × Fin N => k.1 ∈ A j) fun k hk => by
      rw [← C_eps_plus_T_pow_plus_r2_term_plus_exp k hk]; exact cone_indep_bounds.smul _ _ (hmem k)]
    refine finset_sum_congr_modular_pair_constructions fun k _ => ?_
    split_ifs with hk
    · rw [← C_eps_plus_T_pow_plus_r2_term_plus_exp k hk]
    · have e0 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hk]
      rw [e0, W_const_eq_zero, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]
  rw [scalar_mul_sum_commute_2 _ h_indep_subset h_measure_bound_5, scalar_mul_sum_commute_2 _ h_ev_eq radius_bound] at hcell
  rw [scalar_mul_sum_commute_2 _ h_indep_subset h_measure_bound_5] at h_subsolution
  have h_det_unit : ∀ k, uniform_random_variable (combine_zmod_values ch X₁ E X' k) := by
    intro k
    by_cases hk : k.1 ∈ ch
    · have h := uniform_random_variable.add_shift (h_det_is_unit_2 k) fun p : ZMod (ceiling_of_N k.1) × ZMod (q' k.1) =>
        ((p.1.val : ZMod (q k.1)) + ((ceiling_of_N k.1 * p.2.val : ℕ) : ZMod (q k.1)))
      have e : combine_zmod_values ch X₁ E X' k = fun ω => X₁ k ω +
          (((E k ω).val : ZMod (q k.1)) + ((ceiling_of_N k.1 * (X' k ω).val : ℕ) : ZMod (q k.1))) :=
        funext fun ω => by simp [combine_zmod_values, hk, add_assoc]
      rw [e]
      exact (indep_pair_iff_probabilistic_independence_bounds_3.1 h).1
    · have e : combine_zmod_values ch X₁ E X' k = X₁ k := funext fun ω => by simp [combine_zmod_values, hk]
      rw [e]
      exact (indep_pair_iff_probabilistic_independence_bounds_3.1 (h_det_is_unit_2 k)).1
  have hXY : ∀ k, measurable_wrt (combine_zmod_values ch X₁ E X' k) (shifted_pair (X₁ k) (shifted_pair (E k) (X' k))) := fun k ω ω' h => by
    simp only [shifted_pair, Prod.mk.injEq] at h
    simp only [combine_zmod_values, h.1, h.2.1, h.2.2]
  set y := w.build_mf_from_j_x N J (combine_zmod_values ch X₁ E X') with hy
  have hy0 : y.step_mean = 0 := by
    rw [hy, main_construction_data_additive_combinatorics_sieve.build_mf_from_j_x, main_construction_data_additive_combinatorics_sieve.multi_sieve_apply]
    exact w.sum_vanishes _ _ fun k _ => (J k.1).mean _ (h_det_unit k)
  have valuation_subring_integral : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have beta_in_t : 1 ≤ g.β * sc.T := by
    have hb : sc.T ^ c' ≤ g.β := hM.beta_T_bounds.2.2.2.1
    have h1 : 1 ≤ sc.T ^ c' := one_le_pow₀ (by linarith)
    nlinarith
  have hS1 : (1 : ℝ) ≤ S := by linarith [hM.h_z_lower_bound, hM.kappa_z_bound]
  have hST : S ≤ sc.T := (le_self_pow₀ hS1 (by omega)).trans hM.s_bound_t
  have h_section_relation : 2 * z ≤ sc.T := by
    have h1 : S ^ 2 ≤ S ^ c' := pow_le_pow_right₀ hS1 (by omega)
    nlinarith [hM.kappa_z_bound, hM.h_z_lower_bound, hM.s_bound_t]
  have h_sigma_9 : ∀ k : σ × Fin N, k.1 ∈ ch → H (R k) ≤ sc.T := by
    intro k hk
    have algebra_map_injective_2 : measurable_wrt (R k) (shifted_pair (X₁ k) (E k)) := fun ω ω' h => by
      simp only [shifted_pair, Prod.mk.injEq] at h
      simp only [R, h.1, h.2]
    have n_theta_pow_le_q : (ceiling_of_N k.1 : ℝ) ≤ q k.1 := by
      have h1 : (1 : ℝ) ≤ q' k.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have h2 : (1 : ℝ) ≤ (g.β * sc.T) ^ (2 * c') := one_le_pow₀ beta_in_t
      have h3 := h_log_le_transfer k.1 hk
      have h0 : (0 : ℝ) ≤ ceiling_of_N k.1 := Nat.cast_nonneg _
      calc (ceiling_of_N k.1 : ℝ) = ceiling_of_N k.1 * 1 * 1 := by ring
        _ ≤ ceiling_of_N k.1 * q' k.1 * (g.β * sc.T) ^ (2      * c') :=
          mul_le_mul (mul_le_mul_of_nonneg_left           h1 h0) h2 zero_le_one (by positivity)
        _ ≤ q k.1 := h3
    have zero_character_bounded_denominator : (0 : ℝ) < q k.1 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) < ceiling_of_N k.1 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    calc H (R k) ≤ H (shifted_pair (X₁ k) (E k)) := entropy_deterministic_map (hPl k) algebra_map_injective_2
      _ ≤ Real.log (Fintype.card (ZMod (q k.1) × ZMod (ceiling_of_N k.1))) := entropy_upper_bound_log_card (hPl k)
      _ = Real.log (q k.1) + Real.log (ceiling_of_N k.1) := by
          rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul zero_character_bounded_denominator.ne' quadratic_form_real_part_nonnegativity.ne']
      _ ≤ z + z := add_le_add (hF.log_q_le_t k.1) ((Real.log_le_log quadratic_form_real_part_nonnegativity n_theta_pow_le_q).trans (hF.log_q_le_t k.1))
      _ ≤ sc.T := by linarith
  have hip : -((((Fintype.card σ * N : ℕ) : ℝ)) * (100 * sc.e * sc.T)) ≤
      inner_product_form y (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => R k ω) := by
    have e1 : kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω k => R k ω) =
        span_of_finset_pairwise Finset.univ (fun k => (1 : ℝ≥0) • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant (R k)) := by
      rw [scalar_mul_sum_commute_2 _ h_ev_eq radius_bound, one_smul]
    have left_kernel_of_one_minus_eps : ∀ k : σ × Fin N, ((J k.1).Y (combine_zmod_values ch X₁ E X' k)).step_mean = 0 ∧
        stabilizer_of_coloring (shifted_pair (X₁ k) (shifted_pair (E k) (X' k))) ((J k.1).Y (combine_zmod_values ch X₁ E X' k)) := fun k =>
      ⟨(J k.1).mean _ (h_det_unit k), ((J k.1).fix _ (h_det_unit k)).mono (hXY k)⟩
    rw [hy, e1, main_construction_data_additive_combinatorics_sieve.build_mf_from_j_x, main_construction_data_additive_combinatorics_sieve.multi_sieve_apply, (block_2 hY left_kernel_of_one_minus_eps fun k => commute_bound k _ (radius_bound k) (h_approximable_result k) 1).2.2]
    have hc : ((Fintype.card σ * N : ℕ) : ℝ) = ∑ _k : σ × Fin N, (1 : ℝ) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hc, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [one_smul, one_mul]
    by_cases hk : k.1 ∈ ch
    · exact main_construction_data_additive_combinatorics_sieve.field_sieve_data.lower_bound_y_x_z w (J k.1) (h_det_unit k) (radius_bound k) (h_sigma_9 k hk)
    · have h_mul_le_mul_21 : k.1 ∉ A j := fun h => hk (hA j h)
      have inverse_complexity_factor : R k = fun _ => ((0 : ℕ), (0 : ℕ)) := funext fun ω => by simp [R, h_mul_le_mul_21, hk]
      rw [inverse_complexity_factor, W_const_eq_zero, inner_zero_right_normed_cone_structure_3]
      have := sc.chain_edge_lengths_positive
      nlinarith
  have height_of_finite_family_nonneg : 0 ≤ scaling_factor_spectral_character_approximation sc g := by
    unfold scaling_factor_spectral_character_approximation
    have := g.beta_pos_x
    positivity
  have ht : scaling_factor_spectral_character_approximation sc g ≤ 2 * z * g.β := by
    unfold scaling_factor_spectral_character_approximation
    have h1 : (sc.n : ℝ) * g.β ≤ z * g.β := mul_le_mul_of_nonneg_right hM.n_le_two_en g.beta_pos_x.le
    have h2 := hM.exp_neg_keta_le_three_pow
    have h3 : (0 : ℝ) ≤ sc.n * g.β := by have := g.beta_pos_x; positivity
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by nlinarith [hM.h_z_lower_bound, g.beta_pos_x])
      _ = 2 * z * g.β := by ring
  have he : sc.e * sc.T ^ 6 ≤ 1 := by
    have h_continuous_3 : 0 < sc.T ^ c' := by positivity
    have h1 : sc.T ^ 6 ≤ sc.T ^ c' := pow_le_pow_right₀ (by linarith) hc'
    have h2 : sc.e * sc.T ^ c' ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hM.beta_T_bounds.1.1 h_continuous_3.le
      rwa [inv_mul_cancel₀ h_continuous_3.ne'] at this
    have := sc.chain_edge_lengths_positive
    nlinarith
  have hnum := product_bound_by_ratio valuation_subring_integral (hM.h_z_lower_bound.trans hM.kappa_z_bound) hM.kappa_z_bound hST sc.chain_edge_lengths_positive.le he g.beta_pos_x.le ht
    (Nat.cast_nonneg (Fintype.card σ * N))
  have h_mem_z : Loc fun ω k => U k ω := locality_of_product_family h_measure_bound_5
  have h_stabilizer_35 : stabilizer_of_coloring (fun ω k => U k ω) (cc • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => U k ω) :=
    (fixed_set_of_cocycle_nonempty_closed _).1.smul _ _ (W_Z_satisfies_predicate h_mem_z)
  have hx0 : (cc • kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => U k ω).step_mean = 0 := by
    rw [step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, (loc_implies_of_construction h_mem_z).step_mean, mul_zero]
  have key := bilinear_form_shift_inequality hI (Q j) h_ae_linear.symm h_stabilizer_35 hx0 hy0 cc
  have cc_eq_inv_kt : (cc : ℝ) = scaling_factor_spectral_character_approximation sc g := Real.coe_toNNReal _ height_of_finite_family_nonneg
  have ideal_restriction_norm_bound : -(((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2)) ≤
      cc * inner_product_form y (kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant fun ω k => R k ω) := by
    rw [cc_eq_inv_kt]
    have := mul_le_mul_of_nonneg_left hip height_of_finite_family_nonneg
    nlinarith
  unfold main_construction_data_additive_combinatorics_sieve.apply_pl_b_to_v
  rw [h_subsolution, hcell]
  linarith

end spectral_character_approximation
