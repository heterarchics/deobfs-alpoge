module
public import Proofs.sieve_construction
public import Proofs.index_restriction_decomposition
public import Proofs.measurable_partition_fiber

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section section_x

private theorem sc_Y_at_least_one_option_indexed_sieve (sc : sieve_parameter_context) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
  linarith [(sc.scaled_component_has P hP).2]

private theorem second_component_ne_index {E : main_structure_spectral_character_approximation L} {τ : L ≃ₐ[ℚ] L} {i : ℕ} (hi : i + E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup) :
    (E.galois_action_shift (τ, i)).2 ≠ i := by
  have h1 := E.m_one_ge_one
  have hk : 1 ≤ (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - i) / E.m₁ := by
    rw [Nat.one_le_div_iff (by omega)]
    omega
  have h2 : 1 * E.m₁ ≤ (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - i) / E.m₁ * E.m₁ := Nat.mul_le_mul_right _ hk
  simp only [main_structure_spectral_character_approximation.galois_action_shift]
  omega

private theorem sum_of_evaluations_bounded_by_F_m {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) (τ' : L ≃ₐ[ℚ] L) (j : ℕ) :
    (single_embedding_indicator F.τ F.i F.f + single_embedding_indicator F.V.1 F.V.2 F.r) τ' j ≤ F.m := by
  have kernel_nonzero_2 : F.V.2 ≠ F.i := second_component_ne_index (E := E) (τ := F.τ) F.relfinrank_bounded_by_prime
  have hf := F.f_eval_valuation_le_one
  have hr := F.r_le
  simp only [Pi.add_apply, single_embedding_indicator]
  by_cases h1 : τ' = F.τ ∧ j = F.i
  · have h2 : ¬ (τ' = F.V.1 ∧ j = F.V.2) := fun h2 => kernel_nonzero_2 (h2.2.symm.trans h1.2)
    rw [if_pos h1, if_neg h2]
    omega
  · rw [if_neg h1]
    split_ifs <;> omega

private theorem bounded_automorphism_family_at_y {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) : bounded_measurable_function.is_pull_family E.g F.m F.y := by
  have hf := F.f_eval_valuation_le_one
  have hr := F.r_le
  refine approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E fun τ' j => ?_
  simp only [single_embedding_indicator]
  split_ifs <;> omega

private theorem bounded_automorphism_family_at_s {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) : bounded_measurable_function.is_pull_family E.g F.m F.s :=
  approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E fun τ' j => sum_of_evaluations_bounded_by_F_m F τ' j

private theorem counting_function_bounded_by_one {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.single_pair_truncation F.σ F.r F.V τ j k ≤ 1 := by
  unfold main_structure_spectral_character_approximation.single_pair_truncation
  split_ifs
  · have h1 : F.σ k / (E.A : ℝ) ≤ 1 := div_le_one_of_le₀ (F.filtration_bound k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

private theorem g_applied_m {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) : bounded_measurable_function.is_pull_family E.g F.m F.sigma_r_V := by
  unfold construction_parameters_structure.sigma_r_V
  apply main_energy_and_height_bounds.partition_weights_and_step_functions.step_function_family_is_simple E
  · exact counting_function_bounded_by_one F
  · intro τ j k
    unfold main_structure_spectral_character_approximation.single_pair_truncation
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, Nat.lt_of_succ_lt hc.2⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.sigma_antitone (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · intro τ j k hk
    have hr := F.r_le
    unfold main_structure_spectral_character_approximation.single_pair_truncation
    rw [if_neg]
    rintro ⟨-, h⟩
    omega

private theorem bounded_automorphism_family_at_c {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) : bounded_measurable_function.is_pull_family E.g F.m F.c := by
  unfold construction_parameters_structure.c
  apply main_energy_and_height_bounds.partition_weights_and_step_functions.step_function_family_is_simple E
  · intro τ j k
    split_ifs
    · exact zero_le_one
    · exact main_energy_and_height_bounds.partition_weights_and_step_functions.weight_bounded_by_one_partition_fiber_structure E F.r (fun _ _ k => F.filtration_bound k) τ j k
  · intro τ j k
    split_ifs
    · exact le_rfl
    · exact main_energy_and_height_bounds.partition_weights_and_step_functions.weight_antitone_in_k E F.r (fun _ _ => F.sigma_antitone) τ j k
  · intro τ j k hk
    split_ifs
    · rfl
    · exact main_energy_and_height_bounds.partition_weights_and_step_functions.weight_vanishes_beyond_r E _ (le_trans F.r_le hk) τ j

private theorem property_q1_holds {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) : is_admissible_packing E.w E.sc F.m F.q₁ := by
  obtain ⟨h1, h2⟩ := F.adm
  obtain ⟨hs, -, -⟩ := F.side
  have hY : (1 : ℝ) ≤ E.sc.Y ^ F.m := one_le_pow₀ (sc_Y_at_least_one_option_indexed_sieve E.sc)
  have h_q1_pos : 0 < F.q₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_q1_le_q_2 : F.q₁ ≤ F.q := by rw [F.q₁_eq]; exact Nat.div_le_self _ _
  have h_upsilon_nonneg : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hlo : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.sc_lo_sq_bound
    unfold main_structure_spectral_character_approximation.Υ
    push_cast
    exact this
  refine ⟨?_, ?_⟩
  · rcases Nat.lt_or_ge E.Υ 2 with lo_sq_bound | lo_sq_bound
    · have one_le_upsilon_2 : E.Υ = 1 := by omega
      have hq : F.q₁ = F.q := by    rw [F.q₁_eq, one_le_upsilon_2, Nat.div_one]
      rw [hq]
      exact h1
    · have hu : (2 : ℝ) ≤ E.Υ := by exact_mod_cast lo_sq_bound
      have hlt : F.q < (F.q₁ + 1) * E.Υ := by
        rw [F.q₁_eq]
        exact Nat.lt_div_mul_add h_upsilon_nonneg |>.trans_eq (by ring)
      have hlt' : (F.q : ℝ) < ((F.q₁ : ℝ) + 1) * E.Υ := by exact_mod_cast hlt
      have h_lo_le_upsilon : E.sc.lo ≤ (E.Υ : ℝ) := by
        rcases le_or_gt E.sc.lo 1 with h | h
        · linarith
        · nlinarith
      have e1 : E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3 < (F.q₁ : ℝ) + 1 := by
        have h4 : (E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3) * (E.Υ : ℝ) < ((F.q₁ : ℝ) + 1) * (E.Υ : ℝ) := by
          calc (E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3) * (E.Υ : ℝ) = E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 4 := by ring
            _ ≤ (F.q : ℝ) := hs
            _ < _ := hlt'
        exact lt_of_mul_lt_mul_right h4 (by positivity)
      have e2 : (E.Υ : ℝ) + 1 ≤ (E.Υ : ℝ) ^ 3 := by
        have hu0 : (0 : ℝ) ≤ E.Υ := by positivity
        have hsq : (4 : ℝ) ≤ (E.Υ : ℝ) ^ 2 := by nlinarith
        have h3 : (E.Υ : ℝ) * 4 ≤ (E.Υ : ℝ) * (E.Υ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq hu0
        nlinarith
      have eval_rename_sum_inr_eq_aeval_map : E.sc.Y ^ F.m * E.sc.lo ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) :=
        mul_le_mul_of_nonneg_left h_lo_le_upsilon (by positivity)
      have bounded_rational_projection_from_linear_map : E.sc.Y ^ F.m * ((E.Υ : ℝ) + 1) ≤ E.sc.Y ^ F.m * (E.Υ : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left e2 (by positivity)
      nlinarith
  · have nonvanishing_log_representation : Real.log F.q₁ ≤ Real.log F.q :=
      Real.log_le_log (by exact_mod_cast h_q1_pos) (by exact_mod_cast h_q1_le_q_2)
    calc (Fintype.card E.w.D : ℝ) * Real.log F.q₁ ≤ (Fintype.card E.w.D : ℝ) * Real.log F.q :=
          mul_le_mul_of_nonneg_left nonvanishing_log_representation (by positivity)
      _ ≤ E.sc.T := h2

end section_x

theorem all_properties_simultaneously : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c → ∀ F : E.construction_parameters_structure,
    E.parameter_size_constraints_complexity_degree_bounds F.m F.y F.q ∧ E.parameter_size_constraints_complexity_degree_bounds F.m F.y F.q₁ ∧ E.parameter_size_constraints_complexity_degree_bounds F.m F.sigma_r_V F.q ∧ E.parameter_size_constraints_complexity_degree_bounds F.m F.s F.q₁ ∧ E.parameter_size_constraints_complexity_degree_bounds F.m F.c F.q := by
  refine ⟨0, fun E _ F => ?_⟩
  have base : 1 ≤ F.m ∧ F.m ≤ E.sc.n ∧ (F.m : ℝ) ≤ E.Z := ⟨F.m_ge_one, F.m_le_n, F.m_le_z⟩
  exact ⟨⟨base.1, base.2.1, base.2.2, bounded_automorphism_family_at_y F, F.adm⟩, ⟨base.1, base.2.1, base.2.2, bounded_automorphism_family_at_y F, property_q1_holds F⟩,
    ⟨base.1, base.2.1, base.2.2, g_applied_m F, F.adm⟩, ⟨base.1, base.2.1, base.2.2, bounded_automorphism_family_at_s F, property_q1_holds F⟩,
    ⟨base.1, base.2.1, base.2.2, bounded_automorphism_family_at_c F, F.adm⟩⟩

theorem leq_s {E : main_structure_spectral_character_approximation L} (F : E.construction_parameters_structure) : ∀ τ k μ, F.sigma_r_V τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [construction_parameters_structure.sigma_r_V, construction_parameters_structure.s, main_structure_spectral_character_approximation.weighted_step_function, main_structure_spectral_character_approximation.mk_word]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hc : (τ, j) = F.V ∧ k < F.r
  · have h_ker_finrank_eq := hc.2
    have hV : single_embedding_indicator F.V.1 F.V.2 F.r τ j = F.r := by
      unfold single_embedding_indicator
      rw [if_pos ⟨congrArg Prod.fst hc.1, congrArg Prod.snd hc.1⟩]
    have h1 := counting_function_bounded_by_one F τ j k
    split_ifs with hk
    · calc E.single_pair_truncation F.σ F.r F.V τ j k * (E.union_of_sets_for_block j).indicator 1 μ
          ≤ 1 * (E.union_of_sets_for_block j).indicator 1 μ := mul_le_mul_of_nonneg_right h1 (zero_le)
        _ = _ := one_mul _
    · exfalso
      apply hk
      simp only [Pi.add_apply, hV]
      omega
  · have h0 : E.single_pair_truncation F.σ F.r F.V τ j k = 0 := by
      unfold main_structure_spectral_character_approximation.single_pair_truncation
      rw [if_neg hc]
    rw [h0, zero_mul]
    exact zero_le

end spectral_character_approximation.main_structure_spectral_character_approximation.option_indexed_sieve

end
