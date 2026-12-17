module

public import Proofs.sieve_construction
public import Proofs.measurable_partition_fiber
public import Proofs.index_restriction_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds.filtration_vanishing_and_bilinear_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : main_structure_spectral_character_approximation L}

theorem involution_idempotent (x : (L ≃ₐ[ℚ] L) × ℕ) : E.galois_action_shift (E.galois_action_shift x) = E.galois_action_shift x := by
  have hm : 0 < E.m₁ := E.m_one_ge_one
  have hq : (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (E.galois_action_shift x).2) / E.m₁ = 0 := by
    show (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (x.2 + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0
    rw [← Nat.sub_sub]
    generalize E.alg_closure_zmod_p_unitary_approximation_setup - 1 - x.2 = a
    apply Nat.div_eq_of_lt
    have h1 := Nat.div_add_mod a E.m₁
    have h2 := Nat.mod_lt a hm
    rw [mul_comm] at h1
    generalize a / E.m₁ * E.m₁ = t at h1 ⊢
    omega
  rw [show E.galois_action_shift (E.galois_action_shift x) = (E.dual_pair_condition_orthogonal_partial_sums_bilinear_forms⁻¹ ^ ((E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (E.galois_action_shift x).2) / E.m₁) * (E.galois_action_shift x).1,
    (E.galois_action_shift x).2 + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - (E.galois_action_shift x).2) / E.m₁ * E.m₁) from rfl, hq]
  simp

theorem i_lt_V_second (F : E.construction_parameters_structure) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.m_one_ge_one
  have hq : 0 < (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.relfinrank_bounded_by_prime; omega) hm
  show F.i < F.i + (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.alg_closure_zmod_p_unitary_approximation_setup - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem decomposition_identity_norm_automorphism_bounds (F : E.construction_parameters_structure) : F.constant_sigma_r = F.sigma_r_V + F.c := by
  funext τ k μ
  simp only [construction_parameters_structure.constant_sigma_r, construction_parameters_structure.sigma_r_V, construction_parameters_structure.c, main_structure_spectral_character_approximation.weighted_step_function, Pi.add_apply,
    ← Finset.sum_add_distrib, ← add_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  by_cases h : (τ, j) = F.V
  · have hj' := Finset.mem_range.mp hj
    have hV : E.galois_action_shift (τ, j) = (τ, j) := by
      rw [h]
      exact involution_idempotent (F.τ, F.i)
    rw [if_pos h, add_zero, main_energy_and_height_bounds.partition_weights_and_step_functions.weight_def_unfold]
    simp only [main_structure_spectral_character_approximation.single_pair_truncation]
    by_cases hk : k < F.r
    · rw [if_pos ⟨hj', hV, hk⟩, if_pos ⟨h, hk⟩]
    · rw [if_neg (fun hc => hk hc.2.2), if_neg (fun hc => hk hc.2)]
  · have h0 : E.single_pair_truncation F.σ F.r F.V τ j k = 0 := by
      simp only [main_structure_spectral_character_approximation.single_pair_truncation]
      rw [if_neg (fun hc => h hc.1)]
    rw [if_neg h, h0, zero_add]

theorem g_applied_m (F : E.construction_parameters_structure) : bounded_measurable_function.is_pull_family E.g F.m F.sigma_r_V := by
  unfold construction_parameters_structure.sigma_r_V
  refine main_energy_and_height_bounds.partition_weights_and_step_functions.step_function_family_is_simple E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · simp only [main_structure_spectral_character_approximation.single_pair_truncation]
    split_ifs
    · exact (Real.toNNReal_le_toNNReal (div_le_one_of_le₀ (F.filtration_bound k) E.A.coe_nonneg)).trans_eq
        Real.toNNReal_one
    · exact zero_le_one
  · simp only [main_structure_spectral_character_approximation.single_pair_truncation]
    by_cases hc : (τ, j) = F.V ∧ k + 1 < F.r
    · rw [if_pos hc, if_pos ⟨hc.1, by have := hc.2; omega⟩]
      exact Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (F.sigma_antitone (Nat.le_succ k)) E.A.coe_nonneg)
    · rw [if_neg hc]
      exact zero_le
  · simp only [main_structure_spectral_character_approximation.single_pair_truncation]
    rw [if_neg]
    rintro ⟨_, h⟩
    have := F.r_le
    omega

theorem bounded_automorphism_family_at_c (F : E.construction_parameters_structure) : bounded_measurable_function.is_pull_family E.g F.m F.c := by
  unfold construction_parameters_structure.c
  refine main_energy_and_height_bounds.partition_weights_and_step_functions.step_function_family_is_simple E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact main_energy_and_height_bounds.partition_weights_and_step_functions.weight_bounded_by_one_partition_fiber_structure E F.r (fun _ _ k => F.filtration_bound k) τ j k
  · split_ifs
    · exact le_rfl
    · exact main_energy_and_height_bounds.partition_weights_and_step_functions.weight_antitone_in_k E F.r (fun _ _ => F.sigma_antitone) τ j k
  · split_ifs
    · rfl
    · exact main_energy_and_height_bounds.partition_weights_and_step_functions.weight_vanishes_beyond_r E _ (F.r_le.trans hk) τ j

theorem bounded_automorphism_family_at_y (F : E.construction_parameters_structure) : bounded_measurable_function.is_pull_family E.g F.m F.y := by
  refine approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (fun τ j => ?_)
  simp only [single_embedding_indicator]
  split_ifs
  · exact F.f_eval_valuation_le_one.trans F.r_le
  · exact Nat.zero_le _

theorem bounded_automorphism_family_at_s (F : E.construction_parameters_structure) : bounded_measurable_function.is_pull_family E.g F.m F.s := by
  refine approximation_existence_and_bounds.bounded_implies_smooth_approximation_existence_and_bounds E (fun τ j => ?_)
  have hV := i_lt_V_second F
  have hf := F.f_eval_valuation_le_one
  have hr := F.r_le
  simp only [Pi.add_apply, single_embedding_indicator]
  split_ifs with h1 h2 <;> omega

end spectral_character_approximation.main_structure_spectral_character_approximation.sieve_construction_and_bounds.filtration_vanishing_and_bilinear_bound

end
