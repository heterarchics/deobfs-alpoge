module
public import Proofs.weighted_sum_distributivity
public import Proofs.measurable_partition_fiber

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_existence.counting_function_order_bounds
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

theorem counting_function_bounded_by_one (F : E.construction_parameters_structure) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.single_pair_truncation F.σ F.r F.V τ j k ≤ 1 := by
  unfold main_structure_spectral_character_approximation.single_pair_truncation
  split_ifs
  · have h1 : F.σ k / (E.A : ℝ) ≤ 1 := div_le_one_of_le₀ (F.filtration_bound k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

theorem y_leq_s (F : E.construction_parameters_structure) : ∀ τ k μ, F.y τ k μ ≤ F.s τ k μ := by
  intro τ k μ
  simp only [construction_parameters_structure.y, construction_parameters_structure.s, main_structure_spectral_character_approximation.mk_word, Pi.add_apply]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exfalso
    omega
  · exact zero_le
  · exact le_rfl

theorem leq_s (F : E.construction_parameters_structure) : ∀ τ k μ, F.sigma_r_V τ k μ ≤ F.s τ k μ := by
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

theorem order (F : E.construction_parameters_structure) :
    (∀ τ j μ, F.y τ j μ ≤ F.s τ j μ) ∧ (∀ τ j μ, F.sigma_r_V τ j μ ≤ F.s τ j μ) ∧ F.constant_sigma_r = F.sigma_r_V + F.c :=
  ⟨y_leq_s F, leq_s F, decomposition_identity_norm_automorphism_bounds F⟩

end spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_existence.counting_function_order_bounds

end
