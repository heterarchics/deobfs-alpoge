module

public import Proofs.weighted_sum_construction_3
public import Proofs.approximation_construction_bounds
public import Proofs.binomial_triangular_matrix
public import Proofs.cone_decomposition_validity
public import Proofs.weighted_sum_step_decomposition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.cone_construction_equidistribution
open spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

namespace cone_membership_upper_bound

theorem cone_bound_from_g (g : Parameters) {m n : ℕ} (hmn : m ≤ n) (i₀ kl uniform_zero_bound : ℕ) (α : is_norm_on_R2 1 m) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound α) := by
  refine ⟨fun j => ?_, ?_, fun j μ => ?_, fun j hj => ?_⟩
  · unfold pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul ((measurable_const.indicator measurableSet_Ioc))
  · refine ⟨∑ i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound), ((m : ℝ≥0) + 1), fun j μ => ?_⟩
    unfold pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems
    refine Finset.sum_le_sum fun i _ => ?_
    have hind : (g.pairing_map i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
      by_cases h : μ ∈ g.pairing_map i <;> simp [h]
    have hc : (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤
        (m : ℝ≥0) + 1 := by
      split_ifs
      · calc ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) ≤ ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) := by
              rcases Nat.eq_zero_or_pos m with h0 | h0
              · simp [h0]
              · exact div_le_self (by positivity) (by
                  have : (1 : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast h0
                  calc (1 : ℝ≥0) ≤ m := this
                    _ ≤ 5 * m := by nlinarith)
          _ ≤ (m : ℝ≥0) + 1 := by
              have : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast (by omega)
              exact this.trans (le_add_of_nonneg_right zero_le_one)
      · exact le_add_of_nonneg_left (by positivity)
      · positivity
    calc _ ≤ ((m : ℝ≥0) + 1) * 1 := mul_le_mul' hc hind
      _ = _ := mul_one _
  · unfold pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
    split_ifs with h1
    · exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity)
    all_goals first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · funext μ
    unfold pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems
    refine Finset.sum_eq_zero fun i _ => ?_
    have h1 : m - (α.2 : ℕ) - j = 0 := by omega
    have h2 : ¬ j < m := by omega
    simp [h1, h2]

theorem g_map_bounded_by_one (g : Parameters) {m : ℕ} (i₀ kl uniform_zero_bound : ℕ) (α : is_norm_on_R2 1 m) (j : ℕ) (μ : ℝ) :
    pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound α j μ ≤ 1 := by
  have hcf : ∀ i, (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ 1 := by
    intro i
    split_ifs
    · refine div_le_one_of_le₀ ?_ (zero_le)
      have h1 : ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) ≤ (m : ℝ≥0) := by
        exact_mod_cast (by omega : m - (α.2 : ℕ) - j ≤ m)
      exact h1.trans (le_mul_of_one_le_left (zero_le) (by norm_num))
    · exact le_rfl
    · exact zero_le_one
  by_cases hμ : ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound), μ ∈ g.pairing_map i
  · obtain ⟨i, hi, h_is_integral_8⟩ := hμ
    unfold pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems
    rw [Finset.sum_eq_single i]
    · rw [Set.indicator_of_mem h_is_integral_8, Pi.one_apply, mul_one]
      exact hcf i
    · intro b _ hb
      have : μ ∉ g.pairing_map b := fun h => Set.disjoint_left.mp (g.disjoint_intervals hb) h h_is_integral_8
      rw [Set.indicator_of_notMem this, mul_zero]
    · intro h
      exact absurd hi h
  · have h0 : pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound α j μ = 0 := by
      unfold pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems
      refine Finset.sum_eq_zero fun i hi => ?_
      have : μ ∉ g.pairing_map i := fun h => hμ ⟨i, hi, h⟩
      rw [Set.indicator_of_notMem this, mul_zero]
    rw [h0]
    exact zero_le_one

end cone_membership_upper_bound

theorem cone_smul_and_separation {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (g : Parameters) {m : ℕ} (hmn : m ≤ sc.n)
    (hm : (5 * m : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ)) (i₀ kl uniform_zero_bound : ℕ) {N₁ : ℕ} [NeZero N₁]
    (convexity_majorization_property : ∀ α : Unit × Fin (m + 1), w.field_sieve_data sc N₁ (pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), α.2)))
    (hN : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁) (h_mem_cast : Real.log N₁ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    approximation_condition_sieve_approximation sc (sc.τ / sc.T) (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (convexity_majorization_property α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (fun P E => if h : 7 ≤ (P : ℕ) then additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), i)) (fun o i => E o ((), i)) else 0)
      (zmod_equidistribution_main.sieve_decay_power sc 6) ∧
    matrix_word_data.shift_invariance_bounds (approximation_data_field_sieve_construction.smul (5 * m : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (convexity_majorization_property α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (sc.G ^ 4) (sc.G ^ 30) (1 / sc.T) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc' : ((5 * m : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have hnm : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hst : ∀ α : Unit × Fin (m + 1), additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n (pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), α.2)) :=
    fun α => cone_membership_upper_bound.cone_bound_from_g g hmn i₀ kl uniform_zero_bound _
  obtain ⟨h_approx_cond_14, log_height_rational_bound⟩ := sieve_equidistribution.approximation_bounds.main_construction_bounds_approximation_bounds_3 (w := w) (Φ := Unit) (r := m) eval2_homogeneous_scaling_compatible_embedding_lifting N₁ (5 * m : ℝ≥0) hc'
    (a' := fun α => pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), α.2)) hst
    (fun α j μ => cone_membership_upper_bound.g_map_bounded_by_one g i₀ kl uniform_zero_bound _ j μ) convexity_majorization_property hnm hN (fun _ => h_mem_cast)
  refine ⟨?_, log_height_rational_bound⟩
  intro X hX
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (h_approx_cond_14 X hX) le_rfl fun P _ h E hE h_alg_map_nonzero => ?_
  have key : (if h : 7 ≤ (P : ℕ) then additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h) sc.n
        (fun i => (5 * m : ℝ≥0) • pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), i)) (fun o i => E o ((), i)) else 0) =
      (5 * m : ℝ≥0) • sieve_equidistribution.conditional_main_term P sc.n (fun (φ : Unit) (l : Fin (m + 1)) =>
        pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), (φ, l).2)) E (some 0) := by
    unfold sieve_equidistribution.conditional_main_term
    split_ifs with h7
    · rw [Finset.univ_unique, finprod_singleton]
      have trunc_error_bound : uniform_random_variable fun o (l : Fin (m + 1)) => E o ((), l) :=
        uniform_random_variable.equiv_reindex (E := fun α o => E o α) hE (i := fun l : Fin (m + 1) => ((), l))
          fun a b hab => congrArg Prod.snd hab
      have e0 : cone_family_by_option_int (w.sys P h7) sc.n (fun l => pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), l))
          (fun o l => E o ((), l)) (some 0) =
          additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P h7) sc.n (fun l => pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), l))
            (fun o l => E o ((), l)) := by
        simp only [cone_family_by_option_int, cone_with_integer_shift, binomial_power_matrix, Int.cast_zero, at_zero_is_one, Matrix.one_mulVec]
      rw [e0]
      exact additive_combinatorics_sieve.Cone.smul_rational_approximation_construction (w.sys P h7) (fun i => hst ((), i)) _ trunc_error_bound
    · rw [normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3]
  beta_reduce
  rw [key]
  exact h E hE h_alg_map_nonzero

end spectral_character_approximation.normalization_structure.cone_construction_equidistribution
