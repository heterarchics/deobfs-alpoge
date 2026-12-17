module

public import Proofs.weighted_sum_construction_3
import Proofs.cone_decomposition_validity
import Proofs.cone_construction_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.cone_construction_equidistribution
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

private theorem a_measurable {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {F : product_finite_type → σ → ZMod (p ^ n)}
    (hF : uniform_random_variable F) (α : σ) : uniform_random_variable fun ω => F ω α :=
  ((indep_pi_iff (E := fun α ω => F ω α)).1 hF).1 α

theorem scalar_mul_preserves_bound {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n a) (t : ℝ≥0) : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem cone_unit_satisfies (n : ℕ) : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (additive_combinatorics_sieve.Cone.truncate_at_j n 1) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold additive_combinatorics_sieve.Cone.truncate_at_j; split_ifs <;> exact measurable_const
  · unfold additive_combinatorics_sieve.Cone.truncate_at_j; split_ifs <;> simp
  · unfold additive_combinatorics_sieve.Cone.truncate_at_j; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold additive_combinatorics_sieve.Cone.truncate_at_j; rw [if_neg (by omega)]

theorem step_function_eq_cone_smul (n : ℕ) (c : ℝ≥0) :
    (fun j (_ : ℝ) => if j < n then c else 0) = c • additive_combinatorics_sieve.Cone.truncate_at_j n 1 := by
  funext j μ
  simp only [additive_combinatorics_sieve.Cone.truncate_at_j, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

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
    have hc : (if i₀ ≤ i then ((m - (α.2 : ℕ) - j : ℕ) : ℝ≥0) / (5 * m) else if j < m then 1 else 0) ≤ (m : ℝ≥0) + 1 := by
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

theorem main_decomposition_via_fin {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (r m k n : ℕ) (g : Parameters) (i₀ kl uniform_zero_bound : ℕ) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (hmn : m ≤ n) (E : product_finite_type → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : uniform_random_variable fun o (i : Fin (m + 1)) => E o ((), i)) :
    build_cone_element_from (w := w) r m k n g i₀ kl uniform_zero_bound P E =
      span_of_finset_pairwise Finset.univ (fun i : Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • kernel_quotient_path_construction (w.core P).W' fun o => E o ((), i)) ⊞₂
      additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), i)) fun o i => E o ((), i) := by
  have hA : ∀ i : Fin (m + 1), additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (((5 * r - k : ℕ) : ℝ≥0) • additive_combinatorics_sieve.Cone.truncate_at_j n 1) := fun _ =>
    scalar_mul_preserves_bound (cone_unit_satisfies n) _
  have hB : ∀ i : Fin (m + 1), additive_combinatorics_sieve.decreasing_truncated_sequence_prop n ((5 * m : ℝ≥0) • pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), i)) := fun i =>
    scalar_mul_preserves_bound (cone_bound_from_g g hmn i₀ kl uniform_zero_bound _) _
  have hsplit : make_tuple r m k n g i₀ kl uniform_zero_bound = (fun _ => ((5 * r - k : ℕ) : ℝ≥0) • additive_combinatorics_sieve.Cone.truncate_at_j n 1) +
      fun i => (5 * m : ℝ≥0) • pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), i) := by
    funext i j μ
    simp only [make_tuple, Pi.add_apply, Pi.smul_apply, smul_eq_mul, additive_combinatorics_sieve.Cone.truncate_at_j]
    split_ifs <;> simp
  unfold build_cone_element_from
  rw [dif_pos hP, hsplit, additive_combinatorics_sieve.Cone.additive_rational_approximation_construction _ hA hB hE]
  congr 1
  unfold additive_combinatorics_sieve.Cone.cone_module_from_family
  refine finset_sum_congr_modular_pair_constructions fun i _ => ?_
  beta_reduce
  rw [additive_combinatorics_sieve.Cone.cone_construction_smul _ (cone_unit_satisfies n) _ (a_measurable hE i), additive_combinatorics_sieve.Cone.cone_constant_one_identity _ w.rational_linear_map_integrality le_rfl (a_measurable hE i)]
  congr 2
  funext o
  exact ZMod.natCast_zmod_val _

theorem main_decomposition_via_unit_prod_fin {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} (r m k n : ℕ) (g : Parameters) (i₀ kl uniform_zero_bound : ℕ) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    (hmn : m ≤ n) (E : product_finite_type → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n))
    (hE : uniform_random_variable fun o (i : Fin (m + 1)) => E o ((), i)) :
    build_cone_element_from (w := w) r m k n g i₀ kl uniform_zero_bound P E =
      span_of_finset_pairwise Finset.univ (fun α : Unit × Fin (m + 1) =>
        ((5 * r - k : ℕ) : ℝ≥0) • kernel_quotient_path_construction (w.core P).W' fun o => E o α) ⊞₂
      additive_combinatorics_sieve.Cone.cone_module_from_family (w.sys P hP) n
        (fun i => (5 * m : ℝ≥0) • pairing_pattern_structure.weighted_sum_indicator_sieve_approximation_main_theorems g (κ := 1) i₀ kl uniform_zero_bound ((0 : Fin 1), i)) fun o i => E o ((), i) := by
  rw [main_decomposition_via_fin r m k n g i₀ kl uniform_zero_bound P hP hmn E hE]
  congr 1
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := (w.sys P hP).existence_orthogonal_cone_family (E := fun (i : Fin (m + 1)) ω => E ω ((), i)) hE
  let f : Fin (m + 1) ↪ Unit × Fin (m + 1) := ⟨fun i => ((), i), fun a b h => (Prod.mk.inj h).2⟩
  have huniv : Finset.map f Finset.univ = Finset.univ := by
    ext ⟨u, i⟩
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨i, rfl⟩
  rw [← huniv, convex_set_exists.sum_embedding_map f]
  · rfl
  · intro i _
    have h1 := additive_combinatorics_sieve.Cone.cone_constant_one_identity (w.sys P hP) w.rational_linear_map_integrality (le_refl n) (a_measurable hE i)
    have h2 := additive_combinatorics_sieve.Cone.cone_construction_smul (w.sys P hP) (cone_unit_satisfies n) ((5 * r - k : ℕ) : ℝ≥0) (a_measurable hE i)
    have hx : ((5 * r - k : ℕ) : ℝ≥0) • kernel_quotient_path_construction (w.core P).W' (fun o => E o (f i)) =
        mollifier_function_construction (w.sys P hP) n (((5 * r - k : ℕ) : ℝ≥0) • additive_combinatorics_sieve.Cone.truncate_at_j n 1) (fun ω => E ω ((), i)) := by
      rw [h2, h1]
      congr 2
      funext o
      exact (ZMod.natCast_zmod_val _).symm
    rw [hx]
    exact hmem i _ (additive_combinatorics_sieve.Cone.cone_construction_forms_cone _ (scalar_mul_preserves_bound (cone_unit_satisfies n) _))

end spectral_character_approximation.normalization_structure.cone_construction_equidistribution
