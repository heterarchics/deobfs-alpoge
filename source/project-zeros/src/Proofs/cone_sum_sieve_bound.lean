module

public import Proofs.empty_module

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.main_sieve_estimates

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open Classical in
theorem cone_sum_bound_main_sieve_estimates {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}
    (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η)
    {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) {D : ℕ} (hD : 0 < D) (generic_point_support : η ≤ 1 / D)
    (p n : ℕ) [Fact p.Prime] (main_result_q_submodule_and_formal_series : k ≤ n) {T : Type} [Fintype T] [DecidableEq T] (τ : T)
    (A : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D → T → ℕ → ℝ → ℝ≥0)
    (hA : ∀ x, (x.1.2, x.2) ∈ valid_slice_index_set k r D (64 * k) → A x τ = weight_function_for_triple f h η x.1.1)
    (hA₀ : ∀ x τ', (x.1.2, x.2) ∈ valid_slice_index_set k r D (64 * k) → τ' ≠ τ →
      A x τ' = grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun _ => 0) h η)
    (hA₁ : ∀ x τ', (x.1.2, x.2) ∉ valid_slice_index_set k r D (64 * k) →
      A x τ' = grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k)
        (combined_weight_element_with_hbar (n := k) f h η r h x.1.1 (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) h η n)) h η) :
    ∑ x : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) × T, additive_combinatorics_sieve.Cone.defect_log p n
        (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h x.1.1.1
          (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2) (A x.1 x.2) ≤
      (N : ℝ) * k * M * (r + 1) * Fintype.card T * 4 * k := by
  classical
  have hz : count_active_slices (0 : ℕ → ℝ → ℝ≥0) h η n = fun _ => 0 := by
    funext k'
    simp only [count_active_slices]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ cubic_diophantine_bound_for_helper_fn
    have hlt : h * Real.exp (k' * η) < h * Real.exp ((k' + 1) * η) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by nlinarith)) hh
    have h1 := cubic_diophantine_bound_for_helper_fn _ hlt le_rfl
    simp at h1
  have hnn : ∀ a b : ℕ → ℝ → ℝ≥0, 0 ≤ additive_combinatorics_sieve.Cone.defect_log p n a b := fun a b =>
    Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have homogeneous_component_id : ∀ a : ℕ → ℝ → ℝ≥0, additive_combinatorics_sieve.Cone.defect_log p n a a = 0 := fun a =>
    Finset.sum_eq_zero fun _ _ => by simp [entropy_decomposition_determinant.module_map_teichmuller.l2_distance_squared]
  have log_height_bound : ∀ (x : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) (τ' : T),
      additive_combinatorics_sieve.Cone.defect_log p n (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h x.1.1
          (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) (A x τ') ≤
        additive_combinatorics_sieve.Cone.defect_log p n (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h x.1.1
          (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2)
          (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h x.1.1
            (if τ' = τ then x.1.2 else Fin.rev x.1.2)) x.2) h η n)) h η) := by
    intro x τ'
    by_cases hx : (x.1.2, x.2) ∈ valid_slice_index_set k r D (64 * k)
    · have hx' := hx
      simp only [valid_slice_index_set, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      obtain ⟨hi, hα, hα'⟩ := hx'
      by_cases ht : τ' = τ
      · rw [if_pos ht, ht, hA x hx,
          slice_of_equals f h_ball_bound_2 hβ₀ hh hη hr x.1.1 x.1.2 hi (by positivity) hD _ hα hα', homogeneous_component_id]
        exact hnn _ _
      · rw [if_neg ht, hA₀ x τ' hx ht,
          slice_of_reversed_is_zero f h_ball_bound_2 hβ₀ hh hη hr x.1.1 x.1.2 hi (by positivity) hD _ hα, hz]
    · rw [hA₁ x τ' hx]
  calc _ ≤ ∑ x : (((Fin N × Fin k × Fin M) × Fin (r + 1)) × Fin D) × T, additive_combinatorics_sieve.Cone.defect_log p n
          (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h x.1.1.1
            (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2)
          (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h x.1.1.1
            (if x.2 = τ then x.1.1.2 else Fin.rev x.1.1.2)) x.1.2) h η n)) h η) :=
        Finset.sum_le_sum fun x _ => log_height_bound x.1 x.2
    _ = ∑ y : (Fin N × Fin k × Fin M) × Fin (r + 1), ∑ τ' : T, ∑ α : Fin D, additive_combinatorics_sieve.Cone.defect_log p n
          (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h y.1 (if τ' = τ then y.2 else Fin.rev y.2)) α)
          (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h y.1
            (if τ' = τ then y.2 else Fin.rev y.2)) α) h η n)) h η) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ ≤ ∑ _y : (Fin N × Fin k × Fin M) × Fin (r + 1), ∑ h_sum_lt_one : T, (4 * k : ℝ) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun τ' _ => ?_
        exact (Fin.sum_univ_eq_sum_range (fun a : ℕ => additive_combinatorics_sieve.Cone.defect_log p n
          (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h y.1 (if τ' = τ then y.2 else Fin.rev y.2)) a)
          (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h y.1
            (if τ' = τ then y.2 else Fin.rev y.2)) a) h η n)) h η)) D).le.trans
          (cone_sum_bound_and_property f h_ball_bound_2 hβ₀ hh hη hr hk y.1 _ hD generic_point_support p n main_result_q_submodule_and_formal_series).1
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.main_sieve_estimates
