import Proofs.witt_filtration_axioms

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.algebraic_number_theory_minkowski
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)

namespace weak_weight_structure

theorem total_degree_bounds_for_substitutions (N n k t H len : ℕ) :
    (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * (H + 2) ^ (2 * len)) + n * N + N + 1) ≤
      ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 := by
  have hh : 1 ≤ (H + 2) ^ len := Nat.one_le_pow _ _ (by omega)
  rw [mul_comm 2 len, pow_mul]
  generalize (H + 2) ^ len = h at hh ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = N + n + k + t + 2 := ⟨_, rfl⟩
  rw [← hs]
  have h2 : 2 ≤ s := by omega
  have ht : t + 1 ≤ s := by omega
  have hn : n + 1 ≤ s := by omega
  have hnN : n * N + 1 ≤ s ^ 2 := by nlinarith
  have hw : (N + 2) * (k + 1) ≤ s ^ 2 := by nlinarith
  have hB : n * N + N + 1 ≤ s ^ 2 := by nlinarith
  have h_infimum : h ^ 2 ≤ h ^ 10 := Nat.pow_le_pow_right hh (by norm_num)
  have norm_le_one_2 : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ hh
  have h_matroid_closure : 9 ≤ s ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  have h_degree_triple_prop : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * h ^ 2) + n * N + N + 1)
      = (t + 1) * (8 * ((n + 1) * (n * N + 1) * ((N + 2) * (k + 1))) * h ^ 2 + (n * N + N + 1)) := by ring
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 2) := by gcongr
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 5 * h ^ 2) := by
        gcongr
        exact le_trans h_degree_triple_prop (Nat.le_mul_of_pos_right _ norm_le_one_2)
    _ = 9 * s ^ 6 * h ^ 2 := by ring
    _ ≤ s ^ 4 * s ^ 6 * h ^ 10 := Nat.mul_le_mul (Nat.mul_le_mul_right _ h_matroid_closure) h_infimum
    _ = (s * h) ^ 10 := by ring

end weak_weight_structure

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : matrix_step_function_data_structure p α β κ)

theorem D_c_at_least_four : 4 ≤ D.c := by
  have hh : 1 ≤ (D.H + 2) ^ D.len := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 ≤ (D.N + D.n + D.k + D.t + 2) * (D.H + 2) ^ D.len :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl _) hh)
  rw [D.derivation_recursive_formula]
  exact le_trans (by norm_num) (Nat.pow_le_pow_left h1 10)

theorem D_k_prime_bound : 4 * D.c ^ 2 ≤ D.k' :=
  calc 4 * D.c ^ 2 ≤ D.c * D.c ^ 2 := Nat.mul_le_mul_right _ D.D_c_at_least_four
    _ = D.c ^ 3 := by ring
    _ ≤ D.k' := D.c_cube_le_k

theorem D_c_upper_bound :
    (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main + D.n * D.N + D.N + 1) ≤ D.c := by
  rw [D.derivation_recursive_formula]
  exact weak_weight_structure.total_degree_bounds_for_substitutions D.N D.n D.k D.t D.H D.len

theorem D_decreasing_step {a : ℕ} (ha : a < D.len) :
    D.coefficient_def (a + 1) + D.lipschitz_evaluation_step_threshold_formula * ((D.H + 1) * (D.H + 2) ^ (a + 1)) ≤ D.coefficient_def a := by
  have hle : (D.H + 2) ^ (a + 1 + 1) ≤ (D.H + 2) ^ (D.len + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (D.H + 2) ^ (a + 1 + 1) = (D.H + 2) ^ (a + 1) + (D.H + 1) * (D.H + 2) ^ (a + 1) := by ring
  unfold coefficient_def
  rw [hsplit] at hle ⊢
  generalize (D.H + 1) * (D.H + 2) ^ (a + 1) = R at hle ⊢
  generalize (D.H + 2) ^ (a + 1) = Q at hle ⊢
  generalize (D.H + 2) ^ (D.len + 1) = P at hle ⊢
  generalize D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ D.len = L
  have hPQ : P - (Q + R) + R = P - Q := by omega
  rw [← hPQ, Nat.mul_add]
  omega

theorem D_plus_term_le {a : ℕ} (ha : a ≤ D.len) :
    D.coefficient_def a + (D.H + 2) ^ a * ((D.N + 1) * D.k) ≤ D.exponent_bound_witt_vector_filtration_main := by
  have hk : (D.N + 1) * D.k ≤ D.lipschitz_evaluation_step_threshold_formula := by unfold lipschitz_evaluation_step_threshold_formula; nlinarith
  unfold coefficient_def exponent_bound_witt_vector_filtration_main
  rcases Nat.eq_zero_or_pos D.len with h0 | hpos
  · obtain rfl : a = 0 := by omega
    simp only [h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  · have hX : 0 < D.H + 2 := by omega
    have hQ : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (D.len + 1) := Nat.pow_le_pow_right hX (by omega)
    have hP : (D.H + 2) ^ (D.len + 1) ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hL : (D.H + 2) ^ D.len ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hA : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right hX (by omega)
    calc D.lipschitz_evaluation_step_threshold_formula * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ D.len +
          (D.H + 2) ^ a * ((D.N + 1) * D.k)
        ≤ D.lipschitz_evaluation_step_threshold_formula * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ D.len +
          D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (a + 1) := by
          rw [Nat.mul_comm D.lipschitz_evaluation_step_threshold_formula ((D.H + 2) ^ (a + 1))]
          exact Nat.add_le_add_left (Nat.mul_le_mul hA hk) _
      _ = D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (D.len + 1) + D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ D.len := by
          rw [Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hQ]
      _ ≤ D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (2 * D.len) + D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (2 * D.len) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_left _ hL)
      _ = 2 * D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (2 * D.len) := by ring

theorem D_k_times_power_le_at_len : (D.H + 2) ^ D.len * D.k ≤ D.coefficient_def D.len := by
  have hk : D.k ≤ D.lipschitz_evaluation_step_threshold_formula := by unfold lipschitz_evaluation_step_threshold_formula; nlinarith
  unfold coefficient_def
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_comm D.lipschitz_evaluation_step_threshold_formula]
  exact Nat.mul_le_mul_left _ hk

theorem D_times_power_le {a : ℕ} (ha : a < D.len) : (D.H + 2) ^ (a + 1) * D.lipschitz_evaluation_step_threshold_formula ≤ D.exponent_bound_witt_vector_filtration_main := by
  have hle : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold exponent_bound_witt_vector_filtration_main
  calc (D.H + 2) ^ (a + 1) * D.lipschitz_evaluation_step_threshold_formula ≤ (D.H + 2) ^ (2 * D.len) * D.lipschitz_evaluation_step_threshold_formula := Nat.mul_le_mul_right _ hle
    _ ≤ 2 * ((D.H + 2) ^ (2 * D.len) * D.lipschitz_evaluation_step_threshold_formula) := Nat.le_mul_of_pos_left _ (by norm_num)
    _ = 2 * D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (2 * D.len) := by ring

end matrix_step_function_data_structure
end bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
