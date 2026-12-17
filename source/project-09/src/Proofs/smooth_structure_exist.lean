import Proofs.valuation_approximation

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.flat_approximation_data
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller.approximation_sandwich_bounds

theorem smooth_structure_existence_statement : existence_of_smooth_structure := by
  classical
  intro A d c₀ n b C J hA hB construct_jacket_instance
  have ht : (20 : ℝ) ≤ Real.log J := by
    have := hB.t_lower_bound.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have max_coefficient_norm : 3 ≤ Real.log J := by linarith
  have left_kernel_of_one_minus_eps : (20 : ℝ) ≤ J := hB.U36_one_plus_U_bound
  have hb2 : 2 ≤ b := le_trans (by norm_num) hB.b_lower_bound
  obtain ⟨hη, eta_bound⟩ := sieve_in_unit_interval max_coefficient_norm
  have h0 : (1 : ℝ) / 2 ≤ 1 / 2 := le_rfl
  have h1 : (1 : ℝ) / 2 < 1 := by norm_num
  have small : 3 * inverse_log_squared J < 1 - 1 / 2 := by
    have e1 : inverse_log_squared J ≤ 1 / 400 := by
      rw [inverse_log_squared, inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hL : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := sequence_finset (1 / 2) (inverse_log_squared J) (Real.log J ^ b) with hΛ
  have mem := finset_element_bounds h0 h1 hη eta_bound hL
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := construct_jacket_instance Λ (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (set_elements_strictly_increasing h0 hη eta_bound hL)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb2
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have p1 : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    have p2 := hB.growth_bound_ineq
    have two_pow_le_ack_three : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  choose ζ' coproduct_filter_object using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    exists_approx_congruence_approximation_sandwich_bounds_2 (hKN P h.1 h.2).2 hη.le (theta_eta_set_nonempty h0 h1 hη eta_bound hL small)
      (theta_eta_set_subset h0 h1 hη eta_bound low (high.trans h.1)) (theta_eta_set_card_bound h0 h1 hη eta_bound) (lam := log_pow_ceil b J)
      fun l hl => (mem l hl).2.trans log_pow_le_log_pow_ceil
  let ζ : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then pairing_map (𝒥 P h.1 h.2) else fun _ _ => 0
  let greedy_basis_inductive_2 : ∀ P : Nat.Primes, greedy_basis_inductive (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have good_set_exists : good_set_existence d b C J Λ ζ := ⟨max_coefficient_norm, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
    (set_cardinality_bound h0 h1 hη eta_bound).trans_eq ?_, 𝒥, fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩
  rotate_left
  · rw [inverse_log_squared, inv_pow, div_inv_eq_mul]
  · have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    funext σ _
    exact dif_pos hh
  have h_prime_bound_3 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
      approx_congruence_structure_approximation_sandwich_bounds_2 (inverse_log_squared J) Λ (log_pow_ceil b J) (greedy_basis_inductive_2 P) (ζ P) := by
    intro P h h'
    have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    exact (coproduct_filter_object P hh).congr (by funext σ _; exact dif_pos hh) (by funext σ _; exact dif_pos hh)
  exact ⟨⟨b, C, c₀, J, hA, hB, ζ, greedy_basis_inductive_2, good_set_exists, h_prime_bound_3⟩, rfl, rfl, rfl, rfl⟩

end bounded_height_framework.E.flat_approximation_data
