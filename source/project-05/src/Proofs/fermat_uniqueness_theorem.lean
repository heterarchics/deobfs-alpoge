module
public import Proofs.fermat_power_sum_uniqueness

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

open diophantine_approximation_height_bounds valuation_height_bounds_4

namespace fermat_type_no_solution

private lemma no_solution_fermat_type (hR : fermat_coprime_reduction_equal_sums_powers_main_3) (hT : radical_and_fermat_bounds)
    (K : ℕ → ℕ) (hK : abc_approximation_property_def K) (N x y z : ℕ) (hN : K 0 + 7 ≤ N) (hx : 0 < x) (hy : 0 < y)
    (h : x ^ N + y ^ N = z ^ N) : False := by
  obtain ⟨X, Y, Z, hX, hY, hXY, h_x_le_z_plus_y⟩ := hR N x y z (by omega) hx hy h
  exact hT K hK N X Y Z hX hY hXY h_x_le_z_plus_y hN

end fermat_type_no_solution

open fermat_type_no_solution in
theorem main_uniqueness_theorem_equal_sums_powers_main_3 : fermat_type_no_solution := by
  intro valuation_compat_expansion implies_chain_step r_ge_four hV4 h_implication_2 cumulative_implication K κ C hK hC N hN a b a' b' hab hab' heq
  unfold threshold_bound_formula_equal_sums_powers_main at hN
  have valuation_bound_submodule_2 : N ≠ 0 := by omega
  rcases Nat.eq_zero_or_pos b with hb | hb
  · obtain rfl : a = 0 := by omega
    subst hb
    have h0 : b' ^ N = 0 := by
      rw [zero_pow valuation_bound_submodule_2, add_zero] at heq
      omega
    have : b' = 0 := (pow_eq_zero_iff valuation_bound_submodule_2).mp h0
    omega
  rcases Nat.eq_zero_or_pos b' with hb' | hb'
  · obtain rfl : a' = 0 := by omega
    subst hb'
    have h0 : b ^ N = 0 := by
      rw [zero_pow valuation_bound_submodule_2, add_zero] at heq
      omega
    have : b = 0 := (pow_eq_zero_iff valuation_bound_submodule_2).mp h0
    omega
  rcases Nat.eq_zero_or_pos a with ha | ha <;> rcases Nat.eq_zero_or_pos a' with ha' | ha'
  · subst ha ha'
    rw [zero_pow valuation_bound_submodule_2, zero_add, zero_add] at heq
    exact ⟨rfl, Nat.pow_left_injective valuation_bound_submodule_2 heq⟩
  · subst ha
    rw [zero_pow valuation_bound_submodule_2, zero_add] at heq
    exact (no_solution_fermat_type valuation_compat_expansion implies_chain_step K hK N a' b' b (by omega) ha' hb' heq.symm).elim
  · subst ha'
    rw [zero_pow valuation_bound_submodule_2, zero_add] at heq
    exact (no_solution_fermat_type valuation_compat_expansion implies_chain_step K hK N a b b' (by omega) ha hb heq).elim
  · by_cases h1 : a = a'
    · subst h1
      exact ⟨rfl, Nat.pow_left_injective valuation_bound_submodule_2 (Nat.add_left_cancel heq)⟩
    by_cases h2 : a = b'
    · subst h2
      have h_place_height_2 : b ^ N = a' ^ N := by omega
      have : b = a' := Nat.pow_left_injective valuation_bound_submodule_2 h_place_height_2
      omega
    exfalso
    obtain ⟨g, A, B, A', B', hg, rfl, rfl, rfl, rfl, hcop, hE⟩ :=
      r_ge_four N a b a' b' (by omega) ha hb ha' hb' heq
    have hA : 0 < A := Nat.pos_of_mul_pos_left ha
    have hB : 0 < B := Nat.pos_of_mul_pos_left hb
    have hA' : 0 < A' := Nat.pos_of_mul_pos_left ha'
    have hB' : 0 < B' := Nat.pos_of_mul_pos_left hb'
    have h_le_a : A ≠ A' := fun h => h1 (by rw [h])
    have hAB' : A ≠ B' := fun h => h2 (by rw [h])
    exact cumulative_implication κ C hC N A B A' B' hA hB hA' hB' h_le_a hE (h_implication_2 N A B A' B' hcop)
      (hV4 N A B A' B' (by omega) hA hB hA' hB' h_le_a hAB' hE) (by omega)

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
