module
public import Proofs.fermat_power_sum_uniqueness

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

namespace four_integer_vector_property

theorem four_integer_vector_satisfies_property {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hac : a ≠ c) (block_sign_matrix : a ≠ d) (h : a + b = c + d) :
    valuation_height_bounds_4.no_proper_subsum_zero ![a, b, -c, -d] := by
  intro s kernel_nonzero hs
  obtain ⟨x, hx⟩ := kernel_nonzero
  obtain ⟨y, hy⟩ : ∃ y, y ∉ s := by
    by_contra! cubic_diophantine_bound_for_helper_fn
    exact hs (Finset.eq_univ_of_forall cubic_diophantine_bound_for_helper_fn)
  have hsum : ∑ i ∈ s, ![a, b, -c, -d] i
      = ∑ i, if i ∈ s then ![a, b, -c, -d] i else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hsum, Fin.sum_univ_four]
  have opaque_X_property_from_group_data : (0 : Fin 4) ∈ s ∨ (1 : Fin 4) ∈ s ∨ (2 : Fin 4) ∈ s ∨ (3 : Fin 4) ∈ s := by
    fin_cases x <;> simp_all
  have hout : (0 : Fin 4) ∉ s ∨ (1 : Fin 4) ∉ s ∨ (2 : Fin 4) ∉ s ∨ (3 : Fin 4) ∉ s := by
    fin_cases y <;> simp_all
  by_cases h0 : (0 : Fin 4) ∈ s <;> by_cases h1 : (1 : Fin 4) ∈ s <;>
    by_cases h2 : (2 : Fin 4) ∈ s <;> by_cases h3 : (3 : Fin 4) ∈ s <;>
    simp [h0, h1, h2, h3] at opaque_X_property_from_group_data hout ⊢ <;> omega

end four_integer_vector_property

open four_integer_vector_property in
theorem nontrivial_power_sum_main_result : four_integer_vector_property := by
  intro N A B A' B' hN hA hB hA' hB' h_le_a hAB' heq
  have valuation_bound_submodule_2 : N ≠ 0 := by omega
  have hinj : Function.Injective fun n : ℕ => n ^ N := Nat.pow_left_injective valuation_bound_submodule_2
  refine four_integer_vector_satisfies_property (a := (A : ℤ) ^ N) (b := (B : ℤ) ^ N) (c := (A' : ℤ) ^ N)
    (d := (B' : ℤ) ^ N) (by positivity) (by positivity) (by positivity) (by positivity) ?_ ?_
    (by exact_mod_cast heq)
  · intro h
    exact h_le_a (hinj (by exact_mod_cast h))
  · intro h
    exact hAB' (hinj (by exact_mod_cast h))

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
