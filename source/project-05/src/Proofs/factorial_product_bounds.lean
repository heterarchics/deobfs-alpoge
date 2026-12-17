module
public import Proofs.succ_coprime_definability

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem prime_divides_factorial_product_bound {l : List ℕ} {b p : ℕ} (hl : ∀ a ∈ l, a ≤ b) (hp : p.Prime)
    (h : p ∣ (l.map Nat.factorial).prod) : p ≤ b := by
  obtain ⟨x, hx, hdx⟩ := (Nat.Prime.prime hp).dvd_prod_iff.1 h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  exact ((Nat.Prime.dvd_factorial hp).1 hdx).trans (hl a ha)

private theorem list_nonempty_has_maximum {l : List ℕ} (h : l ≠ []) : ∃ M ∈ l, ∀ a ∈ l, a ≤ M := by
  have kernel_nonzero : l.toFinset.Nonempty := by simpa [List.toFinset_nonempty_iff] using h
  exact ⟨l.toFinset.max' kernel_nonzero, List.mem_toFinset.1 (Finset.max'_mem _ kernel_nonzero),
    fun a ha => Finset.le_max' _ a (List.mem_toFinset.2 ha)⟩
theorem factorial_product_descending_factorial_decomposition {n : ℕ} {l : List ℕ} (hn : 2 ≤ n) (hl : ∀ a ∈ l, 2 ≤ a ∧ a + 2 ≤ n)
    (H_product_rule : (l.map Nat.factorial).prod = n.factorial) :
    ∃ m b : ℕ, ∃ l' : List ℕ, 2 ≤ m ∧ 2 * m < n ∧ 2 ≤ b ∧ b + m ≤ n ∧ b ∈ l' ∧
      (∀ a ∈ l', 2 ≤ a ∧ a ≤ b) ∧ (l'.map Nat.factorial).prod = n.descFactorial m := by
  have h_last_bound : l ≠ [] := by
    rintro rfl
    have h1 : 1 < n.factorial := Nat.one_lt_factorial.2 (by omega)
    simp at H_product_rule
    omega
  obtain ⟨M, hM, h_comap_ideal⟩ := list_nonempty_has_maximum h_last_bound
  obtain ⟨hM2, h_power_ineq_3⟩ := hl M hM
  obtain ⟨p, hp, hMp, hp_le_two_mul⟩ := Nat.exists_prime_lt_and_le_two_mul M (by omega)
  have hlt : n < 2 * M := by
    by_contra hle
    have hpn : p ∣ n.factorial := (Nat.Prime.dvd_factorial hp).2 (by omega)
    rw [← H_product_rule] at hpn
    have := prime_divides_factorial_product_bound h_comap_ideal hp hpn
    omega
  have hsplit : M.factorial * ((l.erase M).map Nat.factorial).prod = n.factorial :=
    (List.prod_map_erase Nat.factorial hM).trans H_product_rule
  have hdesc : M.factorial * n.descFactorial (n - M) = n.factorial := by
    have := Nat.factorial_mul_descFactorial (n := n) (k := n - M) (by omega)
    rwa [show n - (n - M) = M by omega] at this
  have h_prod_bound_2 : ((l.erase M).map Nat.factorial).prod = n.descFactorial (n - M) :=
    Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos M) (hsplit.trans hdesc.symm)
  have generator_difference : l.erase M ≠ [] := by
    intro h0
    rw [h0] at hsplit
    simp only [List.map_nil, List.prod_nil, mul_one] at hsplit
    have := (Nat.factorial_lt (by omega : 0 < M)).2 (by omega : M < n)
    omega
  obtain ⟨b, hb, hbmax⟩ := list_nonempty_has_maximum generator_difference
  have hsub : ∀ a ∈ l.erase M, a ∈ l := fun a ha => List.mem_of_mem_erase ha
  have bm_def : b ≤ M := h_comap_ideal b (hsub b hb)
  refine ⟨n - M, b, l.erase M, by omega, by omega, (hl b (hsub b hb)).1, by omega, hb,
    fun a ha => ⟨(hl a (hsub a ha)).1, hbmax a ha⟩, h_prod_bound_2⟩

end valuation_height_bounds_4
