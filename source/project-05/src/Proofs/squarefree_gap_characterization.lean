module
public import Proofs.squarefree_gap_density_2

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

namespace squarefree_gap_characterization

theorem squarefree_iff_no_prime_square_divides (n : ℕ) : Squarefree n ↔ ∀ p : ℕ, p.Prime → ¬ p ^ 2 ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  simp only [sq]

theorem squarefree_run_iff_z_smooth_run_squarefree_gap_characterization {z g m : ℕ}
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) (i : ℕ) (hi : i ≤ g) :
    Squarefree (m + i) ↔ squarefree_below_bound z (m + i) := by
  rw [squarefree_iff_no_prime_square_divides]
  constructor
  · exact fun h p hp _ => h p hp
  · intro h p hp hdvd
    by_cases hpz : p ≤ z
    · exact h p hp hpz hdvd
    · exact H ⟨i, hi, p, hp, by omega, hdvd⟩

theorem first_squarefree_gap_characterization (sieve_nonzero_cond : first_squarefree_gap_spec) {z g m : ℕ} (hg : 1 ≤ g)
    (H : ¬ ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i) :
    (Squarefree m ∧ first_squarefree_gap m = g) ↔ minimal_squarefree_gap z g m := by
  have e := squarefree_run_iff_z_smooth_run_squarefree_gap_characterization H
  have e0 : Squarefree m ↔ squarefree_below_bound z m := by simpa using e 0 (Nat.zero_le g)
  rw [sieve_nonzero_cond m g hg, minimal_squarefree_gap, e0, e g le_rfl]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun i => forall_congr' fun _ => forall_congr' fun h2 => by rw [e i h2.le]

theorem ncard_bound_by_complement (P Q B : ℕ → Prop) (N : ℕ) (h : ∀ m, ¬ B m → P m → Q m) :
    {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m}.ncard ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m}.ncard + {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by
  have hsub : {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ P m} ⊆
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m} ∪ {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m} := by
    rintro m ⟨h1, h2, hP⟩
    by_cases hB : B m
    · exact Or.inr ⟨h1, h2, hB⟩
    · exact Or.inl ⟨h1, h2, h m hB hP⟩
  have hfin : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Q m} ∪ {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}).Finite :=
    (Set.finite_Iic N).subset fun m hm => hm.elim (fun h => h.2.1) fun h => h.2.1
  exact (Set.ncard_le_ncard hsub hfin).trans (Set.ncard_union_le _ _)

end squarefree_gap_characterization

open squarefree_gap_characterization in
theorem main_implication_a_equal_sums_powers_main_3 : squarefree_gap_characterization := by
  intro sieve_nonzero_cond h_vanishing_graded z g N hz hg
  set B : ℕ → Prop := fun m => ∃ i ≤ g, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ^ 2 ∣ m + i
  have h1 := ncard_bound_by_complement (fun m => Squarefree m ∧ first_squarefree_gap m = g) (minimal_squarefree_gap z g) B N
    fun m hB hP => (first_squarefree_gap_characterization sieve_nonzero_cond hg hB).1 hP
  have h2 := ncard_bound_by_complement (minimal_squarefree_gap z g) (fun m => Squarefree m ∧ first_squarefree_gap m = g) B N
    fun m hB hP => (first_squarefree_gap_characterization sieve_nonzero_cond hg hB).2 hP
  have hB := h_vanishing_graded z g N hz
  have c1 : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ first_squarefree_gap m = g}.ncard : ℝ) ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ minimal_squarefree_gap z g m}.ncard +
        {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by exact_mod_cast h1
  have c2 : ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ minimal_squarefree_gap z g m}.ncard : ℝ) ≤
      {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ first_squarefree_gap m = g}.ncard +
        {m : ℕ | 1 ≤ m ∧ m ≤ N ∧ B m}.ncard := by exact_mod_cast h2
  rw [abs_sub_le_iff]
  constructor <;> linarith

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
