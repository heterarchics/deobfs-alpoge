module
public import Proofs.squarefree_gap_density_5

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

namespace first_squarefree_gap_spec

theorem exists_squarefree_shift (m : ℕ) : {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)}.Nonempty := by
  obtain ⟨p, hmp, hp⟩ := Nat.exists_infinite_primes (m + 1)
  refine ⟨p - m, by omega, ?_⟩
  rw [Nat.add_sub_cancel' (by omega)]
  exact hp.squarefree

theorem squarefree_shift_witness (m : ℕ) : 1 ≤ first_squarefree_gap m ∧ Squarefree (m + first_squarefree_gap m) :=
  Nat.sInf_mem (exists_squarefree_shift m)

end first_squarefree_gap_spec

open first_squarefree_gap_spec in
theorem first_squarefree_gap_spec_holds : first_squarefree_gap_spec := by
  intro m g hg
  constructor
  · rintro rfl
    refine ⟨(squarefree_shift_witness m).2, fun i hi hig hsq => ?_⟩
    have hle : first_squarefree_gap m ≤ i := Nat.sInf_le ⟨hi, hsq⟩
    omega
  · rintro ⟨hsq, hnot⟩
    apply le_antisymm
    · exact Nat.sInf_le (⟨hg, hsq⟩ : g ∈ {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)})
    · by_contra hlt
      rw [not_le] at hlt
      exact hnot _ (squarefree_shift_witness m).1 hlt (squarefree_shift_witness m).2

end bounded_height_framework.squarefree_gap_density
