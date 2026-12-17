module
public import Proofs.squarefree_gap_sums

public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

theorem main_theorem_6 : implies_radical_bounded := by
  intro h_defect_zero m hm
  obtain ⟨i, hi, hasFDeriv_im_of_hasDerivAt, hsq⟩ : ∃ i, 1 ≤ i ∧ i ≤ m ∧ Squarefree (m + i) := by
    by_contra h
    push Not at h
    exact lt_irrefl m (h_defect_zero m m hm h)
  have hmem : i ∈ {g : ℕ | 1 ≤ g ∧ Squarefree (m + g)} := ⟨hi, hsq⟩
  unfold first_squarefree_gap
  exact ⟨(Nat.sInf_mem ⟨i, hmem⟩).1, (Nat.sInf_le hmem).trans hasFDeriv_im_of_hasDerivAt⟩

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
