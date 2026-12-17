module
public import Proofs.squarefree_gap_sums

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

namespace implies_sum_decomposition

theorem ncard_equals_filter_card (N g : ℕ) :
    ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ first_squarefree_gap m = g}.ncard) =
      ((Finset.Icc 1 N).filter (fun m => Squarefree m ∧ first_squarefree_gap m = g)).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext m
  simp [and_assoc]

theorem sum_reindex_by_function_value (hB : radical_bounded_by_identity) (A : ℝ) (G N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N with Squarefree m ∧ first_squarefree_gap m ≤ G, (first_squarefree_gap m : ℝ) ^ A =
      ∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
        ({m : ℕ | 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ first_squarefree_gap m = g}.ncard : ℝ) := by
  set s := (Finset.Icc 1 N).filter (fun m => Squarefree m ∧ first_squarefree_gap m ≤ G)
  have hmaps : ∀ m ∈ s, first_squarefree_gap m ∈ Finset.Icc 1 G := by
    intro m hm
    obtain ⟨hm1, -, m_ge_three⟩ : m ∈ Finset.Icc 1 N ∧ Squarefree m ∧ first_squarefree_gap m ≤ G := by
      simpa [s] using hm
    exact Finset.mem_Icc.2 ⟨(hB m (Finset.mem_Icc.1 hm1).1).1, m_ge_three⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun g hg => ?_
  have h_g_dominates : g ≤ G := (Finset.mem_Icc.1 hg).2
  rw [Finset.sum_congr rfl (g := fun _ => (g : ℝ) ^ A) (fun m hm => by
    rw [(Finset.mem_filter.1 hm).2]), Finset.sum_const, nsmul_eq_mul, mul_comm, ncard_equals_filter_card]
  congr 3
  ext m
  simp only [s, Finset.mem_filter]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, h4⟩
    exact ⟨h1, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩
    exact ⟨⟨h1, h2, h4 ▸ h_g_dominates⟩, h4⟩

end implies_sum_decomposition

open implies_sum_decomposition in
theorem alias_of_main_theorem_3 : implies_sum_decomposition := by
  intro q_exists hB A G N
  rw [q_exists, ← sum_reindex_by_function_value hB, ← add_div]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not
    ((Finset.Icc 1 N).filter (fun m => Squarefree m)) (fun m => first_squarefree_gap m ≤ G)]
  simp only [Finset.filter_filter, not_le]

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
