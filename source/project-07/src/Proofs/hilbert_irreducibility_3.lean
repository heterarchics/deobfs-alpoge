module
public import Proofs.bivariate_poly_density

@[expose] public section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

theorem holds_hilbert_irreducibility_main : polynomial_to_coverage := by
  intro h_remaining_9 h_intro_50 f hf
  have hbdd : BddBelow (Set.range (val f)) := by
    refine ⟨0, ?_⟩
    rintro _ hr
    rw [hf] at hr
    obtain ⟨n, rfl⟩ := hr
    exact Nat.cast_nonneg n
  obtain ⟨n, hn⟩ := h_intro_50 f (h_remaining_9 f hbdd)
  exact hn (hf ▸ ⟨n, rfl⟩)

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
