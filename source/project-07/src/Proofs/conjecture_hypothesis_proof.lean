module
public import Proofs.bivariate_poly_density

@[expose] public section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

open Polynomial

namespace nat_unbounded_in_finset

theorem exists_natural_not_in_finset_nat_unbounded_in_finset (S : Finset ℚ) : ∃ n : ℕ, (n : ℚ) ∉ S := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset
    (S.preimage ((↑) : ℕ → ℚ) Nat.cast_injective.injOn)
  exact ⟨n, fun h => hn (Finset.mem_preimage.mpr h)⟩

end nat_unbounded_in_finset

open nat_unbounded_in_finset in
theorem conjecture_hypothesis_proved : finite_polynomials_avoided := by
  intro L
  obtain ⟨x, hx⟩ := exists_natural_not_in_finset_nat_unbounded_in_finset (L.image fun l => l.1.eval 0)
  obtain ⟨y, hy⟩ := exists_natural_not_in_finset_nat_unbounded_in_finset
    (L.biUnion fun l => (l.1 - C (x : ℚ)).roots.toFinset.image fun r => l.2.eval r)
  refine ⟨x, y, fun l hl r h => hy ?_⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have kernel_nonzero : l.1 ≠ C (x : ℚ) := fun hc =>
    hx (Finset.mem_image.mpr ⟨l, hl, by rw [hc, eval_C]⟩)
  refine Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_image.mpr ⟨r, ?_, h₂⟩⟩
  exact Multiset.mem_toFinset.mpr (mem_roots_sub_C'.mpr ⟨kernel_nonzero, h₁⟩)

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
