import Proofs.algebraically_closed_field_iso

namespace ring_automorphism_lifting.K

open MvPolynomial
variable {A ι κ : Type} [CommRing A]

theorem ring_hom_factors_through_galois {L : Type} [Field L] [Countable L] (f g : L →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = g x := by
  exact complex_ring_aut_extension f g

theorem fixed_point_in_subfield {Ω : Type} [Field Ω] [IsAlgClosed Ω] (q : ℕ) [ExpChar Ω q] (K : Subfield Ω)
    {x : Ω} (h : ∀ σ : Ω ≃+* Ω, (∀ a ∈ K, σ a = a) → σ x = x) : ∃ n, x ^ q ^ n ∈ K := by
  have := Subfield.expChar K q
  obtain ⟨n, a, ha⟩ := fixed_element_is_separably_algebraic (k := K) q (a := x) fun σ hσ => h σ fun a ha => hσ ⟨a, ha⟩
  exact ⟨n, ha ▸ a.2⟩

end ring_automorphism_lifting.K
