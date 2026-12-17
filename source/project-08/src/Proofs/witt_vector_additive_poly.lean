module
public import Proofs.bounded_index_witt
import Proofs.witt_product_congruence

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

def witt_vector_product_expression (c : ℕ → ℕ) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff k * ν ^ p ^ k) ^ i

variable (p) in
structure additive_polynomial_condition (c : ℕ → ℕ) : Prop where
  zero : c 0 = 1
  one : c 1 = 1
  add : ∀ (S : Type) [CommRing S], (p : S) = 0 → ∀ (n : ℕ) (ν : S), ν ^ p ^ n = 0 → ∀ ξ η : WittVector p S,
    witt_vector_product_expression c n (ξ + η) ν = witt_vector_product_expression c n ξ ν * witt_vector_product_expression c n η ν

theorem witt_product_commutes_with_ring_hom (c : ℕ → ℕ) (n : ℕ) {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (ξ : WittVector p S) (ν : S) : f (witt_vector_product_expression c n ξ ν) = witt_vector_product_expression c n (WittVector.map f ξ) (f ν) := by
  simp [witt_vector_product_expression, WittVector.map_coeff]

theorem exists_additive_polynomial_for_witt : ∃ c, additive_polynomial_condition p c := by
  obtain ⟨b, corollary_Q, hb1, hb⟩ := artin_hasse_witt_product.wilson_fermat_quotient_construction p
  refine ⟨fun i => (PadicInt.toZMod (b i)).val, by simp [corollary_Q, ZMod.val_one], by simp [hb1, ZMod.val_one], ?_⟩
  intro S _ hS n ν hν ξ η
  let f : ℤ_[p] →+* S := (ZMod.castHom (ringChar.dvd hS) S).comp PadicInt.toZMod
  have hf (i : ℕ) : ((PadicInt.toZMod (b i)).val : S) = f (b i) := ZMod.natCast_val _
  simpa only [witt_vector_product_expression, artin_hasse_witt_product.witt_product_def, hf] using artin_hasse_witt_product.witt_product_additive_nilpotent corollary_Q (hb n) f hν ξ η

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
