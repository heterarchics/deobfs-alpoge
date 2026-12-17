module
public import Proofs.bounded_index_witt_vector
import Proofs.witt_ghost_polynomial

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

def witt_vector_product_expression (c : ℕ → ℕ) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff k * ν ^ p ^ k) ^ i

variable (p) in
structure witt_vector_multiplicative_function (c : ℕ → ℕ) : Prop where
  zero : c 0 = 1
  one : c 1 = 1
  add : ∀ (S : Type) [CommRing S], (p : S) = 0 → ∀ (n : ℕ) (ν : S), ν ^ p ^ n = 0 →
    ∀ ξ η : WittVector p S,
    witt_vector_product_expression c n (ξ + η) ν = witt_vector_product_expression c n ξ ν * witt_vector_product_expression c n η ν

theorem witt_vector_operation_commutes_with_ring_hom (c : ℕ → ℕ) (n : ℕ) {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (ξ : WittVector p S) (ν : S) : f (witt_vector_product_expression c n ξ ν) = witt_vector_product_expression c n (WittVector.map f ξ) (f ν) := by
  simp only [witt_vector_product_expression, map_prod, map_sum, map_mul, map_pow, map_natCast, WittVector.map_coeff]

theorem exists_witt_vector_operation : ∃ c, witt_vector_multiplicative_function p c := by
  obtain ⟨b, h0, h1, left_kernel_of_one_minus_eps⟩ := artin_hasse_witt_product.artin_hasse_approximation_existence p
  refine ⟨fun i => (PadicInt.toZMod (b i)).val, by simp [h0, ZMod.val_one],
    by simp [h1, ZMod.val_one], fun S _ hS n ν hν ξ η => ?_⟩
  have := artin_hasse_witt_product.witt_vector_artin_additivity h0 (left_kernel_of_one_minus_eps n)
    ((ZMod.castHom (ringChar.dvd hS) S).comp PadicInt.toZMod) hν ξ η
  simpa [witt_vector_product_expression, artin_hasse_witt_product.witt_product_def, ← ZMod.natCast_val] using this

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
