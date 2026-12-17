import Proofs.vandermonde_row_invariance

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open bounded_height_framework.algebraic_number_theory_minkowski entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller

theorem existence_implication_prop_instance : existence_implication_prop := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.extension_homomorphism_existence hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.prime_bound_3; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
