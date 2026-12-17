module

public import Proofs.vandermonde_row_invariance
public import Proofs.zeta_measure_existence

@[expose] public section

noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
open spectral_character_approximation.witt_vector_p_adic_framework entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller

theorem existence_implication_prop_instance : existence_implication_prop := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.extension_homomorphism_existence hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.prime_bound_2; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals
