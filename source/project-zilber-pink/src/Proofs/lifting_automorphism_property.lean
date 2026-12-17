import Proofs.spectral_diophantine_framework

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Top
open Matrix Lie

def lifting_property_def_spectral_diophantine_framework : Prop := ∀ m (L' : structure_alt_jac m), ∀ J' ∈ special_mu_set L', ∀ E' r A (P' : root_data_structure L' J' E' (r := r) A ⊤) E, matrix_entrywise_bounded_analytic E' → matrix_entrywise_bounded_analytic E → E' ≤ E →
  ∃ (n : ℕ) (L : structure_alt_jac n) (φ : Matrix (Fin n) (Fin m) ℤ), embedding_data_automorphic_transfer_framework L L' φ ∧ delta_to_real_matrix φ *ᵥ J' ∈ special_mu_set L ∧
    (⊤ ≤ Submodule.span ℚ {v | ∃ (ω : sq_matrix n ℚ) (x : vec_2 m ℚ), (∀ z, ω * ad L ℚ z = ad L ℚ z * ω) ∧
      v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
    ∃ P : root_data_structure L (delta_to_real_matrix φ *ᵥ J') E A ⊤, P.normalization_structure ∧ P.μ = P'.μ
theorem automorphism_property_from_embedding_extension (h : lifting_property_def_spectral_diophantine_framework) : algebra_extension_step := fun m L' J' a E' r A P' E b c d =>
  let ⟨n, L, φ, x, y, _, z⟩ := h m L' J' a E' r A P' E b c d
  ⟨n, L, φ, x, y, z⟩
end almost_complex_lattice_automorphic.Top
