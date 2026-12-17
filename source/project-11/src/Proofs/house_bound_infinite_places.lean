import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm

section

namespace multivariate_polynomial_homogeneous.power_basis_discriminant

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

theorem house_bound_by_ring_hom_image (x : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ B) : house x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 h

theorem house_bound_by_infinite_places_power_basis_discriminant (x : F) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B :=
  power_basis_discriminant.house_bound_by_ring_hom_image x hB fun φ => by
    simpa [InfinitePlace.apply] using h (InfinitePlace.mk φ)

theorem place_le_house_height_and_lattice_definitions (w : InfinitePlace F) (x : F) : w x ≤ house x :=
  w.norm_embedding_eq x ▸ norm_embedding_le_house x w.embedding

theorem card_algebra_maps_eq_finite_rank : Fintype.card (F →ₐ[ℚ] ℂ) = finrank ℚ F :=
  AlgHom.card ℚ F ℂ

theorem algebraic_integer_norm_at_least_one {x : 𝓞 F} (hx : x ≠ 0) : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| :=
  mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)

theorem product_of_galois_embeddings_equals_norm (x : 𝓞 F) :
    ∏ σ : F →ₐ[ℚ] ℂ, ‖σ (x : F)‖ = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  rw [← norm_prod, ← Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), ← Algebra.coe_norm_int x]
  simp

end multivariate_polynomial_homogeneous.power_basis_discriminant
