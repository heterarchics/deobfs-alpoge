module
public import Proofs.field_encoding_injectivity
public import Proofs.galois_ideal_height_bound

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace additive_combinatorics_sieve.Field

theorem entropy_admissibility.galois_invariance_of_property {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {supported_by_K_only : ℝ} {m0 : ℕ}
    (hL : entropy_admissibility h supported_by_K_only m0) (τ : L ≃ₐ[ℚ] L) : field_good_constant (h.basis_poly_term τ) supported_by_K_only := by
  exact
    { one_le := le_trans (by norm_num) hL.hundred
      card_le := hL.norm_le_total_norm
      cover := hL.cover τ
      coordinate_norm_upper_bound := fun a j => (hL.house τ a).1 j
      house_bound_by_infinite_places_place_valuation_product_bounds := fun a => (hL.house τ a).2 }

end additive_combinatorics_sieve.Field
