module
public import Proofs.quadratic_field_height_bounds_4

@[expose] public section

noncomputable section

namespace valuation_height_bounds_3.quadratic_field_height_bounds

def cospherical_extraction_property (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, pairwise_rational_distance S → T ⊆ S → B < T.encard →
    EuclideanGeometry.Cospherical T →
      ∃ T' ⊆ S, (S \ T').encard ≤ 3 ∧ EuclideanGeometry.Cospherical T'

def uniform_cospherical_extraction : Prop := ∀ B : ℕ, collinear_subset_existence B → cospherical_extraction_property (B + 7)

def collinear_or_cospherical_decomposition (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), rational_distance_set S → N < S.encard →
    ∃ T ⊆ S, (Collinear ℝ T ∧ (S \ T).encard ≤ 4) ∨
      (EuclideanGeometry.Cospherical T ∧ (S \ T).encard ≤ 3)

def combined_decomposition_property : Prop :=
  ∀ N B : ℕ, euclidean_plane_large_set_collinear_or_cospherical N → cospherical_extraction_property B → collinear_or_cospherical_decomposition (N + B + 4)

end valuation_height_bounds_3.quadratic_field_height_bounds
