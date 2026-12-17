import Mathlib

set_option autoImplicit false
noncomputable section
namespace automorphic_forms.sl2_triple_structure_analytic_structural_axioms

section
variable {A : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (is_toric_image_set : Set A → Prop)

def ring_like_structure_on_relation (W : Set A) : Prop := ∃ T ⊆ 𝓕, W = {p ∈ X | ∀ f ∈ T, f p = 0}
def is_irreducible_component_irreducible_component_dimension_3 (W : Set A) : Prop :=
  ring_like_structure_on_relation X 𝓕 W ∧ W.Nonempty ∧ ∀ Y Z, ring_like_structure_on_relation X 𝓕 Y → ring_like_structure_on_relation X 𝓕 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def irreducible_chain_indices (W : Set A) : Set ℕ :=
  {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 (c i) ∧ c i ⊆ W}
def dim (W : Set A) : ℕ := sSup (irreducible_chain_indices X 𝓕 W)
def codimension_irreducible_component_dimension_3 (W : Set A) : ℤ := (sInf {n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : ℕ) - (dim X 𝓕 W : ℤ)
def is_maximal_irreducible_in (V W : Set A) : Prop := is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W ∧ W ⊆ V ∧
  ∀ W', is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W' → W ⊂ W' → W' ⊆ V → codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W < codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W'
def defect_condition (S V W : Set A) : Prop :=
  ∃ T, is_toric_image_set T ∧ T ⊆ S ∧ Maximal (fun Y => is_irreducible_component_irreducible_component_dimension_3 X 𝓕 Y ∧ Y ⊆ V ∩ T) W ∧
    dim X 𝓕 V + dim X 𝓕 T < dim X 𝓕 W + dim X 𝓕 S
def finite_witness_set : Prop := ∀ V, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V → {W | is_maximal_irreducible_in X 𝓕 is_toric_image_set V W}.Finite
def finite_cover_exists_irreducible_component_dimension_3 : Prop :=
  ∀ S V, is_toric_image_set S → is_irreducible_component_irreducible_component_dimension_3 X 𝓕 V → V ⊆ S → ∃ 𝒬 : Set (Set A), 𝒬.Finite ∧
    (∀ Q ∈ 𝒬, defect_condition X 𝓕 is_toric_image_set S V Q) ∧ ∀ W, defect_condition X 𝓕 is_toric_image_set S V W → ∃ Q ∈ 𝒬, W ⊆ Q
def relation_image_theta_series_lie_algebra (R : A → A → Prop) (D : Set A) : Set A := {q | ∃ p ∈ D, R p q}
def small_leading_coefficient (R : A → A → Prop) (N : ℕ) : Prop :=
  ((∀ p ∈ X, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 (relation_image_theta_series_lie_algebra R {p})) ∧ (∀ W, ring_like_structure_on_relation X 𝓕 W → relation_image_theta_series_lie_algebra R W = W) ∧
    (∀ S, is_toric_image_set S → is_irreducible_component_irreducible_component_dimension_3 X 𝓕 S) ∧ IsGreatest (irreducible_chain_indices X 𝓕 X) N ∧
    ∀ W, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → ∃ S, IsLeast {S | is_toric_image_set S ∧ W ⊆ S} S) ∧
  finite_witness_set X 𝓕 is_toric_image_set ∧ finite_cover_exists_irreducible_component_dimension_3 X 𝓕 is_toric_image_set
end

end automorphic_forms.sl2_triple_structure_analytic_structural_axioms
