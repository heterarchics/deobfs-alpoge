import Proofs.bounded_approx_enumeration

namespace computable_enumeration_number_fields

open NumberField IntermediateField Module

def computable_lattice_enumeration (L : (algebraic_closure_Q_abelian_variety_classification × algebraic_closure_Q_abelian_variety_classification) × ℕ → List (List algebraic_closure_Q_abelian_variety_classification × List (List (algebraic_closure_Q_abelian_variety_classification × List ℕ))))
    (b : ℕ) : Prop :=
  ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
    (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : proper_integral_group_scheme ℚ⟮α⟯, A.cover_structure b δ ∧ cone_lift_structure x A) ∧
      ∀ A : proper_integral_group_scheme ℚ⟮α⟯, A.cover_structure b δ → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), cone_lift_structure x A

def computable_list_existence : Prop := (∃ _ : Primcodable algebraic_closure_Q_abelian_variety_classification, computable_add_mul_on_algebraic_closure) ∧ ∀ [Primcodable algebraic_closure_Q_abelian_variety_classification],
  computable_add_mul_on_algebraic_closure → (elimination_height_bounds.height_bound_system → ∀ b, ∃ L, Computable L ∧ computable_lattice_enumeration L b) ∧
    (elimination_height_bounds.exists_computable_pair_relation_with_computability → ∃ L, Computable L ∧ ∀ b, computable_lattice_enumeration L b)

end computable_enumeration_number_fields
