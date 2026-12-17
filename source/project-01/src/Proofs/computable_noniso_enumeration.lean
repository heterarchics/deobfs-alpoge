import Proofs.computable_ideal_enumeration

namespace computable_enumeration_number_fields

open CategoryTheory NumberField IntermediateField Module

def pairwise_disjoint_classification (L : (algebraic_closure_Q_abelian_variety_classification × algebraic_closure_Q_abelian_variety_classification) × ℕ → List (List algebraic_closure_Q_abelian_variety_classification × List (List (algebraic_closure_Q_abelian_variety_classification × List ℕ))))
    (b : ℕ) : Prop := computable_lattice_enumeration L b ∧ ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
  (L ((α, (δ : ℚ⟮α⟯)), b)).Pairwise fun x y => ∀ A B : proper_integral_group_scheme ℚ⟮α⟯, cone_lift_structure x A → cone_lift_structure y B →
    IsEmpty (A.toGrp ≅ B.toGrp)

def computable_enumeration_existence : Prop := ∀ [Primcodable algebraic_closure_Q_abelian_variety_classification], computable_add_mul_on_algebraic_closure →
  (elimination_height_bounds.height_bound_system → ∀ b, ∃ L, Computable L ∧ pairwise_disjoint_classification L b) ∧
    (elimination_height_bounds.exists_computable_pair_relation_with_computability → ∃ L, Computable L ∧ ∀ b, pairwise_disjoint_classification L b)

end computable_enumeration_number_fields
