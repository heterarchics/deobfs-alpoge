import Proofs.ramification_uniformization_2

namespace computable_enumeration_number_fields

open NumberField IntermediateField Module

def proper_integral_group_scheme.cover_structure {K : intermediate_field_Q_abelian_variety_classification} (A : proper_integral_group_scheme K) (b : ℕ) (δ : 𝓞 K) : Prop :=
  A.topological_krull_dim_nat_ramification_uniformization ≤ b ∧ ∀ w, δ ∉ w.asIdeal → A.ramification_condition_ramification_uniformization w

def computable_list_characterizes_property (L : (algebraic_closure_Q_abelian_variety_classification × algebraic_closure_Q_abelian_variety_classification) × ℕ → List (List algebraic_closure_Q_abelian_variety_classification × List (List (algebraic_closure_Q_abelian_variety_classification × List ℕ))))
    (b : ℕ) : Prop :=
  ∀ α [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
    (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : proper_integral_group_scheme ℚ⟮α⟯, A.cover_structure b (2 * δ) ∧ cone_lift_structure x A) ∧
      ∀ A : proper_integral_group_scheme ℚ⟮α⟯, A.cover_structure b (2 * δ) → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), cone_lift_structure x A

def main_conjecture : Prop := ∀ [Primcodable algebraic_closure_Q_abelian_variety_classification], computable_add_mul_on_algebraic_closure →
  (elimination_height_bounds.height_bound_system → ∀ b, ∃ L, Computable L ∧ computable_list_characterizes_property L b) ∧
    (elimination_height_bounds.exists_computable_pair_relation_with_computability → ∃ L, Computable L ∧ ∀ b, computable_list_characterizes_property L b)

end computable_enumeration_number_fields
