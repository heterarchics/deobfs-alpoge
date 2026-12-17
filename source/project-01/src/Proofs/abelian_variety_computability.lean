import Proofs.ramification_uniformization

namespace abelian_variety_classification

open NumberField Module

abbrev solution_set_type_abelian_variety_computability_2 := ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Finset (witness_data_type_abelian_variety_classification (Fin n → ℚ))

def computable_solution_set_abelian_variety_computability_2 (Φ : solution_set_type_abelian_variety_computability_2) : Prop := ∃ F : (ℕ × List (List (List ℤ))) × List ℚ × ℕ → List (witness_data_type_abelian_variety_classification (List ℚ)),
  Computable F ∧ ∀ n T δ b x, x ∈ F ((n, .ofFn fun i => .ofFn fun j => .ofFn (T i j)), .ofFn δ, b) ↔
    ∃ y ∈ Φ (n := n) T δ b, (y.1.map .ofFn, y.2.map (·.map (Prod.map .ofFn id))) = x

def unique_extension_property_abelian_variety_classification (Φ : solution_set_type_abelian_variety_computability_2) : Prop := ∀ (K : intermediate_field_Q_abelian_variety_classification) n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, basis_multiplication_table β T → δ ≠ 0 →
  (∀ x ∈ Φ T (β.equivFun δ) b, (∃ A : proper_integral_group_scheme K, cone_lift_structure (β.equivFun.symm ·) x A) ∧
    ∀ A : proper_integral_group_scheme K, cone_lift_structure (β.equivFun.symm ·) x A → A.cover_structure b δ ∧
      ∀ B : proper_integral_group_scheme K, CategoryTheory.Iso B.toGrp A.toGrp → cone_lift_structure (β.equivFun.symm ·) x B) ∧
    ∀ A : proper_integral_group_scheme K, A.cover_structure b δ → ∃! x, x ∈ Φ T (β.equivFun δ) b ∧ cone_lift_structure (β.equivFun.symm ·) x A

end abelian_variety_classification
