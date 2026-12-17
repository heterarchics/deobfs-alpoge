import Proofs.chart_height_diophantine

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField

def finitely_generated_coset_decomposition_for_torque : Prop :=
  ∀ (K : setup_hypotheses_bundle) [NumberField K] (A : proper_integral_group_scheme K) (X : Set A.X.left), IsClosed X →
    ∀ Γ Γ₀ : Subgroup (A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)), Γ₀.FG → (∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) →
      ∃ s : Finset (A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main) × Subgroup (A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main))),
        ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

namespace torque_structure

def finitely_generated_coset_decomposition_for_torque : Prop :=
  ∀ (K : setup_hypotheses_bundle) [NumberField K] (G : torque_structure K) (X : Set G.X.left), IsClosed X →
    ∀ Γ Γ₀ : Subgroup G.pointed_stalk_hom, Γ₀.FG → (∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) →
      ∃ s : Finset (G.pointed_stalk_hom × Subgroup G.pointed_stalk_hom), ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def unconditional_special_subvariety_conjecture_diophantine_geometry_main : Prop :=
  ∀ (K : setup_hypotheses_bundle) [NumberField K] (G : torque_structure K) (X : Set G.X.left), IsClosed X →
    ∃ s : Finset (G.pointed_stalk_hom × Subgroup G.pointed_stalk_hom),
      ∀ P, (IsOfFinOrder P ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

end torque_structure
end abelian_variety_computability
