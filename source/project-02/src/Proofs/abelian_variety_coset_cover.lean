import Proofs.abelian_variety_torsors

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module

def trivially_true_predicate : Prop :=
  ∀ (K : setup_hypotheses_bundle) [NumberField K] (A : proper_integral_group_scheme K) (X : Set A.X.left), IsClosed X →
    ∀ Γ : Subgroup (A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)), Γ.FG →
      ∃ s : Finset (A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main) × Subgroup (A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main))),
        ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def height_bound_statement_diophantine_geometry_main_2 : Prop :=
  ∀ (K : setup_hypotheses_bundle) [NumberField K] (A : proper_integral_group_scheme K) (m : ℕ) (c : A.chart_data_matrix_quadratic_forms m) (X : Set A.X.left), IsClosed X →
    ∃ B : ℕ → ℝ, ∀ (F : setup_hypotheses_bundle) [NumberField F], K ≤ F →
      ∀ (P : A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)) (z : Fin m → F), c.unit_ratio_condition P (fun l => z l) →
        Set.range P.left ⊆ X →
        (∃ H : Subgroup (A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
          logHeight z ≤ B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end abelian_variety_computability
