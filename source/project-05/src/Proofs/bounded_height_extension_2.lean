import Proofs.chart_height_diophantine

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module

def bounded_height_extension_condition (α : ℕ → ℕ) : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) (r : ℕ) (c : A.chart_data_matrix_quadratic_forms (r + 1)) (X : Set A.X.left), IsClosed X →
    ∃ (g : ℕ) (𝓗 : ℕ → Finset (Subgroup (A.pointed_stalk_hom (algebraMap K integral_log_derivative)))), ∀ (F : intermediate_field_Q_abelian_variety_classification) [NumberField F], K ≤ F →
      ∀ (P : A.pointed_stalk_hom (algebraMap K integral_log_derivative)) (n : ℕ) (z : Fin (r + 1) → F), Set.range P.left ⊆ X → n ≠ 0 →
        c.unit_ratio_condition (P ^ n) (fun l => z l) → ∃ H ∈ 𝓗 (finrank ℚ F), ∃ (Q : A.pointed_stalk_hom (algebraMap K integral_log_derivative))
          (F' : intermediate_field_Q_abelian_variety_classification) (_ : NumberField F') (y : Fin (r + 1) → F'), F ≤ F' ∧ c.unit_ratio_condition Q (fun l => y l) ∧
          Q⁻¹ * P ∈ H ∧ (∀ b ∈ H, Set.range (Q * b).left ⊆ X) ∧ finrank ℚ F' ≤ α (g + finrank ℚ F) * finrank ℚ F ∧
          logHeight y ≤ α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

namespace torque_structure

def bounded_height_extension_with_beta (α : ℕ → ℕ) (β : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (G : torque_structure K), ∃ (m : ℕ) (c : G.chart_data_matrix_quadratic_forms m),
    ∀ X : Set G.X.left, IsClosed X → ∃ (g : ℕ) (𝓗 : Finset (Subgroup G.pointed_stalk_hom)), ∀ (F : intermediate_field_Q_abelian_variety_classification) [NumberField F], K ≤ F →
      ∀ (P : G.pointed_stalk_hom) (z : Fin m → F), c.unit_ratio_condition P (fun l => z l) → Set.range P.left ⊆ X →
        ∃ H ∈ 𝓗, ∃ (Q : G.pointed_stalk_hom) (F' : intermediate_field_Q_abelian_variety_classification) (_ : NumberField F') (y : Fin m → F'), F ≤ F' ∧
          c.unit_ratio_condition Q (fun l => y l) ∧ Q⁻¹ * P ∈ H ∧ (∀ b ∈ H, Set.range (Q * b).left ⊆ X) ∧
          finrank ℚ F' ≤ α g * finrank ℚ F ∧
          logHeight y ≤ α g * c.chart_height z + β g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end torque_structure
end abelian_variety_computability
