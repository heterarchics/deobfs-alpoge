module
public import Proofs.additive_subgroup_approximation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial

def bounded_height_property_derivation_height_main (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations →
    ω.ring_like_structure_on_relation → (∀ b, ω.Λ b = ∅) → bounded_complexity_condition_derivation_height_main g θ ρ ω → G.polynomial_evaluation_condition_derivation_height_main g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.good_point_condition_good_points_derivations o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, aeval_scaling_coefficients σ → (∀ i, field_extension_data g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (P : G.pointed_stalk_hom E) (n : ℕ) (z : Fin (r + 1) → F), P.is_pull_family σ → n ≠ 0 →
      (n • P).compatibility_condition_extension_data_boundedness (fun l => algebraMap F E (z l)) →
      ∃ (H : AddSubgroup (G.pointed_stalk_hom E)) (Q : G.pointed_stalk_hom E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.subgroup_transfer_condition (A (g + finrank ℚ F)) H ∧ Q.compatibility_condition_extension_data_boundedness (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).is_pull_family σ) ∧ finrank F F' ≤ A (g + finrank ℚ F) ∧
        logHeight y ≤ A (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end valuation_height_bounds_4.derivation_height_main
