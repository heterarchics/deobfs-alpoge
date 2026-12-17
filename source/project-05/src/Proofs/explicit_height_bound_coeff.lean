module
public import Proofs.homogeneous_derivation_gluing

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial

def height_bound_single_point (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations →
    ω.ring_like_structure_on_relation → bounded_complexity_condition_derivation_height_main g θ ρ ω →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (σ : ι' → MvPolynomial (Fin (r + 1)) F), aeval_scaling_coefficients σ →
      Fintype.card ι' ≤ g → (∀ i, (σ i).totalDegree ≤ g) → ∀ (z : Fin (r + 1) → F) (P : G.pointed_stalk_hom E),
      P.compatibility_condition_extension_data_boundedness (fun l => algebraMap F E (z l)) → P.is_pull_family σ →
      (∃ H : AddSubgroup (G.pointed_stalk_hom E), Infinite H ∧ ∀ b ∈ H, (P + b).is_pull_family σ) ∨
        logHeight z ≤ A g * (ω.restricted_log_height_good_points_derivations z + ∑ i, ∑ α ∈ (σ i).support, logHeight₁ ((σ i).coeff α)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def height_bound_difference_derivation_height_main (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations →
    ω.ring_like_structure_on_relation → bounded_complexity_condition_derivation_height_main g θ ρ ω →
    (∀ j l, ∃ q, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l) →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, aeval_scaling_coefficients σ → (∀ i, field_extension_data g θ (σ i)) →
    ∀ (F F' E : Type) [Field F] [NumberField F] [Algebra k F] [Field F'] [NumberField F'] [Field E] [Algebra k E]
      [Algebra F F'] [Algebra F E] [Algebra F' E] [IsScalarTower k F E] [IsScalarTower F F' E] [IsAlgClosure F E]
      (z : Fin (r + 1) → F) (y : Fin (r + 1) → F') (P Q : G.pointed_stalk_hom E),
      P.compatibility_condition_extension_data_boundedness (fun l => algebraMap F E (z l)) → Q.compatibility_condition_extension_data_boundedness (fun l => algebraMap F' E (y l)) → (P - Q).is_pull_family σ →
      (∃ H : AddSubgroup (G.pointed_stalk_hom E), Infinite H ∧ ∀ b ∈ H, (P - Q + b).is_pull_family σ) ∨
        logHeight z ≤ A g * (ω.restricted_log_height_good_points_derivations z + logHeight y / finrank F F') +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def explicit_height_bound_coeff (g : ℕ) : ℕ := (g + 2) ^ (4 * g + 16)

end valuation_height_bounds_4.derivation_height_main
