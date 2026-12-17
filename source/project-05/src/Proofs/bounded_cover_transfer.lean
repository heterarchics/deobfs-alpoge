module
public import Proofs.bounded_height_property

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

def bounded_cover_with_degree_bound (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations →
    ω.ring_like_structure_on_relation → bounded_complexity_condition_derivation_height_main g θ ρ ω → G.polynomial_evaluation_condition_derivation_height_main g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.good_point_condition_good_points_derivations o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, aeval_scaling_coefficients σ → (∀ i, field_extension_data g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (N : ℕ),
      ∃ s : Finset (G.pointed_stalk_hom E × AddSubgroup (G.pointed_stalk_hom E)), s.card ≤ A (g + N + (discr F).natAbs) ∧
        (∀ c ∈ s, ∀ b ∈ c.2, (c.1 + b).is_pull_family σ) ∧ ∀ (z : Fin (r + 1) → F) (P : G.pointed_stalk_hom E),
          P.compatibility_condition_extension_data_boundedness (fun l => algebraMap F E (z l)) → P.is_pull_family σ → ω.restricted_log_height_good_points_derivations z ≤ N → ∃ c ∈ s, P - c.1 ∈ c.2

def bounded_cover_empty_boundary (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations →
    ω.ring_like_structure_on_relation → (∀ b, ω.Λ b = ∅) → bounded_complexity_condition_derivation_height_main g θ ρ ω → G.polynomial_evaluation_condition_derivation_height_main g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.good_point_condition_good_points_derivations o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, aeval_scaling_coefficients σ → (∀ i, field_extension_data g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E],
      ∃ s : Finset (G.pointed_stalk_hom E × AddSubgroup (G.pointed_stalk_hom E)), s.card ≤ A (g + (discr F).natAbs) ∧
        (∀ c ∈ s, ∀ b ∈ c.2, (c.1 + b).is_pull_family σ) ∧ ∀ (P : G.pointed_stalk_hom E) (n : ℕ) (z : Fin (r + 1) → F), P.is_pull_family σ → n ≠ 0 →
          (n • P).compatibility_condition_extension_data_boundedness (fun l => algebraMap F E (z l)) → ∃ c ∈ s, P - c.1 ∈ c.2

def implies_bounded_cover : Prop := ∀ G G', level_relation 1 G G' → height_bound_main_property G (shifted_bound_function_algebraic_independence_bounding G) → bounded_cover_with_degree_bound G'

def graph_homomorphism_transfer_property : Prop := ∀ G G', level_relation 1 G G' → bounded_height_property_derivation_height_main G → bounded_cover_empty_boundary G'

end valuation_height_bounds_4.derivation_height_main
