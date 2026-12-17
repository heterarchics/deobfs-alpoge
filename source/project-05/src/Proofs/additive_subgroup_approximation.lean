module
public import Proofs.good_points_derivations
public import Proofs.projective_aeval_jacobian

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial

def gluing_data_structure_derivation_height_main.group_structure_data.subgroup_transfer_condition {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ} (G : ω.group_structure_data) (g : ℕ) {E : Type} [Field E] [Algebra k E]
    (H : AddSubgroup (G.pointed_stalk_hom E)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L) (δ : G.pointed_stalk_hom L)
    (o : Fin (r + 1)) (b : Fin (r + 1) → L) (T : Finset (Fin (r + 1))), δ.compatibility_condition_extension_data_boundedness b ∧ b o = 1 ∧
    AlgebraicIndependent E (fun t : T => b t) ∧ (∀ l, bounded_height_framework.V.algebraic_independence_bounding.bounded_dependence_with_constant g (fun t : T => b t) (b l)) ∧
    ∀ p : G.pointed_stalk_hom E, p ∈ H ↔ δ.structure_equivalence_under_substitution E p

def gluing_data_structure_derivation_height_main.group_structure_data.polynomial_evaluation_condition_derivation_height_main {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : gluing_data_structure_derivation_height_main ρ} (G : ω.group_structure_data) (g : ℕ) (θ : k) : Prop :=
  ∀ j l, ∃ q, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g q ∧
    aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l

def height_bound_main_property (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations →
    ω.ring_like_structure_on_relation → bounded_complexity_condition_derivation_height_main g θ ρ ω → G.polynomial_evaluation_condition_derivation_height_main g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.good_point_condition_good_points_derivations o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, aeval_scaling_coefficients σ → (∀ i, field_extension_data g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.pointed_stalk_hom E),
      P.compatibility_condition_extension_data_boundedness (fun l => algebraMap F E (z l)) → P.is_pull_family σ →
      ∃ (H : AddSubgroup (G.pointed_stalk_hom E)) (Q : G.pointed_stalk_hom E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.subgroup_transfer_condition (A g) H ∧ Q.compatibility_condition_extension_data_boundedness (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).is_pull_family σ) ∧ finrank F F' ≤ A g ∧
        logHeight y ≤ A g * ω.restricted_log_height_good_points_derivations z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def option_eval_and_finiteness : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : gluing_data_structure_derivation_height_main ρ)
    (G : ω.group_structure_data) (g : ℕ) (E : Type) [Field E] [Algebra k E], {H : AddSubgroup (G.pointed_stalk_hom E) | G.subgroup_transfer_condition g H}.Finite

end valuation_height_bounds_4.derivation_height_main
