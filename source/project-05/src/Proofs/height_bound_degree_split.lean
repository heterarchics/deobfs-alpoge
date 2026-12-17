module
public import Proofs.gluing_data_height_bound
public import Proofs.auxiliary_height_bounds
public import Proofs.algebraic_independence_bounding_2
public import Proofs.field_extension_transfer

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

def main_theorem_41 {k : Type} [CommRing k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (Fin (r + 1)) k :=
  aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X) q

def bounded_complexity_condition_derivation_height_main (g : ℕ) {k : Type} [Field k] [NumberField k] (θ : k) {r : ℕ} {ι : Type} [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : gluing_data ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧
  (∀ i, ∃ q, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g q ∧ main_theorem_41 θ q = ρ i) ∧
  ∀ a b l, ∃ q, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g q ∧ main_theorem_41 θ q = ω.c a b l

def height_bound_with_degree_split (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) →
    ∀ ω : gluing_data ρ, bounded_complexity_condition_derivation_height_main g θ ρ ω →
    ∀ (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ), bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g q → 0 < e →
    e ≤ g → (main_theorem_41 θ q).IsHomogeneous e →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F),
      (∀ i, aeval z (ρ i) = 0) → aeval z (main_theorem_41 θ q) ≠ 0 →
      logHeight z ≤ A g * aux_h_list_length_sum z (aeval z (main_theorem_41 θ q)) e +
        B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def height_upper_bound_statement (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) →
    ∀ ω : gluing_data ρ, ω.ring_like_structure_on_relation → bounded_complexity_condition_derivation_height_main g θ ρ ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 →
      (∀ i, aeval z (ρ i) = 0) → ¬ ω.schneider_transcendence_height (fun l => algebraMap F (AlgebraicClosure F) (z l)) →
      logHeight z ≤ B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def height_bound_with_degree_split_transfer : Prop :=
  ∀ G G' : ℕ → ℕ, bounded_height_framework.V.algebraic_independence_bounding.level_relation 4 G G' → bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G bounded_height_framework.V.algebraic_independence_bounding.size_bound_class.entropy_admissibility →
    bounded_height_framework.V.algebraic_independence_bounding.Field.cramer_derivation_jacobian → bounded_height_framework.V.algebraic_independence_bounding.Field.jacobian_determinant_nonvanishing → bounded_height_framework.V.algebraic_independence_bounding.Field.field_jacobian_criterion →
    bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G bounded_height_framework.V.algebraic_independence_bounding.Field.field_nonvanishing_polynomial →
    bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G bounded_height_framework.V.algebraic_independence_bounding.Field.field_integral_bound →
    bounded_height_framework.V.algebraic_independence_bounding.auxiliary_height_bound_multivariable G (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G) →
    height_bound_with_degree_split G' (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G')

def auxiliary_height_bound_no_degree_split_transfer : Prop :=
  ∀ G G' : ℕ → ℕ, bounded_height_framework.V.algebraic_independence_bounding.level_relation 4 G G' → bounded_height_framework.V.algebraic_independence_bounding.lift_chain_structure G bounded_height_framework.V.algebraic_independence_bounding.size_bound_class.entropy_admissibility →
    bounded_height_framework.V.algebraic_independence_bounding.Field.jacobian_determinant_nonvanishing → bounded_height_framework.V.algebraic_independence_bounding.auxiliary_height_bound_multivariable G (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G) →
    height_upper_bound_statement (bounded_height_framework.V.algebraic_independence_bounding.shifted_bound_function_algebraic_independence_bounding G')

end valuation_height_bounds_4.derivations_and_power_series_independence
