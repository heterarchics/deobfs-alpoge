import Mathlib
set_option autoImplicit false

noncomputable section
namespace bounded_complexity_predicate_closure
open MvPolynomial Filter

abbrev place_type_measure_minkowski_constructions (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev gamma_action_invertibility (K : Type) [Field K] := place_type_measure_minkowski_constructions K ≃ₐ[K] place_type_measure_minkowski_constructions K
section
variable {K : Type} [Field K]
def H_det_one (f : gamma_action_invertibility K) (x : Fin 2 → K) : Fin 2 → K := fun i => eval x (f (X i))
def degree_2 (f : gamma_action_invertibility K) : ℕ := max (f (X 0)).totalDegree (f (X 1)).totalDegree
def automorphism_unbounded_degree (f : gamma_action_invertibility K) : Prop := ¬ ∃ c, ∀ n : ℕ, degree_2 (f ^ n) ≤ c
def equivariant_projection (f : gamma_action_invertibility K) : Set (Fin 2 → K) := Function.periodicPts (H_det_one f)
def isometry_structure (P : place_type_measure_minkowski_constructions K) : Set (Fin 2 → K) := {x | eval x P = 0}
def involution_realizes_set (f : gamma_action_invertibility K) (C : Set (Fin 2 → K)) : Prop :=
  ∃ (σ : gamma_action_invertibility K) (l : ℕ), 0 < l ∧ σ * σ = 1 ∧ σ * f ^ l * σ = (f ^ l)⁻¹ ∧ Function.fixedPoints (H_det_one σ) = C
def commutes_with_all_tovs (f g : gamma_action_invertibility K) : Prop := ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ f ^ m = g ^ n
def minimal_prime_property (f g : gamma_action_invertibility K) (S : Set (Fin 2 → K)) : Prop :=
  ∃ T : Finset (place_type_measure_minkowski_constructions K), (∀ P ∈ T, Irreducible P ∧ involution_realizes_set f (isometry_structure P) ∧ involution_realizes_set g (isometry_structure P)) ∧ (S \ ⋃ P ∈ T, isometry_structure P).Finite
end

def main_conjecture_polynomial_automorphism_dynamics : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f : gamma_action_invertibility K), automorphism_unbounded_degree f →
  ∀ P : place_type_measure_minkowski_constructions K, Irreducible P → ((equivariant_projection f ∩ isometry_structure P).Infinite ↔ involution_realizes_set f (isometry_structure P))
def generic_disjointness_height_bound : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f g : gamma_action_invertibility K), automorphism_unbounded_degree f → automorphism_unbounded_degree g →
  (¬ commutes_with_all_tovs f g ↔ minimal_prime_property f g (equivariant_projection f ∩ equivariant_projection g))

abbrev dual_algebraic_closure_Q : Type := AlgebraicClosure ℚ
def conductor_sum (x : Fin 2 → dual_algebraic_closure_Q) : ℝ := ∑ i, NumberField.absLogHeight₁ (x i)
def small (f : gamma_action_invertibility dual_algebraic_closure_Q) (ε : ℝ) : Set (Fin 2 → dual_algebraic_closure_Q) :=
  {x | ∃ᶠ n : ℕ in atTop, conductor_sum (H_det_one (f ^ n) x) + conductor_sum (H_det_one (f ^ n)⁻¹ x) ≤ ε * degree_2 (f ^ n)}
def schanuel_main : Prop := ∀ f : gamma_action_invertibility dual_algebraic_closure_Q, automorphism_unbounded_degree f → ∀ P : place_type_measure_minkowski_constructions dual_algebraic_closure_Q, Irreducible P → ¬ involution_realizes_set f (isometry_structure P) →
  ∃ ε > 0, (small f ε ∩ isometry_structure P).Finite
def disjoint_height_conjecture : Prop := ∀ f g : gamma_action_invertibility dual_algebraic_closure_Q, automorphism_unbounded_degree f → automorphism_unbounded_degree g → ¬ commutes_with_all_tovs f g → ∃ ε > 0, minimal_prime_property f g (small f ε ∩ small g ε)

end bounded_complexity_predicate_closure
