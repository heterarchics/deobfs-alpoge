module
public import Proofs.symmetric_matrix_determinant_height

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.polynomial_homogenization_lift
open MvPolynomial bounded_height_framework_2.V.primcodable_structure

def variable_substitution_lift : Prop := ∀ (κ ι : Type) [DecidableEq ι] (φ : κ → ι) (a : ι), Function.Injective φ →
  (∀ k, φ k ≠ a) → ∀ (g : ℕ) (P : MvPolynomial κ ℤ), bounded_height_number_field_conditions g P → ∃ Q : MvPolynomial ι ℤ,
    (∃ k, Q.IsHomogeneous k) ∧ Q.totalDegree ≤ g ∧ (∀ m, (Q.coeff m).natAbs ≤ 2 ^ g) ∧
    (∀ j ∈ Q.vars, j = a ∨ j ∈ Set.range φ) ∧
    ∀ (A : Type) [CommRing A] (z : ι → A), z a = 1 → aeval z Q = aeval (z ∘ φ) P ∧
      ∀ k, aeval z (pderiv (φ k) Q) = aeval (z ∘ φ) (pderiv k P)

def option_variable_elimination : Prop := ∀ (κ : Type) [Fintype κ] (n k : ℕ) (H : MvPolynomial (Option κ) ℤ), H ≠ 0 →
  H.IsHomogeneous k → H.totalDegree ≤ n → (∀ m, (H.coeff m).natAbs ≤ n) → ∃ H' : MvPolynomial κ ℤ, H' ≠ 0 ∧
    bounded_height_number_field_conditions ((n + 1) ^ (Fintype.card κ + 2)) H' ∧
      ∀ (A : Type) [CommRing A] (z : κ → A), aeval (fun o => o.elim 1 z) H = aeval z H'

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.polynomial_homogenization_lift
