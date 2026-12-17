import Proofs.cone_admissibility_approximation

noncomputable section

open Metric Set Filter Topology

namespace bounded_height_framework_2.main_multivariable_approximation

variable {N : ℕ}

inductive chain_of_boxes (S : Set (complex_vector_main_multivariable_approximation N)) : ℝ → complex_vector_main_multivariable_approximation N → complex_vector_main_multivariable_approximation N → Prop
  | refl (p : complex_vector_main_multivariable_approximation N) (c : ℂ) : c ≠ 0 → chain_of_boxes S 0 p (c • p)
  | step (L : ℝ) (p : complex_vector_main_multivariable_approximation N) (X : ℂ → complex_vector_main_multivariable_approximation N) (a c : ℂ) : DifferentiableOn ℂ X (ball 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) → ‖a‖ < 1 → c ≠ 0 → chain_of_boxes S L p (X 0) →
        chain_of_boxes S (L + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) p (c • X a)

def separated_set_condition (S Δ : Set (complex_vector_main_multivariable_approximation N)) : Prop := ∀ p ∈ S, ∀ q ∈ S, (∀ ε > 0, ∃ L < ε, chain_of_boxes S L p q) →
  (∃ c : ℂ, q = c • p) ∨ (p ∈ Δ ∧ q ∈ Δ)

def main_prop_multivariable : Prop := ∀ (N n M e e' : ℕ) (C : Cone N n) (S Δ : Set (complex_vector_main_multivariable_approximation M))
  (a : Fin M → MvPolynomial (Fin N) ℂ) (b : Fin N → MvPolynomial (Fin M) ℂ) (h : MvPolynomial (Fin N) ℂ),
  star_closed_conic_set_def S → separated_set_condition S Δ → 0 < e → (∀ i, (b i).IsHomogeneous e) → (∀ i, (a i).IsHomogeneous e') →
  (∀ y ∈ C.matrix_factorization_consequence, (fun i => MvPolynomial.eval y (a i)) ∈ insert 0 S ∧
    ∀ l, MvPolynomial.eval (fun i => MvPolynomial.eval y (a i)) (b l) = MvPolynomial.eval y h * y l) →
  ∀ y ∈ C.matrix_factorization_consequence, MvPolynomial.eval y h ≠ 0 → (fun i => MvPolynomial.eval y (a i)) ∉ Δ →
    ∃ D, ∀ᶠ x in 𝓝 y, C.derivative_bound x D

def main_implication_main_multivariable_approximation : Prop := weight_bound_properties → homogeneous_fiber_properties → main_prop_multivariable

end bounded_height_framework_2.main_multivariable_approximation
