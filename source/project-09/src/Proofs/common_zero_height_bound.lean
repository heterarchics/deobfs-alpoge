import Proofs.multivariable_approximation_2
import Proofs.signed_nat_list_polynomials

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open NumberField Module Height V.extended_scheme_height_properties

def common_zero_set_computable_polynomial_axioms_and_schanuel {R : Type} [CommRing R] (θ : R) (N : ℕ) (G : List signed_nat_list) : Set (Fin N → R) :=
  {y | ∀ c ∈ G, c.val ((θ :: List.ofFn y).getD · 0) = 0}

def height_bound_conjecture_statement : Prop := ∃ f : (ℕ × signed_nat_list × List signed_nat_list × List signed_nat_list) × ℕ →. ℕ, Partrec f ∧
  ∀ (N : ℕ) (w : signed_nat_list) (G H : List signed_nat_list) (θ : ℂ), Irreducible (w.val fun _ => (Polynomial.X : Polynomial ℚ)) →
    w.val (fun _ => θ) = 0 → (∀ c : ℂ, ∀ y ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N G, c • y ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N G) →
    (∀ c : ℂ, ∀ y ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N H, c • y ∈ common_zero_set_computable_polynomial_axioms_and_schanuel θ N H) →
    main_multivariable_approximation.separated_set_condition (common_zero_set_computable_polynomial_axioms_and_schanuel θ N G \ {0}) (common_zero_set_computable_polynomial_axioms_and_schanuel θ N H) → ∀ d, ∃ C ∈ f ((N, w, G, H), d),
      ∀ (F : Type) [Field F] [NumberField F] (t : F), finrank ℚ F = d → w.val (fun _ => t) = 0 →
        ∀ y ∈ common_zero_set_computable_polynomial_axioms_and_schanuel t N G \ common_zero_set_computable_polynomial_axioms_and_schanuel t N H, logHeight y ≤ C * (1 + Real.log |(discr F : ℝ)|)

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
