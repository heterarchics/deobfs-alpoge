import Proofs.bounded_root_conjecture

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open NumberField Polynomial IntermediateField Module

abbrev polynomial_data_structure := AlgebraicClosure ℚ
def ht {F : Type} [Field F] [NumberField F] (x : F) : ℝ := Height.logHeight₁ x / finrank ℚ F

def cramer_rule_determinant : Prop := ∀ (E : Type) [Field E] [NumberField E] (i : E →+* polynomial_data_structure) (ι κ : Type) [Fintype κ]
  (A : ι → κ → 𝓞 E) (b : κ → 𝓞 E) (l : ℝ), 0 ≤ l → (∀ p q, Real.log (max 1 (house (A p q : E))) ≤ l) →
    ∀ v : κ → polynomial_data_structure, (∀ p, ∑ q, i (A p q) * v q = 0) → ∑ q, i (b q) * v q ≠ 0 →
    ∃ w : κ → 𝓞 E, (∀ p, ∑ q, A p q * w q = 0) ∧ ∑ q, b q * w q ≠ 0 ∧
      ∀ q, Real.log (max 1 (house (w q : E))) ≤ Fintype.card κ * (l + Fintype.card κ)

def sign_constrained_root_condition (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ) (k : ℕ) : Prop := (∀ j, |z j| ≤ 2 ^ k) ∨
  ({w : Fin 2 → ℤ | MvPolynomial.eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign}.Infinite ∧
    ∃ w : Fin 2 → ℤ, MvPolynomial.eval w f = 0 ∧ ∀ j, (w j).sign = (z j).sign ∧ |w j| ≤ 2 ^ 2 ^ k)

structure good_polynomial_tuple (f : MvPolynomial (Fin 2) ℤ) {E : Type} [Field E] [NumberField E] (i : E →+* polynomial_data_structure) (δ e L : ℕ)
    (A : Fin 2 → E[X]) : Prop where
  deg : ∀ j, (A j).natDegree ≤ δ
  small : ∀ j k, ht ((A j).coeff k) ≤ L
  root : MvPolynomial.aeval (fun j => algebraMap polynomial_data_structure[X] (RatFunc polynomial_data_structure) ((A j).map i) / RatFunc.X ^ e) f = 0
  proper : IntermediateField.adjoin polynomial_data_structure
    (Set.range fun j => algebraMap polynomial_data_structure[X] (RatFunc polynomial_data_structure) ((A j).map i) / RatFunc.X ^ e) = ⊤
  high : ∃ j, e < (A j).natDegree
  low : e = 0 ∨ ∃ j, (A j).coeff 0 ≠ 0

def unique_root_condition {E : Type} [Field E] (i : E →+* polynomial_data_structure) (e : ℕ) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ) : Prop :=
  ∃! u : polynomial_data_structure, (e = 0 ∨ u ≠ 0) ∧ ∀ j, (z j : polynomial_data_structure) * u ^ e = ((A j).map i).eval u

def symmetric_polynomial_pair {E : Type} [Field E] [NumberField E] (e : ℕ) (A : Fin 2 → E[X]) : Prop :=
  finrank ℚ E = 2 ∧ 0 < e ∧ ∃ (σ : E ≃ₐ[ℚ] E) (ν : ℚ), σ ≠ 1 ∧ ν ≠ 0 ∧ ∀ j, (A j).natDegree ≤ 2 * e ∧
    ∀ k ≤ 2 * e, (A j).coeff (2 * e - k) * (ν : E) ^ e = σ ((A j).coeff k) * (ν : E) ^ k

def irreducible_factor_existence : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), field_extension_data f δ H → f ≠ 0 →
  MvPolynomial.eval z f = 0 → ∃ f₁, f₁ ∣ f ∧ Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f₁) ∧
    field_extension_data f₁ δ (H + 10 * (δ + 1) ^ 2) ∧ MvPolynomial.eval z f₁ = 0

def galois_equivariance_lattice : Prop := ∀ (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ),
  Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) → ¬ Irreducible (MvPolynomial.map (Int.castRingHom polynomial_data_structure) f) →
    MvPolynomial.eval z f = 0 → ∀ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) = 0

def singular_root_height_bound : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), field_extension_data f δ H →
  Irreducible (MvPolynomial.map (Int.castRingHom ℚ) f) → MvPolynomial.eval z f = 0 →
    (∀ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) = 0) → ∀ j, |z j| ≤ 2 ^ ((δ + 2) ^ 20 * (H + 1))

def valuation_height_bounds_2 (A B Q : polynomial_data_structure[X]) : Set (Option polynomial_data_structure) := {r | ∃ P ∈ [A, B], P ≠ 0 ∧
  match r with
  | none => Q.natDegree < P.natDegree
  | some c => P.rootMultiplicity c < Q.rootMultiplicity c}

def rational_function_pair_condition (f : MvPolynomial (Fin 2) ℤ) (δ L : ℕ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* polynomial_data_structure) (A B Q : E[X]), Q ≠ 0 ∧
    (∀ P ∈ [A, B, Q], P.natDegree ≤ δ ∧ ∀ k, ht (P.coeff k) ≤ L) ∧
    (valuation_height_bounds_2 (A.map i) (B.map i) (Q.map i)).encard ≤ 2 ∧
    let r := fun P : E[X] => algebraMap polynomial_data_structure[X] (RatFunc polynomial_data_structure) (P.map i) / algebraMap polynomial_data_structure[X] (RatFunc polynomial_data_structure) (Q.map i)
    MvPolynomial.aeval ![r A, r B] f = 0 ∧ IntermediateField.adjoin polynomial_data_structure {r A, r B} = ⊤

def existence_of_parametrized_solution : Prop := ∀ (δ L : ℕ) (f : MvPolynomial (Fin 2) ℤ), rational_function_pair_condition f δ L →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* polynomial_data_structure) (e : ℕ) (A : Fin 2 → E[X]),
      good_polynomial_tuple f i δ e ((δ + 2) ^ 20 * (L + 1)) A

def nonzero_derivative_implies_solution_property : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* polynomial_data_structure) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ), Irreducible (MvPolynomial.map (Int.castRingHom polynomial_data_structure) f) →
    good_polynomial_tuple f i δ e L A → MvPolynomial.eval z f = 0 → (∃ j, MvPolynomial.eval z (MvPolynomial.pderiv j f) ≠ 0) →
    unique_root_condition i e A z

def uniqueness_of_parametrization : Prop := ∀ (δ e L L' : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i i' : E →+* polynomial_data_structure) (A A' : Fin 2 → E[X]), Irreducible (MvPolynomial.map (Int.castRingHom polynomial_data_structure) f) →
    good_polynomial_tuple f i δ e L A → good_polynomial_tuple f i' δ e L' A' → ∃ α β : polynomial_data_structure, α ≠ 0 ∧ (e ≠ 0 → β = 0) ∧
      ((∀ j, C (α ^ e) * (A' j).map i' = ((A j).map i).comp (C α * X + C β)) ∨
        (e ≠ 0 ∧ ∀ j, (A j).natDegree ≤ 2 * e ∧ (A' j).natDegree ≤ 2 * e ∧
          ∀ k ≤ 2 * e, i' ((A' j).coeff (2 * e - k)) * α ^ e = i ((A j).coeff k) * α ^ k))

def dual_extension_main_theorem : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* polynomial_data_structure) (A : Fin 2 → E[X]), Irreducible (MvPolynomial.map (Int.castRingHom polynomial_data_structure) f) → good_polynomial_tuple f i δ e L A →
    (∃ A' : Fin 2 → ℚ[X], good_polynomial_tuple f (algebraMap ℚ polynomial_data_structure) δ e ((δ + 2) ^ 20 * (L + 1)) A') ∨
    ∃ (E' : Type) (_ : Field E') (_ : NumberField E') (i' : E' →+* polynomial_data_structure) (A' : Fin 2 → E'[X]),
      good_polynomial_tuple f i' δ e ((δ + 2) ^ 20 * (L + 1)) A' ∧ symmetric_polynomial_pair e A'
def hypothesis_chain_for_bound : Prop := uniqueness_of_parametrization → dual_extension_main_theorem

def zero_exponent_solution_bound : Prop := ∀ (δ L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (A : Fin 2 → ℚ[X]) (z : Fin 2 → ℤ),
  good_polynomial_tuple f (algebraMap ℚ polynomial_data_structure) δ 0 L A → unique_root_condition (algebraMap ℚ polynomial_data_structure) 0 A z → sign_constrained_root_condition f z ((δ + 2) ^ 30 * (L + 1))

def positive_exponent_height_bound : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (A : Fin 2 → ℚ[X]) (z : Fin 2 → ℤ), 0 < e →
  good_polynomial_tuple f (algebraMap ℚ polynomial_data_structure) δ e L A → unique_root_condition (algebraMap ℚ polynomial_data_structure) e A z →
    ∀ j, |z j| ≤ 2 ^ ((δ + 2) ^ 30 * (L + 1))

def interval_difference_bound (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ) (δ k : ℕ) : Prop :=
  ∃ (D : ℤ) (M : ℕ) (c : Fin 2 → ℕ → ℤ√D) (u : ℤ√D), ¬ IsSquare D ∧ |D| ≤ 2 ^ k ∧ 0 < M ∧ M ≤ 2 ^ k ∧ u.norm ≠ 0 ∧
    |u.norm| ≤ 2 ^ k ∧ (∀ j r, |(c j r).re| ≤ 2 ^ k ∧ |(c j r).im| ≤ 2 ^ k) ∧ (∃ j r, 0 < r ∧ r ≤ δ ∧ c j r ≠ 0) ∧
    (∀ j, M * z j = (∑ r ∈ Finset.range (δ + 1), c j r * u ^ r).re) ∧
    ∀ (u' : ℤ√D) (w : Fin 2 → ℤ), u'.norm = u.norm →
      (∀ j, M * w j = (∑ r ∈ Finset.range (δ + 1), c j r * u' ^ r).re) → MvPolynomial.eval w f = 0

def parametrization_implies_quadratic_representation : Prop := ∀ (δ e L : ℕ) (f : MvPolynomial (Fin 2) ℤ) (E : Type) [Field E] [NumberField E]
  (i : E →+* polynomial_data_structure) (A : Fin 2 → E[X]) (z : Fin 2 → ℤ), good_polynomial_tuple f i δ e L A → symmetric_polynomial_pair e A → unique_root_condition i e A z →
    interval_difference_bound f z δ ((δ + 2) ^ 20 * (L + 1))

def pell_type_solution_bound : Prop := ∀ D : ℕ, ¬ IsSquare D → ∃ a b : ℕ, 0 < b ∧ a ^ 2 = D * b ^ 2 + 1 ∧ a ≤ 2 ^ (1000 * D ^ 5)

def quadratic_representation_implies_solution_bound : Prop := ∀ (δ k : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), interval_difference_bound f z δ k →
  sign_constrained_root_condition f z ((δ + 2) ^ 10 * (k + 1))
def pell_bound_implies_representation_bound : Prop := pell_type_solution_bound → quadratic_representation_implies_solution_bound

def main_alternative : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (z : Fin 2 → ℤ), field_extension_data f δ H →
  MvPolynomial.eval z f = 0 → sign_constrained_root_condition f z (bit_decode δ H)
def trichotomy_for_height_bounded_polynomials : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ), field_extension_data f δ H →
  Irreducible (MvPolynomial.map (Int.castRingHom polynomial_data_structure) f) →
    (∀ z : Fin 2 → ℤ, MvPolynomial.eval z f = 0 → ∀ j, |z j| ≤ 2 ^ ((15 * (δ + 1)) ^ (45 * 10 ^ 15) * (H + 1))) ∨
    (∃ a b : ℤ, a ≠ 0 ∧ f = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) ∨
    rational_function_pair_condition f δ ((δ + 2) ^ 200 * (H + 1))
def prop_lift_preservation_f : Prop := trichotomy_for_height_bounded_polynomials → irreducible_factor_existence → galois_equivariance_lattice → singular_root_height_bound → existence_of_parametrized_solution → nonzero_derivative_implies_solution_property → dual_extension_main_theorem →
  zero_exponent_solution_bound → positive_exponent_height_bound → parametrization_implies_quadratic_representation → quadratic_representation_implies_solution_bound → main_alternative
def final_bound_implies_conclusions : Prop := main_alternative → bounded_root_size_conjecture ∧ sign_preserving_root_conjecture
def implication_prop_irreducibility_height_bounds : Prop := sign_preserving_root_conjecture → diophantine_computability_conjecture

end bounded_height_framework.irreducibility_height_bounds
