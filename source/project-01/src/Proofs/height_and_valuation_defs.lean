import Mathlib

namespace number_theory_heights

open NumberField Height MvPolynomial IsDedekindDomain IntermediateField Module
open scoped WithZero

abbrev algebraic_closure_Q_galois_stabilizer_arithmetic := AlgebraicClosure ℚ

section
variable (F : Type) [Field F] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic F]

def place_type_measure_minkowski_constructions := {v : Valuation F ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : algebraic_closure_Q_galois_stabilizer_arithmetic, a ≠ 0 → v (algebraMap algebraic_closure_Q_galois_stabilizer_arithmetic F a) = 1}

def integral_covering_and_lifting (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : place_type_measure_minkowski_constructions F →₀ ℤ, N ≤ D.degree →
  (finrank algebraic_closure_Q_galois_stabilizer_arithmetic (Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic {f : F | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1

end

def special_polynomial_condition (G : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic) : Prop :=
  Irreducible G ∧ (∀ u v : RatFunc algebraic_closure_Q_galois_stabilizer_arithmetic, aeval ![u, v] G = 0 → ∃ a b, u = RatFunc.C a ∧ v = RatFunc.C b) ∧
    ∃ (F : Type) (_ : Field F) (_ : Algebra algebraic_closure_Q_galois_stabilizer_arithmetic F) (x y : F) (g : ℕ),
      Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic x ∧ algebraic_closure_Q_galois_stabilizer_arithmetic⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ integral_covering_and_lifting F g

noncomputable def local_factor_poly {R : Type} [CommRing R] (l : List (List R)) : MvPolynomial (Fin 2) R :=
  ∑ j ∈ Finset.range l.length, ∑ i ∈ Finset.range (l.getD j []).length,
    C ((l.getD j []).getD i 0) * X 0 ^ i * X 1 ^ j

def tale_point_data (n c : ℕ) : Prop := ∀ a b : ℕ, a ≠ 0 → b ≠ 0 → a.Coprime b →
  (a + b) ^ n ≤ c * (∏ p ∈ (a * b * (a + b)).primeFactors, p) ^ (n + 1)

noncomputable def nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz {K : Type} [Field K] [NumberField K] (x : K) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : v.valuation K x ≠ 1 ∨ v.valuation K (x - 1) ≠ 1),
    Real.log (Ideal.absNorm v.asIdeal)

def representable (K : Type) [Field K] [NumberField K] (n c : ℕ) : Prop :=
  ∀ x : K, x ≠ 0 → x ≠ 1 → logHeight₁ x ≤ (1 + 1 / n) * nullstellensatz_radical_membership_polynomial_evaluation_and_nullstellensatz x + c

def choice_admissibility (n : ℕ) (K : Type) [Field K] [NumberField K] : Prop := finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n

def good_basis_data [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] : Prop := (Computable₂ fun a b : algebraic_closure_Q_galois_stabilizer_arithmetic => a + b) ∧ Computable₂ fun a b : algebraic_closure_Q_galois_stabilizer_arithmetic => a * b

def rational_height_bound_exists : Prop :=
  ∃ (E : List (List ℤ) →. ℕ) (B : ℕ → ℕ), Partrec E ∧ Computable B ∧
    ∀ g, special_polynomial_condition (map (Int.castRingHom algebraic_closure_Q_galois_stabilizer_arithmetic) (local_factor_poly g)) → ∃ n ∈ E g, 0 < n ∧ ∀ c, tale_point_data n c →
      ∀ x y : ℚ, aeval ![x, y] (local_factor_poly g) = 0 → mulHeight₁ x ≤ B (n + c) ∧ mulHeight₁ y ≤ B (n + c)

def sub_elimination_relation : Prop :=
  ∀ [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic], good_basis_data → ∃ (E : List (List algebraic_closure_Q_galois_stabilizer_arithmetic) →. ℕ) (B : ℕ → ℕ), Partrec E ∧ Computable B ∧
    ∀ l, special_polynomial_condition (local_factor_poly l) → ∃ e ∈ E l, ∀ (n c : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic),
      e ≤ n → choice_admissibility n K → representable K (2 * n + 1) c →
        ∀ x y : K, eval ![i x, i y] (local_factor_poly l) = 0 → mulHeight₁ x ≤ B (n + c) ∧ mulHeight₁ y ≤ B (n + c)

def computable_witness_exists : Prop := ∃ C : ℕ → ℕ, Computable C ∧ ∀ n, 0 < n → tale_point_data n (C n)

def main_assumptions_bundle : Prop := ∃ C : ℕ → ℕ, Computable C ∧
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K], choice_admissibility n K → representable K n (C n)

def rational_root_parametrization_exists : Prop :=
  ∃ A : List (List ℤ) →. List (ℤ × ℤ × ℤ), Partrec A ∧ ∀ g, special_polynomial_condition (map (Int.castRingHom algebraic_closure_Q_galois_stabilizer_arithmetic) (local_factor_poly g)) →
    ∃ out ∈ A g, ∀ x y : ℚ, aeval ![x, y] (local_factor_poly g) = 0 ↔
      ∃ P ∈ out, P.2.2 ≠ 0 ∧ x = P.1 / P.2.2 ∧ y = P.2.1 / P.2.2

def fiber_partition_property : Prop :=
  ∀ [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic], good_basis_data → ∃ A : algebraic_closure_Q_galois_stabilizer_arithmetic × List (List algebraic_closure_Q_galois_stabilizer_arithmetic) →. List (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic), Partrec A ∧
    ∀ α l, special_polynomial_condition (local_factor_poly l) → ∃ out ∈ A (α, l), ∀ x y,
      (x, y) ∈ out ↔ x ∈ ℚ⟮α⟯ ∧ y ∈ ℚ⟮α⟯ ∧ eval ![x, y] (local_factor_poly l) = 0

def main_conjunction_statement : Prop :=
  (∃ _ : Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic, good_basis_data) ∧ rational_height_bound_exists ∧ sub_elimination_relation ∧ (computable_witness_exists → rational_root_parametrization_exists) ∧ (main_assumptions_bundle → fiber_partition_property)

end number_theory_heights
