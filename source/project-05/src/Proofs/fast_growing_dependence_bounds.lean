module
public import Mathlib

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding
open MvPolynomial

def good_function_structure_probabilistic_independence_bounds (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b

def iterated_99_composition (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def Lift (G G' : ℕ → ℕ) : Prop := good_function_structure_probabilistic_independence_bounds G ∧ ∀ b, G^[99] b ≤ G' b

def level_relation (i : ℕ) (G G' : ℕ → ℕ) : Prop := good_function_structure_probabilistic_independence_bounds G ∧ ∀ b, iterated_99_composition^[i] G b ≤ G' b

def lift_chain_structure (G : ℕ → ℕ) (P : (ℕ → ℕ) → Prop) : Prop := ∀ G' : ℕ → ℕ, (∀ b, G b ≤ G' b) → P G'

def bounded_height_number_field_structure (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g

def poly_of_mv_poly_bounded_bounded_model_framework (g : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ g ∧ ∀ k, bounded_height_number_field_structure g (q.coeff k)

def bounded_algebraic_dependence (e : ℕ) {σ F : Type} [CommRing F] (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ bounded_height_number_field_structure e H ∧ aeval t H = 0

def bounded_dependence_with_constant (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  bounded_algebraic_dependence g fun o : Option τ => o.elim x y

def bounded_rational_expression (g : ℕ) {τ K : Type} [CommRing K] (w : τ → K) (x : K) : Prop :=
  ∃ a b : MvPolynomial τ ℤ, bounded_height_number_field_structure g a ∧ bounded_height_number_field_structure g b ∧ aeval w b ≠ 0 ∧ aeval w b * x = aeval w a

def jacobian_nondegeneracy_algebraic_independence_bounding {ι R F : Type} [Fintype ι] [CommRing R] [Field F] [Algebra R F] (T : Finset ι) (ρ : ι → MvPolynomial ι R)
    (x : ι → F) : Prop :=
  (∀ i ∉ T, aeval x (ρ i) = 0) ∧ ∀ v : ι → F, (∀ l ∈ T, v l = 0) →
    (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0

def structure_equivalence_under_substitution {τ K F : Type} [CommRing K] [CommRing F] (w : τ → K) (w' : τ → F) : Prop :=
  ∀ f : MvPolynomial τ ℤ, aeval w f = 0 → aeval w' f = 0

def growth_hierarchy_axioms_algebraic_independence_bounding : Prop := ∀ G, good_function_structure_probabilistic_independence_bounds G → (∀ b, b < G b) ∧ (∀ i, good_function_structure_probabilistic_independence_bounds G^[i + 1]) ∧ good_function_structure_probabilistic_independence_bounds (iterated_99_composition G) ∧
  (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
  (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b ∧
    2 ^ x ≤ G^[i + 1] b ∧ x.factorial ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧ (∀ b, 10 ^ 9 ≤ G^[3] b) ∧
  (∀ (b n : ℕ) (x : ℕ → ℕ), n ≤ G^[97] b → x 0 ≤ G^[99] b → (∀ j < n, x (j + 1) ≤ G^[99] (x j)) →
    G^[99] (x n) ≤ iterated_99_composition G b) ∧
  (∀ i j, i < j → Lift G^[99 ^ i] G^[99 ^ j]) ∧ (∀ i ≤ 99, ∀ b, G^[99 ^ i] b ≤ iterated_99_composition G b) ∧
  (∀ i j, level_relation i G (iterated_99_composition^[i + j] G)) ∧ ∀ i G', level_relation (i + 1) G G' → Lift G G' ∧ level_relation i (iterated_99_composition G) G'

def computability_preservation_algebraic_independence_bounding : Prop := ∀ G : ℕ → ℕ, Computable G → Computable (iterated_99_composition G)

def polynomial_l1_norm_height : Prop := ∀ (σ τ : Type) (g g' : ℕ) (P Q : MvPolynomial σ ℤ),
  (g ≤ g' → bounded_height_number_field_structure g P → bounded_height_number_field_structure g' P) ∧ bounded_height_number_field_structure g (0 : MvPolynomial σ ℤ) ∧ (∀ i : σ, bounded_height_number_field_structure 1 (X i : MvPolynomial σ ℤ)) ∧
  (∀ m : ℤ, m.natAbs ≤ 2 ^ g → bounded_height_number_field_structure g (C m : MvPolynomial σ ℤ)) ∧ (bounded_height_number_field_structure g P → bounded_height_number_field_structure g (-P)) ∧
  (bounded_height_number_field_structure g P → bounded_height_number_field_structure g Q → bounded_height_number_field_structure (g + 1) (P + Q)) ∧ (bounded_height_number_field_structure g P → bounded_height_number_field_structure g' Q → bounded_height_number_field_structure (g + g') (P * Q)) ∧
  (bounded_height_number_field_structure g P → ∀ k, bounded_height_number_field_structure (k * g) (P ^ k)) ∧ (bounded_height_number_field_structure g P → ∀ i, bounded_height_number_field_structure (2 * g) (pderiv i P)) ∧
  (bounded_height_number_field_structure g P → ∀ f : σ → τ, bounded_height_number_field_structure g (rename f P)) ∧ (bounded_height_number_field_structure g P → P.support.card ≤ 2 ^ g) ∧
  (bounded_height_number_field_structure g P → ∀ f : σ → MvPolynomial τ ℤ, (∀ i, bounded_height_number_field_structure g' (f i)) → bounded_height_number_field_structure (g + g * g') (aeval f P)) ∧
  (∀ (s : Finset τ) (f : τ → MvPolynomial σ ℤ), (∀ i ∈ s, bounded_height_number_field_structure g (f i)) →
    bounded_height_number_field_structure (g + s.card) (∑ i ∈ s, f i) ∧ bounded_height_number_field_structure (s.card * g) (∏ i ∈ s, f i)) ∧
  (∀ [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ)), (∀ i j, bounded_height_number_field_structure g (M i j)) →
    bounded_height_number_field_structure (Fintype.card τ * (g + Fintype.card τ)) M.det) ∧
  (∀ R : MvPolynomial (σ ⊕ τ) ℤ, bounded_height_number_field_structure g R → ∀ a, bounded_height_number_field_structure g ((sumAlgEquiv ℤ σ τ R).coeff a)) ∧
  (∀ R : MvPolynomial (Option σ) ℤ, bounded_height_number_field_structure g R → poly_of_mv_poly_bounded_bounded_model_framework g (optionEquivLeft ℤ σ R)) ∧
  ∀ R : MvPolynomial (Option σ) ℤ, poly_of_mv_poly_bounded_bounded_model_framework g (optionEquivLeft ℤ σ R) → bounded_height_number_field_structure (2 * g + 1) R

end bounded_height_framework.V.algebraic_independence_bounding
