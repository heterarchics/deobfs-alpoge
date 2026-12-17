module
public import Proofs.witt_vector_jacobian
public import Proofs.bounded_poly_mobius_data

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.One
open MvPolynomial NumberField bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

def padic_valuation_condition {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))

def green_function_bound {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ) (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, padic_valuation_condition q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)

def busemann_retraction_structure {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ) : Prop :=
  (∀ a b, V a (.inl b) = if a = b then 1 else 0) ∧ ∀ a i, ∑ l, aeval x (pderiv l (ρ i)) * V a l = 0

def auxiliary_height_bound_property_hensel_lift_main_2 (K k g κ m T : ℕ) : Prop :=
  ∀ (s r X : ℕ) (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ) (x : Fin s ⊕ Fin r → ℚ) (V : Matrix (Fin s) (Fin s ⊕ Fin r) ℚ)
    (J : ℝ), 0 < s → 0 < r → s + r ≤ K → 2 ≤ X → (∀ i, choice_admissibility X g (ρ i) ∧ aeval x (ρ i) = 0) →
    aeval x (bounded_height_framework.V.four_distinct_indices.det_ratio_def ρ) ≠ 0 → (∀ l, x l ≠ 0) → busemann_retraction_structure ρ x V → T * Real.log X ≤ J →
    ∑ l, Height.logHeight₁ (x l) ≤ K * J → green_function_bound x V (J / k) → uniform_shift_bound_section_bundle_quotient κ m J fun i => x (.inl i)

def threshold_parameter (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)

def main_theorem_statement_hensel_lift_main_2 : Prop := ∀ K k L m : ℕ, 0 < k → k ≤ 2 ^ L →
  auxiliary_height_bound_property_hensel_lift_main_2 K k (2 ^ 2 ^ L) (2 ^ 2 ^ threshold_parameter K k L) m ((m + 2) ^ 2 ^ 2 ^ threshold_parameter K k L)

def formal_deformation_lift {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ) (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0

def degree_factorial_bound (d : ℕ) : ℕ := (d + 3).factorial ^ 6

def schanuel_height_assembly : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ degree_factorial_bound d ∧
  (∀ i, choice_admissibility 2 (degree_factorial_bound d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → LinearIndependent ℚ v.row →
    formal_deformation_lift ξ (charpoly_coefficient_map d x₀) v →
    green_function_bound (fun i : {i // aeval (charpoly_coefficient_map d x₀) (ξ i) ≠ 0} => aeval (charpoly_coefficient_map d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (charpoly_coefficient_map d x₀) (pderiv l (ξ i)) * v b l)
      (s * (diophantine_approximation_height_bounds.ht x₀ - diophantine_approximation_height_bounds.normalized_varying_places_height x₀ - Real.log |(discr F : ℝ)| / d) - degree_factorial_bound d)

end bounded_height_framework.One
