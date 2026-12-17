module
public import Proofs.height_bound_equivalence
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.pair_with_step_bound
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data bounded_height_framework.divisor_bound_lattice_geometry.pair_nonvanishing_indexed_family

def has_nontrivial_univariate_representative {m : ℕ} (I : Set (MvPolynomial (Fin m) ℚ)) (x : Fin m → ℤ) : Prop :=
  ∃ p : Fin m → Polynomial ℚ, (∃ i, 0 < (p i).natDegree) ∧ (∀ i, (p i).eval 0 = x i) ∧
    ∀ F ∈ I, aeval p F = 0

def bounded_counting_function (V : ℕ → ℕ) : Prop := ∀ n m : ℕ, m ≤ n → ∀ X ≥ (1 : ℝ), ∀ (I : Set (MvPolynomial (Fin m) ℚ))
  (T : Finset (Fin m → ℤ)), (∀ F ∈ I, F.totalDegree ≤ n) →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span I) ≤ 1 →
    (∀ x ∈ T, (∀ i, |(x i : ℝ)| ≤ X) ∧ (∀ F ∈ I, aeval (fun i => (x i : ℚ)) F = 0) ∧ ¬ has_nontrivial_univariate_representative I x) →
      (T.card : ℝ) ≤ V n * X ^ (1 / (n + 1) : ℝ)

variable {Z : Type} {r s : ℕ}

def kernel_ideal (ρ : Fin s → MvPolynomial (Z ⊕ (Fin r ⊕ Fin s)) ℤ) (z : Z → ℚ) (H : MvPolynomial (Fin r) ℚ) :
    Set (MvPolynomial (Fin (r + s)) ℚ) :=
  insert (rename (fun a => finSumFinEquiv (.inl a)) H)
    (Set.range fun i => rename finSumFinEquiv (aeval (Sum.elim (fun j => C (z j)) X) (ρ i)))

def height_threshold_prime_ideal_dimension_extension (G : ℕ → ℕ) (g : ℕ) (z : Z → ℚ) [Fintype Z] (m : ℕ) (X : ℝ) : ℝ :=
  (1 / (g + 1) : ℝ) * (∑ j, Height.logHeight₁ (z j) + m * Real.log X) + G (g + 1)

def main_counting_proposition : Prop := ∀ (G V : ℕ → ℕ), unconditional_height_bound_implicit_height_bound_framework G → bounded_counting_function V → ∀ (g r s : ℕ) (Z : Type) [Fintype Z]
  (ρ : Fin s → MvPolynomial (Z ⊕ (Fin r ⊕ Fin s)) ℤ) (z : Z → ℚ) (X : ℝ) (T : Finset (Fin r ⊕ Fin s → ℤ)),
    Fintype.card (Z ⊕ (Fin r ⊕ Fin s)) ≤ g → (∀ i, main_estimates_and_descent g (ρ i)) → 1 ≤ X →
    (∀ x ∈ T, ∀ l, |(x l : ℝ)| ≤ X) → (∀ x ∈ T, ∃ v, implicit_point_condition ρ z (fun l => (x l : ℚ)) v) →
    (∀ x ∈ T, ∀ v, implicit_point_condition ρ z (fun l => (x l : ℚ)) v → ∃ (I : Fin r → Fin r ⊕ Fin s)
      (b : Nat.Primes → Fin r → Fin r ⊕ Fin s), cauchy_determinant (fun l => (x l : ℚ)) v I ≠ 0 ∧
        (∀ q, cauchy_determinant (fun l => (x l : ℚ)) v (b q) ≠ 0) ∧
        height_threshold_prime_ideal_dimension_extension G g z (r + s) X < height_bound_expression_height_bound_equivalence z (fun l => (x l : ℚ)) v I b) →
    (∀ H : MvPolynomial (Fin r) ℚ, H ≠ 0 → H.totalDegree ≤ G g →
      ringKrullDim (MvPolynomial (Fin (r + s)) ℚ ⧸ Ideal.span (kernel_ideal ρ z H)) ≤ 1 ∧
      ∀ x ∈ T, eval (fun a => (x (.inl a) : ℚ)) H = 0 →
        ¬ has_nontrivial_univariate_representative (kernel_ideal ρ z H) fun m => x (finSumFinEquiv.symm m)) →
      (T.card : ℝ) ≤ V (G g + g) * X ^ (1 / (G g + g + 1) : ℝ)

def aeval_height_degree_lemmas : Prop := height_bound_property_height_bound_equivalence → main_counting_proposition

end bounded_height_framework.divisor_bound_lattice_geometry.pair_with_step_bound
