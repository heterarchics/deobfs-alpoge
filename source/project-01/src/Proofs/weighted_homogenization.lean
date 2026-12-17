module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual.good_hypothesis
open MvPolynomial

variable {ι B : Type} [Fintype ι]

def fiber_degree_count [DecidableEq B] (β : ι → B) (b : B) (m : ι →₀ ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => β i = b), m i

def weighted_homogenization_dual_homogenization [Fintype B] [DecidableEq B] {R : Type} [CommSemiring R] (β : ι → B) (o : B → ι) (D : B → ℕ)
    (P : MvPolynomial ι R) : MvPolynomial ι R :=
  ∑ m ∈ P.support, MvPolynomial.monomial (m + ∑ b, (D b - fiber_degree_count β b m) • Finsupp.single (o b) 1) (P.coeff m)

def dual_monomial_expansion : Prop :=
  ∀ (ι B R K : Type) [Fintype ι] [Fintype B] [DecidableEq B] [CommRing R] [Field K] [Algebra R K]
    (β : ι → B) (o : B → ι) (D : B → ℕ) (P : MvPolynomial ι R), (∀ b, β (o b) = b) →
    (∀ m ∈ P.support, ∀ b, fiber_degree_count β b m ≤ D b) →
    (∀ y : ι → K, (∀ b, y (o b) ≠ 0) → aeval y (weighted_homogenization_dual_homogenization β o D P) =
      (∏ b, y (o b) ^ D b) * aeval (fun i => y i / y (o (β i))) P) ∧
    (∀ (κ : B → K) (y : ι → K), aeval (fun i => κ (β i) * y i) (weighted_homogenization_dual_homogenization β o D P) =
      (∏ b, κ b ^ D b) * aeval y (weighted_homogenization_dual_homogenization β o D P)) ∧
    (weighted_homogenization_dual_homogenization β o D P).IsHomogeneous (∑ b, D b)

end bounded_height_framework_2.gaussian_theta_transformations.Dual.good_hypothesis
