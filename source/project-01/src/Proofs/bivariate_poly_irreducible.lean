import Proofs.uniform_height_bounds_2
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open MvPolynomial

private theorem x0_minus_x1_irreducible (K : Type) [Field K] :
    Irreducible (X 0 - X 1 : MvPolynomial (Fin 2) K) := by
  have hc : (X 0 - X 1 : MvPolynomial (Fin 2) K).coeff (Finsupp.single 0 1) = 1 := by
    have kernel_nonzero : (Finsupp.single (1 : Fin 2) 1) ≠ Finsupp.single 0 1 := by
      rw [Ne, Finsupp.single_left_inj one_ne_zero]; decide
    simp [coeff_X, kernel_nonzero]
  refine irreducible_of_totalDegree_eq_one (le_antisymm ?_ ?_) fun x hx => ?_
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · have h := le_totalDegree (mem_support_iff.mpr (by rw [hc]; exact one_ne_zero))
    rwa [Finsupp.sum_single_index rfl] at h
  · exact isUnit_of_dvd_one (hc ▸ hx _)

private theorem nondivisibility_via_evaluation {K : Type} [Field K] {p q : MvPolynomial (Fin 2) K}
    (f : Fin 2 → K) (hp : eval f p = 0) (hq : eval f q ≠ 0) : ¬ p ∣ q := fun h =>
  hq (zero_dvd_iff.mp (hp ▸ map_dvd (eval f) h))

theorem x0_x1_x0_minus_x1_squarefree (K : Type) [Field K] :
    Squarefree (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) K) := by
  have h0 : Irreducible (X 0 : MvPolynomial (Fin 2) K) := X_prime.irreducible
  have h1 : Irreducible (X 1 : MvPolynomial (Fin 2) K) := X_prime.irreducible
  have height_zero_one_bound : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 1) :=
    h0.isRelPrime_iff_not_dvd.mpr (nondivisibility_via_evaluation ![0, 1] (by simp) (by simp))
  have h0d : IsRelPrime (X 0 : MvPolynomial (Fin 2) K) (X 0 - X 1) :=
    h0.isRelPrime_iff_not_dvd.mpr (nondivisibility_via_evaluation ![0, 1] (by simp) (by simp))
  have h_deriv_ext_alg_closed : IsRelPrime (X 1 : MvPolynomial (Fin 2) K) (X 0 - X 1) :=
    h1.isRelPrime_iff_not_dvd.mpr (nondivisibility_via_evaluation ![1, 0] (by simp) (by simp))
  exact squarefree_mul_iff.mpr ⟨h0d.mul_left h_deriv_ext_alg_closed,
    squarefree_mul_iff.mpr ⟨height_zero_one_bound, h0.squarefree, h1.squarefree⟩,
    (x0_minus_x1_irreducible K).squarefree⟩

end bounded_height_framework_2.algebraic_number_theory_minkowski
