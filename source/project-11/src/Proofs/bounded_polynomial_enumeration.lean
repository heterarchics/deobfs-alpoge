import Proofs.fiber_sum_radical_condition
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Rat.Star
import Mathlib.RingTheory.SimpleRing.Principal

noncomputable section
namespace multivariate_polynomial_homogeneous.valuation_radical_condition.Choice
open MvPolynomial Finset

def fun_to_finsupp_bounded_polynomial_enumeration {k r : ℕ} (f : Fin k → Fin (r + 1)) : Fin k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (f i : ℕ)

theorem fun_to_finsupp_injective_bounded_polynomial_enumeration (k r : ℕ) : Function.Injective (fun_to_finsupp_bounded_polynomial_enumeration (k := k) (r := r)) := by
  intro f g h
  funext i
  have := congrArg (fun s : Fin k →₀ ℕ => s i) h
  simp [fun_to_finsupp_bounded_polynomial_enumeration] at this
  exact Fin.ext this

def bounded_poly_set_bounded_polynomial_enumeration (k r : ℕ) (B : ℤ) : Finset (MvPolynomial (Fin k) ℤ) :=
  (Fintype.piFinset fun _ : Fin k → Fin (r + 1) => Icc (-B) B).image fun c => ∑ f,
      monomial (fun_to_finsupp_bounded_polynomial_enumeration f) (c f)

theorem bounded_poly_set_card_bound (k r : ℕ) (B : ℤ) : #(bounded_poly_set_bounded_polynomial_enumeration k r B) ≤ #(Icc (-B) B) ^ ((r + 1) ^ k) := by
  unfold bounded_poly_set_bounded_polynomial_enumeration
  refine card_image_le.trans ?_
  simp

theorem bounded_poly_membership_bounded_polynomial_enumeration {k r : ℕ} {B : ℤ} {P : MvPolynomial (Fin k) ℤ} (hP : P.totalDegree ≤ r)
    (hc : ∀ a, |P.coeff a| ≤ B) : P ∈ bounded_poly_set_bounded_polynomial_enumeration k r B := by
  classical
  unfold bounded_poly_set_bounded_polynomial_enumeration
  refine mem_image.2 ⟨fun f => P.coeff (fun_to_finsupp_bounded_polynomial_enumeration f), Fintype.mem_piFinset.2 fun f =>
      mem_Icc.2 (abs_le.1 (hc _)), ?_⟩
  have hsub : P.support ⊆ univ.image (fun_to_finsupp_bounded_polynomial_enumeration (k := k) (r := r)) := by
    intro s hs
    have hle : ∀ i, s i < r + 1 := fun i =>
      Nat.lt_succ_of_le (((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree P i)).trans hP)
    refine mem_image.2 ⟨fun i => ⟨s i, hle i⟩, mem_univ _, ?_⟩
    ext i
    simp [fun_to_finsupp_bounded_polynomial_enumeration]
  show ∑ f, monomial (fun_to_finsupp_bounded_polynomial_enumeration f) (P.coeff (fun_to_finsupp_bounded_polynomial_enumeration f)) = P
  calc ∑ f, monomial (fun_to_finsupp_bounded_polynomial_enumeration f) (P.coeff (fun_to_finsupp_bounded_polynomial_enumeration f))
      = ∑ s ∈ univ.image (fun_to_finsupp_bounded_polynomial_enumeration (k := k) (r := r)), monomial s (P.coeff s) :=
        (sum_image (f := fun s => monomial s (P.coeff s)) fun f _ g _ h =>
            fun_to_finsupp_injective_bounded_polynomial_enumeration k r h).symm
    _ = ∑ s ∈ P.support, monomial s (P.coeff s) :=
        (sum_subset hsub fun s _ hs => by rw [notMem_support_iff.1 hs, monomial_zero]).symm
    _ = P := P.as_sum.symm

end multivariate_polynomial_homogeneous.valuation_radical_condition.Choice
