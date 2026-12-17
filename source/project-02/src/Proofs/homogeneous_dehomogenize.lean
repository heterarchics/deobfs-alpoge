import Proofs.localization_subalgebra
import Proofs.valuation_transfer_chains

noncomputable section

namespace bounded_height_framework.height_valuation_transfer

open bounded_height_framework.V.extended_scheme_height_properties

namespace homogeneous_dehomogenization

open MvPolynomial

def hom {n : ℕ} {L : Type} [Field L] (P : MvPolynomial (Fin n) L) (b : Fin n) (e : ℕ) :
    MvPolynomial (Fin n) L :=
  ∑ m ∈ P.support, monomial m (P.coeff m) * X b ^ (e - m.degree)

theorem dehomogenized_is_homogeneous {n : ℕ} {L : Type} [Field L] (P : MvPolynomial (Fin n) L)
    (b : Fin n) (e : ℕ) (he : ∀ m ∈ P.support, m.degree ≤ e) :
    (hom P b e).IsHomogeneous e := by
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have h := (isHomogeneous_monomial (P.coeff m) (rfl : m.degree = m.degree)).mul
    ((isHomogeneous_X L b).pow (e - m.degree))
  have coroot_commutes_with_other_e := he m hm
  convert h using 1
  omega

theorem hom_aeval_eq_aeval {n : ℕ} {L S : Type} [Field L] [Field S] [Algebra L S]
    (P : MvPolynomial (Fin n) L) (b : Fin n) (e : ℕ) (he : ∀ m ∈ P.support, m.degree ≤ e)
    (z : Fin n → S) (hz : z b ≠ 0) :
    aeval z (hom P b e) = z b ^ e * aeval (fun a => z a / z b) P := by
  conv_rhs => rw [P.as_sum]
  simp only [hom, map_sum, Finset.mul_sum, map_mul, map_pow, aeval_X, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : z b ^ e = z b ^ m.degree * z b ^ (e - m.degree) := by
    rw [← pow_add, Nat.add_sub_cancel' (he m hm)]
  have hp : (m.prod fun i k => (z i / z b) ^ k) * z b ^ m.degree = m.prod fun i k => z i ^ k := by
    simp only [Finsupp.prod, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
      Finsupp.degree_apply]
    field_simp
  rw [hd, ← hp]
  ring

end homogeneous_dehomogenization

theorem homogeneous_dehomogenization : specialized_aeval_points := by
  intro L K _ _ _ X y b P hy hb hP
  classical
  have he : ∀ m ∈ P.support, m.degree ≤ P.totalDegree := fun m hm =>
    MvPolynomial.le_totalDegree hm
  have hG := hy.2 (homogeneous_dehomogenization.hom P b P.totalDegree) P.totalDegree
    (homogeneous_dehomogenization.dehomogenized_is_homogeneous P b _ he)
    (by rw [homogeneous_dehomogenization.hom_aeval_eq_aeval P b _ he X.x (X.x_ne b), hP, mul_zero])
  rw [homogeneous_dehomogenization.hom_aeval_eq_aeval P b _ he y hb] at hG
  exact (mul_eq_zero.mp hG).resolve_left (pow_ne_zero _ hb)

end bounded_height_framework.height_valuation_transfer
