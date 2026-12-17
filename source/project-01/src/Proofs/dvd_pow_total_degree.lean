import Mathlib

namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial

theorem dvd_pow_total_degree {σ F : Type} [Field F]
    {a b : MvPolynomial σ F} {m : ℕ}
    (hb : b ≠ 0) (h : a ∣ b ^ m) : a ∣ b ^ a.totalDegree := by
  classical
  induction a using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ =>
    exact absurd (zero_dvd_iff.mp h) (pow_ne_zero _ hb)
  | h₂ x hx =>
    exact hx.dvd
  | h₃ a p ha hp ih =>
    have hp0 : p ≠ 0 := hp.ne_zero
    have hpb : p ∣ b := hp.dvd_of_dvd_pow (dvd_trans (dvd_mul_right p a) h)
    have hab : a ∣ b ^ a.totalDegree := ih (dvd_trans (dvd_mul_left a p) h)
    have total_coeff_degree : 1 ≤ p.totalDegree := by
      by_contra hlt
      have hC : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
      have hc : p.coeff 0 ≠ 0 := fun hc => hp0 (by rw [hC, hc, C_0])
      exact hp.not_isUnit (hC ▸ (isUnit_iff_ne_zero.mpr hc).map C)
    rw [totalDegree_mul_of_isDomain hp0 ha]
    calc p * a ∣ b * b ^ a.totalDegree := mul_dvd_mul hpb hab
      _ = b ^ (a.totalDegree + 1) := (pow_succ' b _).symm
      _ ∣ b ^ (p.totalDegree + a.totalDegree) := pow_dvd_pow b (by omega)

end bounded_height_framework_2.witt_vector_valuation_filtration
