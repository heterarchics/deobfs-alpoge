module

public import Proofs.elliptic_curve_discriminant
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

def weierstrass_curve_from_integers (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

theorem discriminant_of_weierstrass_curve_from_integers (A B : ℤ) : (weierstrass_curve_from_integers A B).Δ = -16 * elliptic_curve_discriminant A B := by
  simp [weierstrass_curve_from_integers, elliptic_curve_discriminant, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

theorem j_invariant_of_weierstrass_curve_from_integers (A B : ℤ) [(weierstrass_curve_from_integers A B).IsElliptic] :
    (weierstrass_curve_from_integers A B).j = scaled_resultant_ratio A B := by
  have h : (weierstrass_curve_from_integers A B).Δ ≠ 0 := (weierstrass_curve_from_integers A B).isUnit_Δ.ne_zero
  have h2 : (elliptic_curve_discriminant A B : ℚ) ≠ 0 := by rw [discriminant_of_weierstrass_curve_from_integers] at h; simpa using h
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', discriminant_of_weierstrass_curve_from_integers,
    scaled_resultant_ratio]
  simp [weierstrass_curve_from_integers, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  field_simp
  ring

theorem zeta_sum_10_equals_riemann_zeta_10 : (zeta_sum_10 : ℂ) = riemannZeta 10 := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num), zeta_sum_10]
  push_cast
  refine tsum_congr fun n => ?_
  rw [show (10 : ℂ) = ((10 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

theorem divisibility_of_discriminant_expression (A B : ℤ) (hD : elliptic_curve_discriminant A B ≠ 0) :
    coprime_large_prime_product A B ^ 2 ∣ large_prime_factor_product A B := by
  unfold coprime_large_prime_product large_prime_factor_product
  rw [← Finset.prod_pow]
  have hm : ∀ p ∈ (Nat.gcd A.natAbs B.natAbs).primeFactors, (p : ℤ) ∣ A ∧ (p : ℤ) ∣ B :=
    fun p hp =>
      ⟨Int.natCast_dvd.2 ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left _ _)),
        Int.natCast_dvd.2 ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right _ _))⟩
  rw [Finset.prod_congr rfl (g := fun p : ℕ => if (p : ℤ) ∣ A then p ^ 2 else p)
    fun p hp => by simp [(hm p (Finset.mem_filter.1 hp).1).1]]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  obtain ⟨h1, h2, _⟩ := Finset.mem_filter.1 hp
  refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors h1, ?_,
    Int.natAbs_ne_zero.2 hD⟩, h2⟩
  refine Int.natCast_dvd.1 (dvd_add ?_ ?_)
  · exact (dvd_pow (hm p h1).1 (by norm_num)).mul_left _
  · exact (dvd_pow (hm p h1).2 (by norm_num)).mul_left _

end valuation_height_bounds_4.abc_discriminant_gcd
