module
public import Proofs.elliptic_torsion_specialization

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve
open scoped Classical PowerSeries Polynomial

noncomputable def rat_func_derivative {L : Type} [Field L] (r : RatFunc L) : RatFunc L :=
  (algebraMap L[X] (RatFunc L) (Polynomial.derivative r.num) *
        algebraMap L[X] (RatFunc L) r.denom -
      algebraMap L[X] (RatFunc L) r.num *
        algebraMap L[X] (RatFunc L) (Polynomial.derivative r.denom)) /
    algebraMap L[X] (RatFunc L) r.denom ^ 2

noncomputable def elliptic_curve_polynomial_valuation_height_bounds_5 {L : Type} [Field L] (A B : L) : RatFunc L :=
  RatFunc.X ^ 3 + RatFunc.C A * RatFunc.X + RatFunc.C B

noncomputable def division_polynomial_weierstrass {L : Type} [Field L] (A B : L) (h : RatFunc L) : RatFunc L :=
  elliptic_curve_polynomial_valuation_height_bounds_5 A B * rat_func_derivative h + (3 * RatFunc.X ^ 2 + RatFunc.C A) / 2 * h

def division_poly_coeff_a {R : Type} [CommRing R] (A : R) (p : ℕ) (x : ℕ → R) : R :=
  A - 5 * ∑ k ∈ Finset.Ico 1 p, (3 * x k ^ 2 + A)

def division_poly_coeff_b {R : Type} [CommRing R] (A B : R) (p : ℕ) (x : ℕ → R) : R :=
  B - 7 * ∑ k ∈ Finset.Ico 1 p, (5 * x k ^ 3 + 3 * A * x k + 2 * B)

noncomputable def division_poly_partial_fractions {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : RatFunc L :=
  RatFunc.X + ∑ k ∈ Finset.Ico 1 p,
    (RatFunc.C (3 * x k ^ 2 + A) / (RatFunc.X - RatFunc.C (x k)) +
      2 * RatFunc.C (x k ^ 3 + A * x k + B) / (RatFunc.X - RatFunc.C (x k)) ^ 2)

def division_poly_cubic_identity {L : Type} [Field L] (A B : L) (p : ℕ) (x : ℕ → L) : Prop :=
  elliptic_curve_polynomial_valuation_height_bounds_5 A B * rat_func_derivative (division_poly_partial_fractions A B p x) ^ 2 =
    division_poly_partial_fractions A B p x ^ 3 + RatFunc.C (division_poly_coeff_a A p x) * division_poly_partial_fractions A B p x +
      RatFunc.C (division_poly_coeff_b A B p x)

def division_poly_cubic_on_curve : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (W : WeierstrassCurve F) (p : ℕ) (T : W.toAffine.Point),
    W.a₁ = 0 → W.a₂ = 0 → W.a₃ = 0 → W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p →
      division_poly_cubic_identity W.a₄ W.a₆ p (fun k => (k • T).xRep 0)

def division_poly_derivative_hahn_valuation_height_bounds_5_3 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (A B : K⟦X⟧) (p : ℕ) (x : ℕ → K⟦X⟧),
    division_poly_cubic_identity (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
        (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) →
      ∃ h : RatFunc (LaurentSeries K),
        (RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) (division_poly_coeff_a A p x))) *
              division_poly_partial_fractions (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
                (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) +
            RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) (division_poly_coeff_b A B p x)))) /
          (2 * (division_poly_partial_fractions (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
                  (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) ^ 3 +
                RatFunc.C (HahnSeries.ofPowerSeries ℤ K (division_poly_coeff_a A p x)) *
                  division_poly_partial_fractions (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) p
                    (fun k => HahnSeries.ofPowerSeries ℤ K (x k)) +
                RatFunc.C (HahnSeries.ofPowerSeries ℤ K (division_poly_coeff_b A B p x)))) =
        (RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) A)) * RatFunc.X +
              RatFunc.C (HahnSeries.ofPowerSeries ℤ K (PowerSeries.derivative (R := K) B))) /
            (2 * elliptic_curve_polynomial_valuation_height_bounds_5 (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B)) +
          division_polynomial_weierstrass (HahnSeries.ofPowerSeries ℤ K A) (HahnSeries.ofPowerSeries ℤ K B) h

def division_poly_linear_coefficients_vanish : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B a b : L) (h : RatFunc L), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    RatFunc.C a + RatFunc.C b * RatFunc.X = division_polynomial_weierstrass A B h → a = 0 ∧ b = 0

def polynomial_bezout_identity_valuation_height_bounds_5_3 : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B α β : L), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    ∃ (a b : L) (U : L[X]),
      Polynomial.C α * Polynomial.X + Polynomial.C β =
          2 * (Polynomial.X ^ 3 + Polynomial.C A * Polynomial.X + Polynomial.C B) *
              (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.derivative U) -
            U * (3 * Polynomial.X ^ 2 + Polynomial.C A) ∧
        2 * (4 * A ^ 3 + 27 * B ^ 2) * b = 3 * (2 * A * β - 3 * B * α)

def single_root_partial_fraction : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B e : L),
    RatFunc.C (3 * e ^ 2 + A) / (RatFunc.X - RatFunc.C e) +
        2 * RatFunc.C (e ^ 3 + A * e + B) / (RatFunc.X - RatFunc.C e) ^ 2 =
      RatFunc.X - RatFunc.C e + division_polynomial_weierstrass A B (-2 / (RatFunc.X - RatFunc.C e))

def division_poly_aeval_derivative : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (A B A' B' : L) (I : RatFunc L) (U : L[X]),
    elliptic_curve_polynomial_valuation_height_bounds_5 A B * rat_func_derivative I ^ 2 = I ^ 3 + RatFunc.C A' * I + RatFunc.C B' →
    rat_func_derivative I ≠ 0 →
      division_polynomial_weierstrass A B
          (Polynomial.aeval I U / (I ^ 3 + RatFunc.C A' * I + RatFunc.C B') * rat_func_derivative I) =
        Polynomial.aeval I (Polynomial.derivative U) -
          Polynomial.aeval I U * (3 * I ^ 2 + RatFunc.C A') /
            (2 * (I ^ 3 + RatFunc.C A' * I + RatFunc.C B'))

def main_theorem_chain_valuation_height_bounds_5 : Prop :=
  reduction_to_zero_j_invariant → elliptic_curve_torsion_point_specialization → discriminant_torsion_formula → division_poly_cubic_on_curve →
    division_poly_derivative_hahn_valuation_height_bounds_5_3 → division_poly_linear_coefficients_vanish → polynomial_bezout_identity_valuation_height_bounds_5_3 → single_root_partial_fraction →
      division_poly_aeval_derivative → elliptic_curve_torsion_coefficient_relation

end valuation_height_bounds_4
