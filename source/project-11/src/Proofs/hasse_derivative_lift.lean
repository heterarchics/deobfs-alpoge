import Proofs.hensel_lift_transcendence_3

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
open Polynomial

section Symbols
variable {R : Type} [CommRing R] [Algebra ℚ R]

def companion_matrix_hensel_lift_main_2_3 (n : ℕ) (g : R[X]) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.1 + 1 = n then -g.coeff i else if i.1 = j.1 + 1 then 1 else 0

def normalized_derivative_hensel_lift_main_2 (n : ℕ) (g : R[X]) : R[X] := ((n + 1 : ℚ)⁻¹) • derivative g

def hasse_charpoly (n k : ℕ) (g : R[X]) : R[X] :=
  (aeval (companion_matrix_hensel_lift_main_2_3 n (normalized_derivative_hensel_lift_main_2 n g)) (hasseDeriv k g)).charpoly

def hasse_derivative_list : ℕ → R[X] → List R
  | 0, _ => []
  | n + 1, g => (List.range (n + 1)).map g.coeff ++ hasse_derivative_list n (normalized_derivative_hensel_lift_main_2 n g) ++
      (List.range (n + 1)).flatMap fun k => hasse_derivative_list n (hasse_charpoly n k g)

def monic_poly_from_coeffs_hensel_lift_main_2 {d : ℕ} (t : Fin d → R) : R[X] := X ^ d + ∑ i, C (t i) * X ^ (i : ℕ)

def reversed_hasse_list {d : ℕ} (t : Fin d → R) : List R :=
  hasse_derivative_list d (monic_poly_from_coeffs_hensel_lift_main_2 t) ++ hasse_derivative_list d ((-1) ^ d * (monic_poly_from_coeffs_hensel_lift_main_2 t).comp (1 - X))
end Symbols

def divisibility_height_bounds_2 : Prop := (∀ (R S : Type) [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (φ : R →ₐ[ℚ] S) (d : ℕ) (t : Fin d → R), reversed_hasse_list (φ ∘ t) = (reversed_hasse_list t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, number_field_height_closure.size_constraints 2 (degree_factorial_bound d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f

def unit_poly_coeff_bounds : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ), G.natDegree ≤ n → G.eval 1 = 0 →
    (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) → w (G.coeff k) ≤
      4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
          (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))

def power_series_log_derivative_at_zero {L : Type} [Field L] (y : PowerSeries L) : L :=
  PowerSeries.coeff 1 y / PowerSeries.coeff 0 y

def characteristic_polynomial_factorization : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ)
  (a : Fin n → R) (h : R[X]), (aeval (companion_matrix_hensel_lift_main_2_3 n (∏ i, (X - C (a i)))) h).charpoly = ∏ i,
      (X - C (h.eval (a i)))

def power_series_polynomial_root_factorization : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
  (g : (PowerSeries L)[X]), g.Monic → g.natDegree = n →
    (∀ s ∈ hasse_derivative_list n g, PowerSeries.coeff 0 s = 0 → s = 0) → ∃ a : Fin n → PowerSeries L, g = ∏ i,
      (X - C (a i)) ∧ (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧ ∀ i j,
          PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

def root_valuation_bound_hensel_lift_transcendence : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x =
      0 → x ≠ 0 →
  (∀ s ∈ hasse_derivative_list n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (power_series_log_derivative_at_zero s) ≤ 1) →
    w (power_series_log_derivative_at_zero x) ≤ (4 * d * 4 ^ d * max 1 (w (d.factorial : L))⁻¹) ^ n ∧
    ∀ (q : ℕ) (ρ : L), q.Prime → d < q → IsNonarchimedean w → w q = (q : ℝ)⁻¹ → w ρ ≤ 1 →
      (∀ s ∈ hasse_derivative_list n g, s ≠ 0 → ∃ e : ℤ, w (PowerSeries.coeff 0 s) = (q : ℝ) ^ (-e) ∧
          w (power_series_log_derivative_at_zero s - ρ * e) < 1) →
      ∃ e : ℚ, ¬ q ∣ e.den ∧ w (PowerSeries.coeff 0 x) = (q : ℝ) ^ (-(e : ℝ)) ∧
          w (power_series_log_derivative_at_zero x - ρ * e) < 1

def nonarchimedean_root_valuation_bound : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (d n : ℕ)
  (g : (PowerSeries L)[X]) (x : PowerSeries L), n ≤ d → g.Monic → g.natDegree = n → g.eval x = 0 →
  IsNonarchimedean w → w (d.factorial : L) = 1 →
  (∀ s ∈ hasse_derivative_list n g, (PowerSeries.coeff 0 s = 0 → s = 0) ∧ w (power_series_log_derivative_at_zero s) ≤ 1) → w (power_series_log_derivative_at_zero x) ≤ 1

def monic_poly_splitting : Prop := hensel_lift_power_series_hensel_lift_transcendence → characteristic_polynomial_factorization → power_series_polynomial_root_factorization
def main_theorem_conjunction_hensel_lift_transcendence : Prop := characteristic_polynomial_factorization → power_series_polynomial_root_factorization → unit_poly_coeff_bounds → root_valuation_bound_hensel_lift_transcendence ∧
    nonarchimedean_root_valuation_bound

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence
