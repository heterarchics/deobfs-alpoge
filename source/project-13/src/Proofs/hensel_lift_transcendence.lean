import Proofs.witt_vector_approximation
import Proofs.good_model_mobius_branch
import Mathlib.RingTheory.Polynomial.RationalRoot
import Proofs.iterated_power_growth_bound

section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.One
open MvPolynomial NumberField bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

def padic_valuation_condition {ι : Type} (q : ℕ) (x v : ι → ℚ) : Prop :=
  ∃ c : ℚ, 0 ≤ padicValRat q (q * c) ∧ ∀ l, 0 ≤ padicValRat q (v l / x l - c * padicValRat q (x l))

def auxiliary_bound_property_hensel_lift_transcendence {σ ι : Type} [Fintype σ] [DecidableEq σ] (x : ι → ℚ) (V : Matrix σ ι ℚ)
    (G : ℝ) : Prop :=
  ∃ (S : Finset Nat.Primes) (o : Nat.Primes → ℝ) (o' : ℝ), (∀ q ∉ S, o q = 0) ∧
    G ≤ ∑ q ∈ S, o q * Real.log (q : ℕ) + o' ∧ ∀ C : Matrix σ σ ℚ, C.det ≠ 0 →
      (∀ q : Nat.Primes, (∀ a, padic_valuation_condition q x ((C * V) a)) → o q ≤ padicValRat q C.det) ∧
      ((∀ a l, |(C * V) a l / x l| ≤ 1) → o' ≤ -Real.log |(C.det : ℝ)|)

def threshold_parameter (K k L : ℕ) : ℕ := 10 ^ 12 * (K + 1) ^ 3 * k * (L + 1)

def lifted_solution_exists {σ ι : Type} [Fintype σ] {d : ℕ} (ξ : ι → MvPolynomial (Fin d) ℤ) (a : Fin d → ℚ)
    (v : Matrix σ (Fin d) ℚ) :
    Prop :=
  ∀ c : σ → ℚ, ∃ γ : Fin d → PowerSeries ℚ, (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧
    PowerSeries.coeff 1 (γ l) = ∑ b, c b * v b l) ∧ ∀ i, aeval a (ξ i) = 0 → aeval γ (ξ i) = 0

def degree_factorial_bound (d : ℕ) : ℕ := (d + 3).factorial ^ 6

def schanuel_height_assembly : Prop := ∀ d : ℕ, ∃ (N : ℕ) (ξ : Fin N → MvPolynomial (Fin d) ℤ), N ≤ degree_factorial_bound d ∧
  (∀ i, choice_admissibility 2 (degree_factorial_bound d) (ξ i)) ∧ ∀ (F : Type) [Field F] [NumberField F] (x₀ : F) (s : ℕ)
    (v : Matrix (Fin s) (Fin d) ℚ), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 →
        LinearIndependent ℚ v.row →
    lifted_solution_exists ξ (charpoly_coeff_vector d x₀) v →
    auxiliary_bound_property_hensel_lift_transcendence (fun i : {i // aeval (charpoly_coeff_vector d x₀) (ξ i) ≠ 0} => aeval (charpoly_coeff_vector d x₀) (ξ i))
      (Matrix.of fun b i => ∑ l, aeval (charpoly_coeff_vector d x₀) (pderiv l (ξ i)) * v b l)
      (s * (diophantine_approximation_height_bounds.ht x₀ - diophantine_approximation_height_bounds.normalized_varying_places_height x₀ - Real.log |(discr F : ℝ)| / d) - degree_factorial_bound d)

end bounded_height_framework.One

end

end

section

open scoped BigOperators
noncomputable section

namespace bounded_height_framework.One
open MvPolynomial NumberField bounded_height_framework.height_bound_implications.Core bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

def hensel_lift_power_series_root_hensel_lift_main_2_3 : Prop := ∀ (L : Type) [Field L] (G : Polynomial (PowerSeries L)) (y : L),
  (G.map PowerSeries.constantCoeff).eval y = 0 →
      (G.map PowerSeries.constantCoeff).derivative.eval y ≠ 0 →
    ∃ η : PowerSeries L, G.eval η = 0 ∧ PowerSeries.constantCoeff η = y

def tower_level_computation (d n L : ℕ) : ℕ := threshold_parameter (degree_factorial_bound d ^ 3) (2 * (n + 2)) (L + 8 * (d + 3))

def field_lifting_and_implicit_function : Prop := ∀ (d n L m X s r : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F)
  (S : galois_descent_data_galois_descent_heights X (2 ^ 2 ^ L) s r (charpoly_coeff_vector d x₀)), Module.finrank ℚ F = d → x₀ ≠ 0 → x₀ ≠ 1 → s + r =
      d → 0 < s → 2 ≤ X →
  d + n + 2 ≤ L → diophantine_approximation_height_bounds.ht x₀ / (n + 2) ≤
      diophantine_approximation_height_bounds.ht x₀ - diophantine_approximation_height_bounds.normalized_varying_places_height x₀ - Real.log |(discr F : ℝ)| / d →
  ((m + 2) ^ 2 ^ 2 ^ tower_level_computation d n L : ℕ) * Real.log X ≤ diophantine_approximation_height_bounds.ht x₀ →
  uniform_shift_bound_section_bundle_quotient (2 ^ 2 ^ tower_level_computation d n L) m (diophantine_approximation_height_bounds.ht x₀) S.restrict_evaluation_to_finset

end bounded_height_framework.One

end

end

section

noncomputable section
namespace bounded_height_framework.One
open Polynomial bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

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
    (φ : R →ₐ[ℚ] S) (d : ℕ)
    (t : Fin d → R), reversed_hasse_list (φ ∘ t) = (reversed_hasse_list t).map φ) ∧
  ∀ d : ℕ, let 𝒮 := reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ)
    𝒮.length ≤ 2 * (d + 1).factorial ∧ ∀ f ∈ 𝒮, f.totalDegree ≤ d.factorial ^ 2 ∧
      ∃ F : MvPolynomial (Fin d) ℤ, choice_admissibility 2 (degree_factorial_bound d) F ∧
        F.map (Int.castRingHom ℚ) = (d.factorial ^ (d + 1).factorial ^ 2 : ℚ) • f

def unit_poly_coeff_bounds : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (w : AbsoluteValue L ℝ) (G : L[X]) (n k : ℕ),
  G.natDegree ≤ n → G.eval 1 = 0 → (∀ b, (derivative G).eval b = 0 → 1 ≤ w (b - 1)) →
    w (G.coeff k) ≤ 4 ^ n * max 1 (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1) ∧
      (IsNonarchimedean w → w (G.coeff k) ≤ (w (n.factorial : L))⁻¹ * w ((derivative G).eval 1))

def power_series_log_derivative_at_zero {L : Type} [Field L] (y : PowerSeries L) : L :=
  PowerSeries.coeff 1 y / PowerSeries.coeff 0 y

def charpoly_of_algebraic_eval : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℚ R] (n : ℕ)
    (a : Fin n → R) (h : R[X]),
  (aeval (companion_matrix_hensel_lift_main_2_3 n (∏ i, (X - C (a i)))) h).charpoly = ∏ i, (X - C (h.eval (a i)))

def power_series_monic_factorization : Prop := ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (n : ℕ)
    (g : (PowerSeries L)[X]),
  g.Monic → g.natDegree = n → (∀ s ∈ hasse_derivative_list n g, PowerSeries.coeff 0 s = 0 → s = 0) →
    ∃ a : Fin n → PowerSeries L, g = ∏ i, (X - C (a i)) ∧
        (∀ i, PowerSeries.coeff 0 (a i) = 0 → a i = 0) ∧
      ∀ i j, PowerSeries.coeff 0 (a i) = PowerSeries.coeff 0 (a j) → a i = a j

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

def monic_poly_splitting : Prop := hensel_lift_power_series_root_hensel_lift_main_2_3 → charpoly_of_algebraic_eval → power_series_monic_factorization
def main_theorem_conjunction_hensel_lift_transcendence : Prop := charpoly_of_algebraic_eval → power_series_monic_factorization → unit_poly_coeff_bounds → root_valuation_bound_hensel_lift_transcendence ∧
    nonarchimedean_root_valuation_bound

end bounded_height_framework.One

end

end
