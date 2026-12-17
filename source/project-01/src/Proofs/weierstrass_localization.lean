import Mathlib
import Proofs.normalized_log_height_2
import Proofs.weierstrass_curve_points
import Proofs.adic_height_inequality
import Proofs.derivation_extension_norms

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.L

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Ring

variable {R : Type*} [CommRing R]

def weierstrass_curve_from_parameter (l : R) : WeierstrassCurve R := { a₁ := 0, a₂ := -(1 + l), a₃ := 0, a₄ := l, a₆ := 0 }

def rel_n_e_definable (l : R) : R[X] := X * (X - 1) * (X - Polynomial.C l)

end Ring

section section_name_37

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 parameter_y_at_least_one : L) (hx : x1 ∈ O) (hy : parameter_y_at_least_one ∈ O)

def definable_eval_complex : MvPolynomial (Fin 2) O →+* O := MvPolynomial.eval ![⟨x1, hx⟩, ⟨parameter_y_at_least_one, hy⟩]

def prime_ideal : Ideal (MvPolynomial (Fin 2) O) :=
  RingHom.ker ((IsLocalRing.residue O).comp (definable_eval_complex O x1 parameter_y_at_least_one hx hy))

instance prime_ideal.prime_ideal_is_prime : (prime_ideal O x1 parameter_y_at_least_one hx hy).IsPrime := RingHom.ker_isPrime _

def localization_at_prime_derivation_existence_localization : Type := Localization.AtPrime (prime_ideal O x1 parameter_y_at_least_one hx hy)

instance localization_at_prime_derivation_existence_localization.comm_ring_instance : CommRing (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) :=
  inferInstanceAs (CommRing (Localization.AtPrime (prime_ideal O x1 parameter_y_at_least_one hx hy)))

instance localization_at_prime_derivation_existence_localization.localization_mv_poly_algebra : Algebra (MvPolynomial (Fin 2) O) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) :=
  inferInstanceAs (Algebra (MvPolynomial (Fin 2) O) (Localization.AtPrime (prime_ideal O x1 parameter_y_at_least_one hx hy)))

instance localization_at_prime_derivation_existence_localization.localization_O_algebra : Algebra O (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) :=
  inferInstanceAs (Algebra O (Localization.AtPrime (prime_ideal O x1 parameter_y_at_least_one hx hy)))

instance localization_at_prime_derivation_existence_localization.localization_is_localization : IsLocalization (prime_ideal O x1 parameter_y_at_least_one hx hy).primeCompl (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) :=
  inferInstanceAs (IsLocalization (prime_ideal O x1 parameter_y_at_least_one hx hy).primeCompl
    (Localization.AtPrime (prime_ideal O x1 parameter_y_at_least_one hx hy)))

def lift_to_O : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy →+* O :=
  IsLocalization.lift (M := (prime_ideal O x1 parameter_y_at_least_one hx hy).primeCompl) (g := definable_eval_complex O x1 parameter_y_at_least_one hx hy) fun u =>
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => u.2 (RingHom.mem_ker.2 h0)

def x_coord : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy := algebraMap (MvPolynomial (Fin 2) O) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (MvPolynomial.X 0)

def y_coord : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy := algebraMap (MvPolynomial (Fin 2) O) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (MvPolynomial.X 1)

def lambda_slope : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy :=
  x_coord O x1 parameter_y_at_least_one hx hy - y_coord O x1 parameter_y_at_least_one hx hy ^ 2 * Ring.inverse (x_coord O x1 parameter_y_at_least_one hx hy * (x_coord O x1 parameter_y_at_least_one hx hy - 1))

def derivative_eval_2 (u : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy := (derivative (rel_n_e_definable (lambda_slope O x1 parameter_y_at_least_one hx hy))).eval u

noncomputable def point_recursion : ℕ → localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy × localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy
  | 0 => (0, 0)
  | 1 => (x_coord O x1 parameter_y_at_least_one hx hy, y_coord O x1 parameter_y_at_least_one hx hy)
  | 2 =>
    let ℓ := derivative_eval_2 O x1 parameter_y_at_least_one hx hy (x_coord O x1 parameter_y_at_least_one hx hy) * Ring.inverse (2 * y_coord O x1 parameter_y_at_least_one hx hy)
    ((weierstrass_curve_from_parameter (lambda_slope O x1 parameter_y_at_least_one hx hy)).toAffine.addX (x_coord O x1 parameter_y_at_least_one hx hy) (x_coord O x1 parameter_y_at_least_one hx hy) ℓ,
      (weierstrass_curve_from_parameter (lambda_slope O x1 parameter_y_at_least_one hx hy)).toAffine.addY (x_coord O x1 parameter_y_at_least_one hx hy) (x_coord O x1 parameter_y_at_least_one hx hy)
        (y_coord O x1 parameter_y_at_least_one hx hy) ℓ)
  | n + 3 =>
    let q := point_recursion (n + 2)
    let ℓ := (q.2 - y_coord O x1 parameter_y_at_least_one hx hy) * Ring.inverse (q.1 - x_coord O x1 parameter_y_at_least_one hx hy)
    ((weierstrass_curve_from_parameter (lambda_slope O x1 parameter_y_at_least_one hx hy)).toAffine.addX q.1 (x_coord O x1 parameter_y_at_least_one hx hy) ℓ,
      (weierstrass_curve_from_parameter (lambda_slope O x1 parameter_y_at_least_one hx hy)).toAffine.addY q.1 (x_coord O x1 parameter_y_at_least_one hx hy) q.2 ℓ)

def x_minus_base (N : ℕ) : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy := (point_recursion O x1 parameter_y_at_least_one hx hy (N - 1)).1 - x_coord O x1 parameter_y_at_least_one hx hy

def construct_fin5_tuple (N : ℕ) : Fin 5 → localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy :=
  let l := lambda_slope O x1 parameter_y_at_least_one hx hy
  let x := fun i => (point_recursion O x1 parameter_y_at_least_one hx hy i).1
  let a2 := -(1 + l)
  let sum_x_coords := ∑ i ∈ Finset.Ioo 0 N, x i
  let t1 := ∑ i ∈ Finset.Ioo 0 N, derivative_eval_2 O x1 parameter_y_at_least_one hx hy (x i)
  let t2 := ∑ i ∈ Finset.Ioo 0 N, (2 * (rel_n_e_definable l).eval (x i) + x i * derivative_eval_2 O x1 parameter_y_at_least_one hx hy (x i))
  let n : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy := N
  let p := (a2 * Ring.inverse 3 - sum_x_coords) * Ring.inverse n
  let Q := (a2 ^ 2 - 3 * (l - 5 * t1)) * Ring.inverse (9 * n ^ 2)
  let R := (2 * a2 ^ 3 * Ring.inverse 27 - a2 * (l - 5 * t1) * Ring.inverse 3 +
      (-4 * a2 * t1 - 7 * t2)) * Ring.inverse (2 * n ^ 3)
  ![l, Ring.inverse (2 * l * (l - 1)), p + l, Q, R]

end section_name_37

def valuation_conditions_derivation_existence_localization {L : Type} [Field L] (O : ValuationSubring L) (integral_operator_analytic : L) (N : ℕ) : Prop :=
  O.valuation (2 * (N : L)) = 1 ∧ O.valuation (3 : L) = 1 ∧ O.valuation integral_operator_analytic = 1 ∧
    O.valuation (1 - integral_operator_analytic) = 1

def derivation_vanishes_on_base_derivation_existence_localization {L : Type} [Field L] {O : ValuationSubring L} {B : Type} [CommRing B] [Algebra O B]
    (d : Derivation ℤ B B) : Prop :=
  ∀ c : O, d (algebraMap O B c) = 0

abbrev power_series_to_laurent {L : Type} [Field L] (φ : PowerSeries L) : LaurentSeries L := HahnSeries.ofPowerSeries ℤ L φ

def main_existence_statement_derivation_existence_localization : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (integral_operator_analytic x1 parameter_y_at_least_one : L)
    (h : (augmented_label integral_operator_analytic).toAffine.Nonsingular x1 parameter_y_at_least_one) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 parameter_y_at_least_one h) = N → valuation_conditions_derivation_existence_localization O integral_operator_analytic N →
      ∃ (hx : x1 ∈ O) (hy : parameter_y_at_least_one ∈ O),
        O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧
        IsUnit (2 * y_coord O x1 parameter_y_at_least_one hx hy) ∧
        (∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((point_recursion O x1 parameter_y_at_least_one hx hy i).1 - x_coord O x1 parameter_y_at_least_one hx hy)) ∧
        IsUnit (x_coord O x1 parameter_y_at_least_one hx hy * (x_coord O x1 parameter_y_at_least_one hx hy - 1)) ∧
        ((lift_to_O O x1 parameter_y_at_least_one hx hy (lambda_slope O x1 parameter_y_at_least_one hx hy) : O) : L) = integral_operator_analytic ∧
        ∀ (E : Type) [Field E] [DecidableEq E] (α : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy →+* E) (i : ℕ), 0 < i → i < N →
          ∃ (h1 : (augmented_label (α (lambda_slope O x1 parameter_y_at_least_one hx hy))).toAffine.Nonsingular (α (x_coord O x1 parameter_y_at_least_one hx hy))
              (α (y_coord O x1 parameter_y_at_least_one hx hy)))
            (hi : (augmented_label (α (lambda_slope O x1 parameter_y_at_least_one hx hy))).toAffine.Nonsingular (α (point_recursion O x1 parameter_y_at_least_one hx hy i).1)
              (α (point_recursion O x1 parameter_y_at_least_one hx hy i).2)),
            Point.some _ _ hi = i • Point.some _ _ h1

def derivation_existence_statement : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (integral_operator_analytic x1 parameter_y_at_least_one : L)
    (h : (augmented_label integral_operator_analytic).toAffine.Nonsingular x1 parameter_y_at_least_one) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 parameter_y_at_least_one h) = N → valuation_conditions_derivation_existence_localization O integral_operator_analytic N →
      ∀ (hx : x1 ∈ O) (hy : parameter_y_at_least_one ∈ O),
        ∃ d : Derivation ℤ (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy), derivation_vanishes_on_base_derivation_existence_localization (O := O) d ∧
          d (x_coord O x1 parameter_y_at_least_one hx hy) = 2 * y_coord O x1 parameter_y_at_least_one hx hy ∧
          d (y_coord O x1 parameter_y_at_least_one hx hy) = derivative_eval_2 O x1 parameter_y_at_least_one hx hy (x_coord O x1 parameter_y_at_least_one hx hy) ∧
          d (lambda_slope O x1 parameter_y_at_least_one hx hy) = 0 ∧
          (∀ i : ℕ, 0 < i → i < N →
            d (point_recursion O x1 parameter_y_at_least_one hx hy i).1 = 2 * (i : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) * (point_recursion O x1 parameter_y_at_least_one hx hy i).2 ∧
            d (point_recursion O x1 parameter_y_at_least_one hx hy i).2 = (i : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) * derivative_eval_2 O x1 parameter_y_at_least_one hx hy (point_recursion O x1 parameter_y_at_least_one hx hy i).1) ∧
          lift_to_O O x1 parameter_y_at_least_one hx hy (x_minus_base O x1 parameter_y_at_least_one hx hy N) = 0 ∧
          ((lift_to_O O x1 parameter_y_at_least_one hx hy (d (x_minus_base O x1 parameter_y_at_least_one hx hy N)) : O) : L) = -2 * (N : L) * parameter_y_at_least_one ∧
          IsUnit (lift_to_O O x1 parameter_y_at_least_one hx hy (d (x_minus_base O x1 parameter_y_at_least_one hx hy N)))

open Classical in
def derivation_uniqueness_and_power_series : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] [DecidableEq L] (integral_operator_analytic x1 parameter_y_at_least_one : L)
    (h : (augmented_label integral_operator_analytic).toAffine.Nonsingular x1 parameter_y_at_least_one) (N : ℕ) (O : ValuationSubring L),
    5 ≤ N → addOrderOf (Point.some x1 parameter_y_at_least_one h) = N → valuation_conditions_derivation_existence_localization O integral_operator_analytic N →
      ∀ (hx : x1 ∈ O) (hy : parameter_y_at_least_one ∈ O),
        (∃ derivative_extension_analytic : Derivation ℤ (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy), derivation_vanishes_on_base_derivation_existence_localization (O := O) derivative_extension_analytic ∧
          derivative_extension_analytic (lambda_slope O x1 parameter_y_at_least_one hx hy) = 1 ∧ derivative_extension_analytic (x_minus_base O x1 parameter_y_at_least_one hx hy N) = 0) ∧
        ∀ derivative_extension_analytic : Derivation ℤ (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy), derivation_vanishes_on_base_derivation_existence_localization (O := O) derivative_extension_analytic →
          derivative_extension_analytic (lambda_slope O x1 parameter_y_at_least_one hx hy) = 1 → derivative_extension_analytic (x_minus_base O x1 parameter_y_at_least_one hx hy N) = 0 →
            let Φ := elliptic_torsion_conjecture.G.taylor_series_of_derivation_height_bounds_and_derivations derivative_extension_analytic ((algebraMap O L).comp (lift_to_O O x1 parameter_y_at_least_one hx hy))
            Φ (x_minus_base O x1 parameter_y_at_least_one hx hy N) = 0 ∧
            Φ (lambda_slope O x1 parameter_y_at_least_one hx hy) = PowerSeries.C integral_operator_analytic + PowerSeries.X ∧
            ∃ hT : (augmented_label (power_series_to_laurent (Φ (lambda_slope O x1 parameter_y_at_least_one hx hy)))).toAffine.Nonsingular
                (power_series_to_laurent (Φ (x_coord O x1 parameter_y_at_least_one hx hy))) (power_series_to_laurent (Φ (y_coord O x1 parameter_y_at_least_one hx hy))),
              addOrderOf (Point.some _ _ hT) = N ∧
              (∀ i : Fin 5, power_series_to_laurent (Φ (construct_fin5_tuple O x1 parameter_y_at_least_one hx hy N i)) =
                tuple_l_a_P_Q_R (power_series_to_laurent (Φ (lambda_slope O x1 parameter_y_at_least_one hx hy))) (AddSubgroup.zmultiples (Point.some _ _ hT)) i) ∧
              ∀ i : Fin 5, Φ (construct_fin5_tuple O x1 parameter_y_at_least_one hx hy N i) = PowerSeries.mk fun j =>
                ((Nat.factorial j : ℚ)⁻¹) • MvPolynomial.aeval
                  (tuple_l_a_P_Q_R integral_operator_analytic (AddSubgroup.zmultiples (Point.some x1 parameter_y_at_least_one h))) ((⇑(D ℤ))^[j] (MvPolynomial.X i))

def inductive_hypothesis : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F]
    (w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) (N k : ℕ)
    (integral_operator_analytic x1 parameter_y_at_least_one l' h_measure_of_cell h_nonsingular : F) (h : (augmented_label integral_operator_analytic).toAffine.Nonsingular x1 parameter_y_at_least_one)
    (h' : (augmented_label l').toAffine.Nonsingular h_measure_of_cell h_nonsingular),
    5 ≤ N → addOrderOf (Point.some x1 parameter_y_at_least_one h) = N → addOrderOf (Point.some h_measure_of_cell h_nonsingular h') = N →
    Core.adic_abv_on_spectrum w (2 * (N : F)) = 1 → Core.adic_abv_on_spectrum w 3 = 1 → Core.adic_abv_on_spectrum w (k.factorial : F) = 1 →
    Core.adic_abv_on_spectrum w integral_operator_analytic = 1 → Core.adic_abv_on_spectrum w (1 - integral_operator_analytic) = 1 → Core.adic_abv_on_spectrum w l' = 1 → Core.adic_abv_on_spectrum w (1 - l') = 1 →
    Core.adic_abv_on_spectrum w (h_measure_of_cell - x1) < 1 → Core.adic_abv_on_spectrum w (h_nonsingular - parameter_y_at_least_one) < 1 → l' ≠ integral_operator_analytic →
      Core.graded_valuation_witt_vectors w (tuple_l_a_P_Q_R integral_operator_analytic (AddSubgroup.zmultiples (Point.some x1 parameter_y_at_least_one h)))
        (tuple_l_a_P_Q_R l' (AddSubgroup.zmultiples (Point.some h_measure_of_cell h_nonsingular h'))) k

def pade_approximation_main : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [DecidableEq F] (N M : ℕ) (integral_operator_analytic x1 parameter_y_at_least_one : F)
    (h : (augmented_label integral_operator_analytic).toAffine.Nonsingular x1 parameter_y_at_least_one),
    integral_operator_analytic ≠ 0 → integral_operator_analytic ≠ 1 → 5 ≤ N → addOrderOf (Point.some x1 parameter_y_at_least_one h) = N →
      Core.skew_product_data (tuple_l_a_P_Q_R integral_operator_analytic (AddSubgroup.zmultiples (Point.some x1 parameter_y_at_least_one h))) M → N ≤ 16 * M ^ 9

end

end elliptic_torsion_conjecture.L
