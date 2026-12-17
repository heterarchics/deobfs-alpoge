module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

noncomputable section

namespace bounded_height_framework.graded_localization_algebra

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

variable (B) in
def p_adic_lift_bound (y : ι → K) (c : ι) : Subalgebra B K := Algebra.adjoin B (Set.range fun a => y a / y c)

variable (B) in
def span_power (y : ι → K) (m : ℕ) : Submodule B K := Submodule.span B (Set.range y) ^ m

variable (B) in
def algebraically_independent_graded_localization_algebra (y : ι → K) : Prop :=
  ∀ G : MvPolynomial ι B, aeval y G = 0 → ∀ m, aeval y (homogeneousComponent m G) = 0

variable (B) in
def ideal_divisibility_condition (y : ι → K) (I : Ideal B) (m : ℕ) : Prop :=
  ∀ b ∈ span_power B y m, (∀ c, b / y c ^ m ∈ I • (p_adic_lift_bound B y c).toSubmodule) → b ∈ I • span_power B y m

variable (B) in
def approximation_property_graded_localization_algebra (y : ι → K) (I : Ideal B) (m : ℕ) : Prop :=
  ∀ t : ι → K, (∀ c, t c ∈ p_adic_lift_bound B y c) →
    (∀ c c', t c - (y c' / y c) ^ m * t c' ∈ I • (p_adic_lift_bound B y c ⊔ p_adic_lift_bound B y c').toSubmodule) →
      ∃ b ∈ span_power B y m, ∀ c, b / y c ^ m - t c ∈ I • (p_adic_lift_bound B y c).toSubmodule

variable (B ν g) in
structure structure_data_graded_localization_algebra (y : ι → K) where
  deriv : Fin g → Derivation B K K
  grading_map : ν → Fin g → K
  volume : K
  minor : (Fin g → ν) → B
  minor_determinant_eq : ∀ E, algebraMap B K (minor E) = volume * (Matrix.of fun i j => grading_map (E i) j).det
  h_span_eq_top : Ideal.span (Set.range minor) = ⊤
  wronskian : ∀ a b, (fun j => y b * deriv j (y a) - y a * deriv j (y b)) ∈
    Submodule.span B {v | ∃ w ∈ span_power B y 2, ∃ e, v = w • grading_map e}
  gradient : ∀ c e, y c ^ 4 • grading_map e ∈
    Submodule.span B {v | ∃ w ∈ span_power B y 2, ∃ a b, v = w • fun j => y b * deriv j (y a) - y a * deriv j (y b)}

namespace structure_data_graded_localization_algebra

variable {y : ι → K} (P : structure_data_graded_localization_algebra B ν g y)

def coefficient_def (E : Fin g → ν) (i j : Fin g) : K :=
  P.volume * ((Matrix.of fun i j => P.grading_map (E i) j).updateRow i (Pi.single j 1)).det

def field (E : Fin g → ν) (i : Fin g) : Derivation B K K := ∑ j, P.coefficient_def E i j • P.deriv j

def det_ratio_def (c : ι) (I : Fin g → ι) : K := P.volume * (Matrix.of fun i j => P.deriv j (y (I i) / y c)).det

def kaehler_condition (c : ι) : Prop :=
  ∀ (m : ℕ) (u v : Fin m → p_adic_lift_bound B y c), (∀ j, ∑ i, (u i : K) * P.deriv j (v i) = 0) →
    ∑ i, u i • KaehlerDifferential.D B (p_adic_lift_bound B y c) (v i) = 0

end structure_data_graded_localization_algebra

end bounded_height_framework.graded_localization_algebra
