module
public import Proofs.hecke_period_lattice

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds PowerSeries WeierstrassCurve

section truncated_witt_vector_type

variable {A : Type} [CommRing A]

def formal_group_curve_eq (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) : Prop :=
  constantCoeff P.1 = 0 ∧ constantCoeff P.2 = 0 ∧
    P.2 = P.1 ^ 3 + C W.a₁ * P.1 * P.2 + C W.a₂ * P.1 ^ 2 * P.2 + C W.a₃ * P.2 ^ 2 +
      C W.a₄ * P.1 * P.2 ^ 2 + C W.a₆ * P.2 ^ 3

noncomputable def formal_group_derivative_factor (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) : A⟦X⟧ :=
  1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - 2 * C W.a₃ * P.2 - 2 * C W.a₄ * P.1 * P.2 - 3 * C W.a₆ * P.2 ^ 2

def formal_group_derivative_condition (W : WeierstrassCurve A) (P : A⟦X⟧ × A⟦X⟧) (φ : A⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ PowerSeries.derivative φ * formal_group_derivative_factor W P = PowerSeries.derivative P.1

def formal_group_addition_condition (W : WeierstrassCurve A) (P Q S : A⟦X⟧ × A⟦X⟧) : Prop :=
  ∃ l n : A⟦X⟧, constantCoeff l = 0 ∧ P.2 = l * P.1 + n ∧ Q.2 = l * Q.1 + n ∧ S.2 = l * S.1 + n ∧
    C W.a₁ * l + C W.a₂ * n + C W.a₃ * l ^ 2 + 2 * C W.a₄ * l * n + 3 * C W.a₆ * l ^ 2 * n =
      -(1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 + Q.1 + S.1) ∧
    C W.a₁ * n + 2 * C W.a₃ * l * n + C W.a₄ * n ^ 2 + 3 * C W.a₆ * l * n ^ 2 - l =
      (1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 * Q.1 + P.1 * S.1 + Q.1 * S.1) ∧
    C W.a₃ * n ^ 2 + C W.a₆ * n ^ 3 - n =
      -(1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3) * (P.1 * Q.1 * S.1)

end truncated_witt_vector_type

def formal_group_existence_uniqueness : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (t : A⟦X⟧), constantCoeff t = 0 →
    ∃! w : A⟦X⟧, formal_group_curve_eq W (t, w)

def existence_of_third_point : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (P Q : A⟦X⟧ × A⟦X⟧), formal_group_curve_eq W P →
    formal_group_curve_eq W Q → ∃ S, formal_group_curve_eq W S ∧ formal_group_addition_condition W P Q S

def formal_series_sum_negation : Prop :=
  ∀ (A : Type) [CommRing A] (W : WeierstrassCurve A) (P Q S : A⟦X⟧ × A⟦X⟧) (φ ψ : A⟦X⟧),
    formal_group_curve_eq W P → formal_group_curve_eq W Q → formal_group_curve_eq W S → formal_group_addition_condition W P Q S →
    formal_group_derivative_condition W P φ → formal_group_derivative_condition W Q ψ → formal_group_derivative_condition W S (-φ - ψ)

def coefficient_agreement_iff : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (W : WeierstrassCurve K),
    (∀ P, formal_group_curve_eq W P → ∃! φ, formal_group_derivative_condition W P φ) ∧
    ∀ P Q φ ψ, formal_group_curve_eq W P → formal_group_curve_eq W Q → formal_group_derivative_condition W P φ → formal_group_derivative_condition W Q ψ →
      ∀ n : ℕ, ((∀ j < n, coeff j P.1 = coeff j Q.1) ↔ ∀ j < n, coeff j φ = coeff j ψ) ∧
        ((∀ j < n, coeff j P.1 = coeff j Q.1) → coeff n P.1 - coeff n Q.1 = coeff n φ - coeff n ψ)

def base_change_polar_condition {k K : Type} [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k)
    (ι : k⟦X⟧ →ₐ[k] K) (P : k⟦X⟧ × k⟦X⟧) (Q : (W.baseChange K).toAffine.Point) : Prop :=
  (P.1 = 0 ∧ Q = 0) ∨ ∃ x y h, Q = .some x y h ∧ x * ι P.2 = ι P.1 ∧ y * ι P.2 = -1

def transcendental_polar_existence : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K),
    Function.Injective ι → ∀ P, formal_group_curve_eq W P → (∃! Q, base_change_polar_condition W ι P Q) ∧
      ∀ x y h, base_change_polar_condition W ι P (.some x y h) → Transcendental k x

open scoped Classical in
def polar_sum_zero : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K),
    Function.Injective ι → ∀ P Q S P' Q' S', formal_group_curve_eq W P → formal_group_curve_eq W Q →
      formal_group_curve_eq W S → formal_group_addition_condition W P Q S → base_change_polar_condition W ι P P' → base_change_polar_condition W ι Q Q' →
      base_change_polar_condition W ι S S' → P' + Q' + S' = 0

def coprime_rational_representation {k K : Type} [Field k] [Field K] [Algebra k K] {W : WeierstrassCurve k} (ξ : K)
    (Q : (W.baseChange K).toAffine.Point) (N D : Polynomial k) : Prop :=
  IsCoprime N D ∧ Q.xRep 0 * Polynomial.aeval ξ D = Q.xRep 1 * Polynomial.aeval ξ N

open scoped Classical in
def degree_bound_sum_difference_valuation_height_bounds_5_2 : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (W : WeierstrassCurve k), W.Δ ≠ 0 → ∀ ξ : K,
    Transcendental k ξ → ∀ (Q R : (W.baseChange K).toAffine.Point) (N D : Fin 4 → Polynomial k),
      coprime_rational_representation ξ Q (N 0) (D 0) → coprime_rational_representation ξ R (N 1) (D 1) → coprime_rational_representation ξ (Q + R) (N 2) (D 2) →
      coprime_rational_representation ξ (Q - R) (N 3) (D 3) →
        max (N 2).natDegree (D 2).natDegree + max (N 3).natDegree (D 3).natDegree =
          2 * max (N 0).natDegree (D 0).natDegree + 2 * max (N 1).natDegree (D 1).natDegree

def multiplicative_degree_identity : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (ξ η u v : K) (N D N₁ D₁ N₂ D₂ : Polynomial k),
    Transcendental k ξ → IsCoprime N D → IsCoprime N₁ D₁ → IsCoprime N₂ D₂ → (u ≠ 0 ∨ v ≠ 0) →
    η * Polynomial.aeval ξ D = Polynomial.aeval ξ N →
    u * Polynomial.aeval η D₁ = v * Polynomial.aeval η N₁ →
    u * Polynomial.aeval ξ D₂ = v * Polynomial.aeval ξ N₂ →
      max N₂.natDegree D₂.natDegree = max N₁.natDegree D₁.natDegree * max N.natDegree D.natDegree

open scoped Classical in
noncomputable def frobenius_linear_combination {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
    (W : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (P : (W.baseChange K).toAffine.Point) : (W.baseChange K).toAffine.Point :=
  i • P + j • Affine.Point.map (W' := W) φ P +
    l • Affine.Point.map (W' := W) φ (Affine.Point.map (W' := W) φ P)

def uniform_rational_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve (ZMod p)), W.Δ ≠ 0 → ∀ i j l : ℤ,
    ∃ N D : Polynomial (ZMod p), ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K),
      (∀ z, φ z = z ^ p) → ∀ x y h, Transcendental (ZMod p) x →
        coprime_rational_representation x (frobenius_linear_combination W φ i j l (.some x y h)) N D

def trace_formula_mod_p : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ W.Δ →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K),
      (∀ z, φ z = z ^ p) → ∀ s : ℤˣ,
        (Nat.card {T // frobenius_linear_combination (W.map (Int.castRingHom (ZMod p))) φ s 1 0 T = 0} : ℤ) =
          p + 1 + s * hasse_count W p

def hasse_bound_and_algebraicity : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ W.Δ → hasse_count W p ^ 2 ≤ 4 * p ∧
    ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K), (∀ z, φ z = z ^ p) →
      ∀ x y h, Transcendental (ZMod p) x → IsAlgebraic (ZMod p)
        ((frobenius_linear_combination (W.map (Int.castRingHom (ZMod p))) φ p (-hasse_count W p) 1
          (.some x y h)).xRep 0)

def main_theorem_implication_chain_valuation_height_bounds_5_4 : Prop :=
  degree_bound_sum_difference_valuation_height_bounds_5_2 → multiplicative_degree_identity → uniform_rational_bound → trace_formula_mod_p → hasse_bound_and_algebraicity

def bad_reduction_case : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ W.Δ →
    (hasse_count W p ^ 2 = if (p : ℤ) ∣ W.c₄ then 0 else 1) ∧
    ∀ (K : Type) [Field K] [Algebra (ZMod p) K] (φ : K →ₐ[ZMod p] K), (∀ z, φ z = z ^ p) → ∀ P,
      frobenius_linear_combination (W.map (Int.castRingHom (ZMod p))) φ p (-hasse_count W p) 0 P = 0

def hasse_full_implication : Prop := hasse_bound_and_algebraicity → bad_reduction_case → hasse_bound_local

def formal_group_exponential_over_Q (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧) : Prop :=
  formal_group_curve_eq W P ∧ formal_group_derivative_condition (W.map (Int.castRingHom ℚ))
    (P.1.map (Int.castRingHom ℚ), P.2.map (Int.castRingHom ℚ)) φ

def p_integrality_condition (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧) : Prop :=
  ∀ p n : ℕ, p.Prime → ¬ p ∣ ((p * coeff n φ - (if p ∣ n then hasse_count W p * coeff (n / p) φ else 0) +
    (if p ^ 2 ∣ n then bad_reduction_indicator W p * coeff (n / p ^ 2) φ else 0)) / p : ℚ).den

def coefficient_divisibility_prop : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧) (p : ℕ), p.Prime → formal_group_exponential_over_Q W P φ →
    (∀ n, (p : ℤ) ∣ coeff n P.1) → ∀ n, ¬ p ∣ (coeff n φ / p : ℚ).den

def coefficient_divisibility_implication : Prop := formal_group_existence_uniqueness → coefficient_divisibility_prop

def exponential_implies_integrality_valuation_height_bounds_5_3 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (P : ℤ⟦X⟧ × ℤ⟦X⟧) (φ : ℚ⟦X⟧), formal_group_exponential_over_Q W P φ → p_integrality_condition W φ

def main_chain_of_implications_valuation_height_bounds_5 : Prop :=
  existence_of_third_point → formal_series_sum_negation → transcendental_polar_existence → polar_sum_zero → hasse_bound_and_algebraicity → bad_reduction_case →
    coefficient_divisibility_prop → exponential_implies_integrality_valuation_height_bounds_5_3

def existence_of_formal_exponential_valuation_height_bounds_5_4 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (φ : ℚ⟦X⟧), constantCoeff φ = 0 → p_integrality_condition W φ →
    ∃ P, formal_group_exponential_over_Q W P φ

def existence_implication_chain : Prop := formal_group_existence_uniqueness → coefficient_agreement_iff → exponential_implies_integrality_valuation_height_bounds_5_3 → existence_of_formal_exponential_valuation_height_bounds_5_4

def log_series_integrality : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ), hecke_recurrence W a →
    p_integrality_condition W (PowerSeries.mk fun n => (a n : ℚ) / n)

def complex_analytic_exponential : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (L : PeriodPair), period_pair_matches_invariants W L → ∀ (φ : ℂ⟦X⟧) (g : ℂ → ℂ),
    constantCoeff φ = 0 → (∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ => coeff n φ * q ^ n) (g q)) →
      ∃ P, formal_group_curve_eq W P ∧ formal_group_derivative_condition W P φ ∧
        ∀ᶠ q in nhds (0 : ℂ), HasSum (fun n : ℕ => coeff n P.2 * q ^ n) (elliptic_differential W L (g q))

def main_theorem_implication_chain_valuation_height_bounds_5_5 : Prop :=
  existence_of_formal_exponential_valuation_height_bounds_5_4 → log_series_integrality → complex_analytic_exponential → coefficient_agreement_iff → formal_group_existence_uniqueness →
    local_root_bounds_and_continuity → q_series_convergence_property_valuation_height_bounds_5_4

end valuation_height_bounds_4
