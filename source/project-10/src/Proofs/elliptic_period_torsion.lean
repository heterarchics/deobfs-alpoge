module
public import Proofs.l_function_height_bounds_2

@[expose] public section

namespace valuation_height_bounds_4

open scoped Classical in
def period_bound_with_property_Z (Z : (ℂ → ℂ) → Prop) (B : ℕ → ℝ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (Λ : PeriodPair) (M : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2)
    (w : ℤ) (σ : ℝ) (L : ℂ → ℂ), W.Δ ≠ 0 →
    (∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
      W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|) →
    Λ.g₂ = (W.c₄ : ℂ) / 12 → Λ.g₃ = (W.c₆ : ℂ) / 216 → 1 ≤ M →
    (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = (((W.baseChange ℚ).LFunction n : ℤ) : ℂ)) →
    (w = 1 ∨ w = -1) → (∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
      f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ) →
    σ < 1 → DifferentiableOn ℂ L {s : ℂ | σ < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) → Z L → L 1 ≠ 0 →
      ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ Λ.lattice ↔ ∃ n : ℤ, x = n * Ω) ∧ ∀ r : ℚ, L 1 = r * Ω →
        |(r.num : ℝ)| ≤ B (∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p)

open scoped Classical in
def torsion_injection_mod_p (N₁ : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ →
    N₁ ≤ ∏ q ∈ W.Δ.natAbs.primeFactors, q → p.Prime → 13 ≤ p →
      ∃ e : (Fin 2 → ZMod p) →+ ((W.baseChange ℚ).baseChange (AlgebraicClosure ℚ)).toAffine.Point,
        Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
        ∀ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod p),
          ∃ σ : AlgebraicClosure ℚ ≃+* AlgebraicClosure ℚ, ∀ v,
            WeierstrassCurve.Affine.Point.map (W' := W.baseChange ℚ) (S := ℚ)
              (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ).toRatAlgHom (e v) =
              e ((g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v)

def period_bound_conjecture : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → diophantine_approximation_height_bounds.abc_inequality ε K →
    period_bound_with_property_Z (fun _ => True)
      (fun N => 10 ^ 15 * (13 + Real.log N) ^ 4 * (N : ℝ) ^ (1 / 4 : ℝ) * height_bound_expression_valuation_height_bounds_5 ε K N) ∧
    ∀ n : ℕ, period_bound_with_property_Z (fun L => ∀ s : ℂ, 1 < s.re → L s ≠ 0) fun N => 10 ^ 15 *
      derivative_coefficient_formula_valuation_height_bounds_5 0 n * (13 + Real.log N) ^ 3 * (N : ℝ) ^ (1 / (n + 1) : ℝ) * height_bound_expression_valuation_height_bounds_5 ε K N

def torsion_injection_conjecture : Prop := ∀ K : ℕ, 1 ≤ K → diophantine_approximation_height_bounds.abc_inequality (1 / 500) K → torsion_injection_mod_p (3 ^ 350 * K ^ 7)

open scoped Classical in
def iterated_derivative_bound_valuation_height_bounds_5_2 (Z : (ℂ → ℂ) → Prop) (r : ℕ) (B : ℕ → ℝ) : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (Λ : PeriodPair) (M : ℕ) (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2)
    (w : ℤ) (σ : ℝ) (L : ℂ → ℂ) (Ω : ℝ), W.Δ ≠ 0 →
    (∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
      W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|) →
    Λ.g₂ = (W.c₄ : ℂ) / 12 → Λ.g₃ = (W.c₆ : ℂ) / 216 → 1 ≤ M →
    (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n = (((W.baseChange ℚ).LFunction n : ℤ) : ℂ)) →
    (w = 1 ∨ w = -1) → (∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
      f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ) →
    σ < 1 → DifferentiableOn ℂ L {s : ℂ | σ < s.re} →
    (∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) → Z L →
    ((∃ ω ∈ Λ.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) ∨
      Ω = 2 * ∫ x in {x : ℝ | 0 < 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆},
        (Real.sqrt (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆))⁻¹) →
      ‖iteratedDeriv r L 1‖ ≤
        B (∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) * Ω

open scoped Classical in
def canonical_height_lower_bound_valuation_height_bounds_5_3 (c : ℝ) (t : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℚ, W.Δ ≠ 0 →
    (∀ s : Finset W.toAffine.Point, (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ t) ∧
    ∀ h : W.toAffine.Point → ℝ, h 0 = 0 →
      (∀ x y hxy, h (.some x y hxy) = Real.log (max |((x.num : ℤ) : ℝ)| ((x.den : ℕ) : ℝ))) →
      ∀ P, ¬ IsOfFinAddOrder P →
        c ≤ Filter.limUnder Filter.atTop fun i : ℕ => h ((2 ^ i : ℕ) • P) / (4 : ℝ) ^ i

def discriminant_prime_divisibility (N₁ : ℕ) : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → N₁ ≤ ∏ q ∈ W.Δ.natAbs.primeFactors, q →
    ∃ l : ℕ, l.Prime ∧ 11 < l ∧ (l : ℤ) ∣ W.Δ ∧ ¬ (l : ℤ) ^ 7 ∣ W.Δ

def derivative_bound_conjecture_valuation_height_bounds_5_2 : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → diophantine_approximation_height_bounds.abc_inequality ε K → ∀ r : ℕ,
    iterated_derivative_bound_valuation_height_bounds_5_2 (fun _ => True) r (fun N => 10 ^ 6 * r.factorial * 4 ^ r * (13 + Real.log N) ^ (r + 1) *
      (N : ℝ) ^ (1 / 4 : ℝ) * height_bound_expression_valuation_height_bounds_5 ε K N) ∧
    ∀ n : ℕ, iterated_derivative_bound_valuation_height_bounds_5_2 (fun L => ∀ s : ℂ, 1 < s.re → L s ≠ 0) r fun N =>
      10 ^ 6 * derivative_coefficient_formula_valuation_height_bounds_5 r n * (N : ℝ) ^ (1 / (n + 1) : ℝ) * height_bound_expression_valuation_height_bounds_5 ε K N

def height_bound_implies_canonical_height_bound_valuation_height_bounds_5_2 : Prop :=
  ∀ (c : ℝ) (t : ℕ), 0 < c →
    (∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → no_high_power_divisibility A B → ∀ P : elliptic_curve_points_type A B, ¬ IsOfFinAddOrder P →
      c * log_height_bound_valuation_height_bounds_5_3 A B ≤ canonical_height_valuation_height_bounds_5_3 P) →
    (∀ A B : ℤ, elliptic_curve_discriminant A B ≠ 0 → ∀ s : Finset (elliptic_curve_points_type A B), (∀ P ∈ s, IsOfFinAddOrder P) →
      s.card ≤ t) → canonical_height_lower_bound_valuation_height_bounds_5_3 (c / 2) t

def prop_large_power_bound : Prop :=
  ∀ K : ℕ, 1 ≤ K → diophantine_approximation_height_bounds.abc_inequality (1 / 500) K → discriminant_prime_divisibility (3 ^ 350 * K ^ 7)

end valuation_height_bounds_4
