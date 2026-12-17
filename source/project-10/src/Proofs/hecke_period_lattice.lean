module
public import Proofs.faltings_height_weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable def hasse_count (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ :=
  p - Nat.card {z : ZMod p × ZMod p // (W.map (Int.castRingHom (ZMod p))).toAffine.Equation z.1 z.2}

def bad_reduction_indicator (W : WeierstrassCurve ℤ) (p : ℕ) : ℤ := if (p : ℤ) ∣ W.Δ then 0 else 1

def hecke_recurrence (W : WeierstrassCurve ℤ) (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 1 ∧ ∀ p n : ℕ, p.Prime →
    a (p * n) = hasse_count W p * a n - if p ∣ n then bad_reduction_indicator W p * p * a (n / p) else 0

def coeffs_match_qexpansion {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ)

noncomputable def formal_l_series (a : ℕ → ℤ) (q : ℂ) : ℂ := ∑' n : ℕ, (a n : ℂ) / n * q ^ n

noncomputable def period_function (a : ℕ → ℤ) (τ : ℍ) : ℂ := formal_l_series a (Function.Periodic.qParam 1 τ)

def period_lattice_condition_valuation_height_bounds_5 (Γ : Subgroup SL(2, ℤ)) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) : Prop :=
  ∀ γ ∈ Γ, ∀ τ : ℍ, c * (period_function a (γ • τ) - period_function a τ) ∈ L.lattice

noncomputable def period_orbit_count (Γ : Subgroup SL(2, ℤ)) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) : ℕ∞ :=
  ⨆ w : ℂ, {x : MulAction.orbitRel.Quotient Γ ℍ |
    ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * period_function a τ - w ∈ L.lattice}.encard

noncomputable def peterson_norm_squared {M : ℕ} (f : CuspForm (Gamma0 M) 2) : ℝ :=
  ∑ᶠ σ : SL(2, ℤ) ⧸ Gamma0 M, ∫ z in ((↑) : ℍ → ℂ) '' ModularGroup.fd,
    ‖((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ofComplex z)‖ ^ 2

def elliptic_cusp_form_setup (W : WeierstrassCurve ℤ) (L : PeriodPair) {M : ℕ} (f : CuspForm (Gamma0 M) 2) :
    Prop :=
  W.Δ ≠ 0 ∧ minimal_discriminant W ∧ period_pair_matches_invariants (W.map (Int.castRingHom ℂ)) L ∧ 1 ≤ M ∧
    coeffs_match_qexpansion f (W.baseChange ℚ).LFunction

def subconvexity_bound : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
    (f : CuspForm (Gamma0 M) 2), elliptic_cusp_form_setup W L f →
      ∃ c D : ℕ, 1 ≤ c ∧ period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) (W.baseChange ℚ).LFunction c L ∧
        period_orbit_count (Gamma0 M) (W.baseChange ℚ).LFunction c L = D ∧ (D : ℝ) ≤ C * (M : ℝ) ^ (2 + δ)

def main_implies_subconvexity_valuation_height_bounds_5_3 : Prop := abc_conjecture → subconvexity_bound

def logarithmic_coefficient_bound_valuation_height_bounds_5_3 : Prop :=
  ∃ C : ℝ, ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2)
    (a : ℕ → ℤ), W.Δ ≠ 0 → period_pair_matches_invariants (W.map (Int.castRingHom ℂ)) L → 1 ≤ M →
    hecke_recurrence W a → coeffs_match_qexpansion f a →
      ∃ c : ℕ, 1 ≤ c ∧ (c : ℝ) ≤ C * log (2 * M) ∧ period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) a c L

def period_lfunction_inequality_valuation_height_bounds_5_3 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → coeffs_match_qexpansion f a → period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) a c L →
      ∃ D : ℕ, period_orbit_count (Gamma0 M) a c L = D ∧
        D * period_lattice_covolume L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * peterson_norm_squared f

def period_lfunction_equality_valuation_height_bounds_5_3 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c D : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → coeffs_match_qexpansion f a → period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) a c L → period_orbit_count (Gamma0 M) a c L = D →
      D * period_lattice_covolume L = 4 * π ^ 2 * (c : ℝ) ^ 2 * peterson_norm_squared f

def divisor_bound_coefficients (a : ℕ → ℤ) : Prop := ∀ n : ℕ, |(a n : ℝ)| ≤ n.divisors.card * √n

def norm_subconvexity_bound_valuation_height_bounds_5_3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    coeffs_match_qexpansion f a → divisor_bound_coefficients a → peterson_norm_squared f ≤ C * (M : ℝ) ^ (1 + δ)

def hasse_bound_local : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (p : ℕ), p.Prime →
    (¬ (p : ℤ) ∣ W.Δ → hasse_count W p ^ 2 ≤ 4 * p) ∧
    ((p : ℤ) ∣ W.Δ → hasse_count W p ^ 2 = if (p : ℤ) ∣ W.c₄ then 0 else 1)

def local_root_bounds_and_continuity : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (a : ℕ → ℤ), hecke_recurrence W a → divisor_bound_coefficients a

def local_implies_global_coefficient : Prop := hasse_bound_local → local_root_bounds_and_continuity

def lfunction_is_hasse : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → minimal_discriminant W →
    hecke_recurrence W (W.baseChange ℚ).LFunction

def conductor_divides_level_valuation_height_bounds_5_3 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), W.Δ ≠ 0 →
    hecke_recurrence W a → coeffs_match_qexpansion f a → curve_radical_bound W ∣ M

def chain_implies_subconvexity : Prop :=
  lfunction_is_hasse → local_root_bounds_and_continuity → conductor_divides_level_valuation_height_bounds_5_3 → logarithmic_coefficient_bound_valuation_height_bounds_5_3 → period_lfunction_inequality_valuation_height_bounds_5_3 →
    norm_subconvexity_bound_valuation_height_bounds_5_3 → lattice_min_bound_by_height_valuation_height_bounds_5_2 → curve_height_bound_by_radical → subconvexity_bound

def cusp_form_analyticity : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M → coeffs_match_qexpansion f a →
    AnalyticOnNhd ℂ (formal_l_series a) (Metric.ball 0 1) ∧
    (∀ (σ : SL(2, ℤ)) (τ : ℍ), HasDerivAt (fun z : ℂ => period_function a (σ • ofComplex z))
      (2 * π * Complex.I * ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ) τ) ∧
    (∀ γ ∈ Gamma0 M, ∀ τ τ' : ℍ,
      period_function a (γ • τ) - period_function a τ = period_function a (γ • τ') - period_function a τ') ∧
    ∀ σ : SL(2, ℤ), ∃ l : ℂ, Filter.Tendsto (fun τ : ℍ => period_function a (σ • τ)) atImInfty (nhds l)

open scoped Classical in
noncomputable def elliptic_differential (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) : ℂ :=
  if z ∈ L.lattice then 0
  else -2 / (L.derivWeierstrassP z - W.a₁ * (L.weierstrassP z - W.b₂ / 12) - W.a₃)

def q_series_convergence_property_valuation_height_bounds_5_4 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (a : ℕ → ℤ), W.Δ ≠ 0 →
    period_pair_matches_invariants (W.map (Int.castRingHom ℂ)) L → hecke_recurrence W a →
      ∃ b : ℕ → ℤ, ∀ᶠ q in nhds (0 : ℂ),
        HasSum (fun n : ℕ => (b n : ℂ) * q ^ n) (elliptic_differential (W.map (Int.castRingHom ℂ)) L (formal_l_series a q))

def cusp_form_multiplier_property_valuation_height_bounds_5_3 : Prop :=
  ∀ (W : WeierstrassCurve ℤ) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    hecke_recurrence W a → coeffs_match_qexpansion f a → ∃ m : ℕ, 1 ≤ m ∧ m ≤ 60 ∧
      ∀ γ ∈ Gamma0 M, ∃ γ' ∈ Gamma1 M, ∀ τ : ℍ,
        m * (period_function a (γ • τ) - period_function a τ) = period_function a (γ' • τ) - period_function a τ

end valuation_height_bounds_4
