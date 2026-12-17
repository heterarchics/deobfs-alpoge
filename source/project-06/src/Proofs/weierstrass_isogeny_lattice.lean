module
public import Proofs.prime_height_bound_curve

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups ModularForm Manifold Classical

def weierstrass_curves_isogenous_at_prime {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e₁ e₂, full_p_torsion_embedding W₁ p e₁ ∧ full_p_torsion_embedding W₂ p e₂ ∧
    ∀ σ a b, galois_action_on_weierstrass_points W₁ σ (e₁ a) = e₁ b → galois_action_on_weierstrass_points W₂ σ (e₂ a) = e₂ b

def weierstrass_curves_isogenous {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) : Prop :=
  ∃ (φ : weierstrass_points_algebraic_closure W₁ →+ weierstrass_points_algebraic_closure W₂) (f g : Polynomial F), Finite φ.ker ∧
    (∀ σ P, φ (galois_action_on_weierstrass_points W₁ σ P) = galois_action_on_weierstrass_points W₂ σ (φ P)) ∧ ∀ P, φ P ≠ 0 →
      Polynomial.aeval (P.xRep 0) g ≠ 0 ∧
        (φ P).xRep 0 * Polynomial.aeval (P.xRep 0) g = Polynomial.aeval (P.xRep 0) f

def weierstrass_curves_analytically_isogenous {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) : Prop :=
  ∃ (σ : F →+* ℂ) (L₁ L₂ : PeriodPair) (α : F), period_pair_matches_invariants (W₁.map σ) L₁ ∧
    period_pair_matches_invariants (W₂.map σ) L₂ ∧ α ≠ 0 ∧ ∀ ω ∈ L₁.lattice, σ α * ω ∈ L₂.lattice

def analytic_to_algebraic_isogeny_conjecture_valuation_height_bounds_5_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    weierstrass_curves_analytically_isogenous W₁ W₂ → weierstrass_curves_isogenous W₁ W₂

def no_nontrivial_lattice_scaling {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L₁ L₂ : PeriodPair), period_pair_matches_invariants (W₁.map σ) L₁ → period_pair_matches_invariants (W₂.map σ) L₂ →
    ∀ α : ℂ, (∀ ω ∈ L₁.lattice, α * ω ∈ L₂.lattice) → α = 0

def isogeny_degree_bound (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    p.Prime → no_nontrivial_lattice_scaling W₁ W₂ → weierstrass_curves_isogenous_at_prime W₁ W₂ p →
      (p : ℝ) ≤ c * (finrank ℚ F + ht (j_invariant_variant W₁) + ht (j_invariant_variant W₂)) ^ γ

def has_complex_multiplication {F : Type} [Field F] (W : WeierstrassCurve F) (σ : F →+* ℂ) : Prop :=
  ∀ L : PeriodPair, period_pair_matches_invariants (W.map σ) L → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def height_bound_condition_valuation_height_bounds_5 (F : Type) [Field F] [NumberField F] (κ c : ℝ) : Prop :=
  ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ κ * normalized_varying_places_height x + c

noncomputable def cm_effective_bound (d : ℕ) (D κ c : ℝ) : ℝ :=
  (10 ^ 50 * d ^ 6 * 2 ^ d * D * ((1 + c) / (1 - 5 * κ / 6)) ^ 2) ^ (640 * d)

def cm_prime_isogeny_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → height_bound_condition_valuation_height_bounds_5 F κ c →
    ∀ (W : WeierstrassCurve F) (σ : F →+* ℂ) (p : ℕ), W.Δ ≠ 0 → has_complex_multiplication W σ → p.Prime →
      cm_effective_bound (finrank ℚ F) |(NumberField.discr F : ℝ)| κ c < p → galois_equivariant_torsion_embedding W p

def cm_isogeny_class_condition : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → height_bound_condition_valuation_height_bounds_5 F κ c →
    ∀ (W₁ W₂ : WeierstrassCurve F) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → p.Prime →
      cm_effective_bound (finrank ℚ F) |(NumberField.discr F : ℝ)| κ c < p → weierstrass_curves_isogenous_at_prime W₁ W₂ p → weierstrass_curves_isogenous W₁ W₂

noncomputable def non_cm_effective_bound (d : ℕ) (D h : ℝ) : ℝ :=
  (10 ^ 12 * d ^ 7 * 2 ^ d * 144 ^ (2 * d) * D ^ 8 * (h + 1) ^ 2) ^ (4 * d)

def non_cm_prime_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) (p : ℕ), W.Δ ≠ 0 →
    has_complex_multiplication W σ → p.Prime → ¬ galois_equivariant_torsion_embedding W p → (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * finrank ℚ F *
      non_cm_effective_bound (finrank ℚ F) |(NumberField.discr F : ℝ)| (ht (j_invariant_variant W)) * (ht (j_invariant_variant W) + log p ^ 3)

def weierstrass_point_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p : ℕ) (h : ℝ), W₁.Δ ≠ 0 →
    W₂.Δ ≠ 0 → no_nontrivial_lattice_scaling W₁ W₂ → p.Prime → weierstrass_curves_isogenous_at_prime W₁ W₂ p → h = ht (j_invariant_variant W₁) + ht (j_invariant_variant W₂) →
      (p : ℝ) ^ (1 / 4 : ℝ) ≤ 10 ^ 40 * finrank ℚ F *
        non_cm_effective_bound (finrank ℚ F) |(NumberField.discr F : ℝ)| h * (h + log p ^ 3)

noncomputable def modular_j_invariant_ratio (τ : ℍ) : ℂ := ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ

def perm_preserves_agreement_sets (X : Matrix (Fin 2) (Fin 2) ℤ) (τ₁ τ₂ : ℍ) : Prop :=
  0 < X.det ∧ (X 0 0 : ℂ) * τ₁ + X 0 1 = (X 1 0 * τ₁ + X 1 1) * τ₂

def vanishing_order_at_point_valuation_height_bounds_5 (f : ℍ → ℍ → ℂ) (τ₁ τ₂ : ℍ) (μ : ℕ) : Prop :=
  ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ρ : ℝ), ρ < δ → dist z₁ τ₁ ≤ ρ → dist z₂ τ₂ ≤ ρ →
    ‖f z₁ z₂‖ ≤ C * ρ ^ μ

variable {p : ℕ} [Fact p.Prime]

def adjugate_trace_or_scalar (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (X : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  (X.map ((↑) : ℤ → ZMod p) * ψ.adjugate).trace = 0 ∨ ∃ k : ZMod p, X.map ((↑) : ℤ → ZMod p) = k • ψ

def bounded_matrix_condition_valuation_height_bounds_5 (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (X : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  X.map ((↑) : ℤ → ZMod p) ≠ 0 ∧ 0 < X.det ∧
    ((X.map ((↑) : ℤ → ZMod p) * ψ.adjugate).trace = 0 ∧ X.det ^ 2 ≤ p ∨
    (∃ k : ZMod p, X.map ((↑) : ℤ → ZMod p) = k • ψ) ∧ X.det ^ 2 ≤ p ^ 3)

def qparam_expansion_property (p A : ℕ) (f : ℍ → ℂ) (φ : ℕ → ℂ) : Prop :=
  MDiff f ∧ ∀ τ : ℍ, HasSum (fun n => φ n * Function.Periodic.qParam p τ ^ n)
    (Function.Periodic.qParam p τ ^ A * f τ)

structure pseudodifferential_structure (t : ZMod p) (N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → teichmuller_ring p) (n : ℕ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → teichmuller_ring p)
    (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * N
  expansion : ∀ i, qparam_expansion_property p A (b i) fun k => β i k
  equiv_index : ∀ (g : SL(2, ℤ)) i, ∃ i', ∀ τ, b i (g • τ) = b i' τ
  level : ∀ (g : SL(2, ℤ)) i, g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ τ, b i (g • τ) = b i τ
  tensor : ∀ ψ τ₁ τ₂, ψ.det = t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂
  twist : ∀ σ : teichmuller_ring p ≃+* teichmuller_ring p, ∃ u : Equiv.Perm (Fin r),
    (∀ i k, σ (β i k) = β (u i) k) ∧ ∀ ψ, ψ.det = t → ∃ ψ', ψ'.det = t ∧ ∀ τ₁ τ₂,
      n * R ψ' τ₁ τ₂ = ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂
  isometry_equivariance_of_bilinear_form : ∀ ψ (g₁ g₂ : SL(2, ℤ)) τ₁ τ₂, ψ.det = t →
    R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
      R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂
  construct_lattice_data : ∀ ψ (s : Finset (ℕ × ZMod p × ℕ)), ψ.det = t →
    (∀ z ∈ s, bounded_matrix_condition_valuation_height_bounds_5 ψ !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)]) →
    ∃ (ζ : teichmuller_ring p) (G : MvPowerSeries (Fin 2) (teichmuller_ring p)),
      (ζ : ℂ) = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ e : Fin 2 →₀ ℕ,
        ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * ∏ z ∈ s,
          (MvPowerSeries.X 1 ^ z.2.2 - MvPowerSeries.C (ζ ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^ N)
  order : ∀ ψ (τ₁ τ₂ : ℍ) (s : Finset (Matrix (Fin 2) (Fin 2) ℤ)), ψ.det = t →
    (∀ X ∈ s, bounded_matrix_condition_valuation_height_bounds_5 ψ X ∧ perm_preserves_agreement_sets X τ₁ τ₂ ∧ -X ∉ s) → ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ρ : ℝ), ρ < δ →
      dist z₁ τ₁ ≤ ρ → dist z₂ τ₂ ≤ ρ → ‖R ψ z₁ z₂‖ ≤ C * ρ ^ (N * s.card)
  ne_zero : ∀ ψ τ₁ τ₂, ψ.det = t → (∀ X, perm_preserves_agreement_sets X τ₁ τ₂ → adjugate_trace_or_scalar ψ X →
    ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1) → R ψ τ₁ τ₂ ≠ 0
  size : ∀ ψ τ₁ τ₂, ψ.det = t → log ‖R ψ τ₁ τ₂‖ ≤
    10 ^ 30 * N * (log⁺ ‖modular_j_invariant_ratio τ₁‖ + log⁺ ‖modular_j_invariant_ratio τ₂‖ + log p ^ 3)

def poincare_system_exists : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p), 37 ≤ p → t ≠ 0 → ∃ N A r b β n m R, pseudodifferential_structure t N A r b β n m R

end valuation_height_bounds_3
