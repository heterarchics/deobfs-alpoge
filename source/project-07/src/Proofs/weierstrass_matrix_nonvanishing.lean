module
public import Proofs.galois_torsion_weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma period_pair_second_period_nonzero_valuation_height_bounds_5_2 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private lemma matrix_diagonal_entry_nonzero_valuation_height_bounds_5 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ}
    (hX : perm_preserves_agreement_sets X τ₁ τ₂) : (X 0 0 : ℂ) - X 1 0 * τ₂ ≠ 0 := by
  intro h0
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h0
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h0
  simp only [Complex.sub_im, Complex.sub_re, Complex.mul_im, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, Complex.zero_im, Complex.zero_re, UpperHalfPlane.coe_im,
    UpperHalfPlane.coe_re] at hasFDeriv_im_of_hasDerivAt hasFDeriv_re_of_hasDerivAt
  have hc : (X 1 0 : ℝ) = 0 := by
    have : (X 1 0 : ℝ) * τ₂.im = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_right τ₂.im_pos.ne'
  have ha : (X 0 0 : ℝ) = 0 := by rw [hc] at hasFDeriv_re_of_hasDerivAt; linarith
  have hc' : X 1 0 = 0 := by exact_mod_cast hc
  have ha' : X 0 0 = 0 := by exact_mod_cast ha
  have det_bound_divisibility := hX.1
  rw [Matrix.det_fin_two, hc', ha'] at det_bound_divisibility
  simp at det_bound_divisibility
theorem no_matrix_relation_between_equivalent_curves {F : Type} [Field F] (W₁ W₂ : WeierstrassCurve F) (σ₀ : F →+* ℂ)
    (h : no_nontrivial_lattice_scaling W₁ W₂) (Λ₁ Λ₂ : PeriodPair) (h₁ : period_pair_matches_invariants (W₁.map σ₀) Λ₁)
    (h₂ : period_pair_matches_invariants (W₂.map σ₀) Λ₂) (τ₁ τ₂ : ℍ) (hτ₁ : (τ₁ : ℂ) = Λ₁.ω₁ / Λ₁.ω₂)
    (hτ₂ : (τ₂ : ℂ) = Λ₂.ω₁ / Λ₂.ω₂) (X : Matrix (Fin 2) (Fin 2) ℤ) : ¬ perm_preserves_agreement_sets X τ₁ τ₂ := by
  intro hX
  have hω₁ : Λ₁.ω₂ ≠ 0 := period_pair_second_period_nonzero_valuation_height_bounds_5_2 Λ₁
  have hω₂ : Λ₂.ω₂ ≠ 0 := period_pair_second_period_nonzero_valuation_height_bounds_5_2 Λ₂
  have hμ := matrix_diagonal_entry_nonzero_valuation_height_bounds_5 hX
  obtain ⟨-, hc⟩ := hX
  have e₁ : Λ₁.ω₁ = τ₁ * Λ₁.ω₂ := by rw [hτ₁, div_mul_cancel₀ _ hω₁]
  have e₂ : Λ₂.ω₁ = τ₂ * Λ₂.ω₂ := by rw [hτ₂, div_mul_cancel₀ _ hω₂]
  refine div_ne_zero (mul_ne_zero hμ hω₂) hω₁ (h σ₀ Λ₁ Λ₂ h₁ h₂ _ fun ω hω => ?_)
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
  refine PeriodPair.mem_lattice.mpr ⟨m * X 1 1 - n * X 1 0, n * X 0 0 - m * X 0 1, ?_⟩
  have key : ((X 0 0 : ℂ) - X 1 0 * τ₂) * Λ₂.ω₂ / Λ₁.ω₂ * (m * Λ₁.ω₁ + n * Λ₁.ω₂) =
      ((X 0 0 : ℂ) - X 1 0 * τ₂) * Λ₂.ω₂ * (m * τ₁ + n) := by
    rw [e₁]
    field_simp
  rw [key, e₂]
  push_cast
  linear_combination (-(Λ₂.ω₂ * m)) * hc

theorem R_function_nonvanishing {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : pseudodifferential_structure t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₁ τ₂ : ℍ)
    (h : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, ¬ perm_preserves_agreement_sets X τ₁ τ₂) : R ψ τ₁ τ₂ ≠ 0 := by
  exact hR.ne_zero ψ τ₁ τ₂ hψ fun X hX _ => absurd hX (h X)

end valuation_height_bounds_4
