module
public import Proofs.elliptic_invariants_lattice

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

noncomputable def scaled_lattice_point (p : ℕ) (Λ : PeriodPair) (v : Fin 2 → ZMod p) : ℂ :=
  (((v 0).val : ℂ) * Λ.ω₂ - ((v 1).val : ℂ) * Λ.ω₁) / p

private noncomputable def lattice_equiv_of_scaling_valuation_height_bounds_5_3 (L L' : PeriodPair) {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ a⁻¹ * z ∈ L.lattice) : L.lattice ≃ L'.lattice where
  toFun l := ⟨a * l, (h _).2 (by rw [inv_mul_cancel_left₀ ha]; exact l.2)⟩
  invFun l := ⟨a⁻¹ * l, (h _).1 l.2⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ ha _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ ha _)

private lemma eisenstein_series_scaling_valuation_height_bounds_5 {L L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ a⁻¹ * z ∈ L.lattice) (n : ℕ) :
    L'.G n = (a ^ n)⁻¹ * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (lattice_equiv_of_scaling_valuation_height_bounds_5_3 L L' ha h).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((a * l : ℂ) ^ n)⁻¹ = (a ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹
  rw [mul_pow, mul_inv]

private lemma weierstrass_p_scaling_valuation_height_bounds_5_2 {L L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ a⁻¹ * z ∈ L.lattice) (z : ℂ) :
    L'.weierstrassP (a * z) = (a ^ 2)⁻¹ * L.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (lattice_equiv_of_scaling_valuation_height_bounds_5_3 L L' ha h).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (a * z - a * l) ^ 2 - 1 / (a * l) ^ 2 = (a ^ 2)⁻¹ * (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv, mul_sub]

private lemma omega2_nonzero (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  intro h
  have := LinearIndependent.pair_iff.1 Λ.indep 0 1 (by simp [h])
  exact one_ne_zero this.2

private lemma lattice_membership_tau_valuation_height_bounds_5_3 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (z : ℂ) : z ∈ Λ.lattice ↔ Λ.ω₂⁻¹ * z ∈ (period_pair_from_tau τ).lattice := by
  have ha := omega2_nonzero Λ
  have hω : Λ.ω₁ = τ * Λ.ω₂ := by rw [hτ, div_mul_cancel₀ _ ha]
  simp only [PeriodPair.mem_lattice, period_pair_from_tau, mul_one]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, m, ?_⟩
    rw [hω]
    field_simp
    ring
  · rintro ⟨m, n, hmn⟩
    refine ⟨n, m, ?_⟩
    rw [hω, ← mul_inv_cancel_left₀ ha z, ← hmn]
    ring

private lemma g2_g3_scaling_by_omega2 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    Λ.g₂ = (Λ.ω₂ ^ 4)⁻¹ * (period_pair_from_tau τ).g₂ ∧ Λ.g₃ = (Λ.ω₂ ^ 6)⁻¹ * (period_pair_from_tau τ).g₃ := by
  have ha := omega2_nonzero Λ
  have h := lattice_membership_tau_valuation_height_bounds_5_3 hτ
  constructor
  · rw [PeriodPair.g₂, PeriodPair.g₂, eisenstein_series_scaling_valuation_height_bounds_5 ha h]
    ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, eisenstein_series_scaling_valuation_height_bounds_5 ha h]
    ring

private lemma ratio_invariant_under_scaling_valuation_height_bounds_5 {X Y X' Y' c : ℂ} (hc : c ≠ 0) (hX : X' = c * X)
    (hY : Y' = c * Y) : X / Y = X' / Y' := by
  rw [hX, hY, mul_div_mul_left _ _ hc]

theorem modular_function_formulas (p : ℕ) (Λ : PeriodPair) (τ : ℍ)
    (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (v : Fin 2 → ZMod p) :
    scaled_weierstrass_triple 0 p v τ = 12 * Λ.g₂ * (216 * Λ.g₃) * Λ.weierstrassP (scaled_lattice_point p Λ v) /
        (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) ∧
      scaled_weierstrass_triple 1 p v τ = (12 * Λ.g₂) ^ 2 * Λ.weierstrassP (scaled_lattice_point p Λ v) ^ 2 /
        (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) ∧
      scaled_weierstrass_triple 2 p v τ = 216 * Λ.g₃ * Λ.weierstrassP (scaled_lattice_point p Λ v) ^ 3 /
        (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) := by
  have ha := omega2_nonzero Λ
  have hc : (Λ.ω₂ ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ ha)
  obtain ⟨h₂, h₃⟩ := g2_g3_scaling_by_omega2 hτ
  have hx : Λ.weierstrassP (scaled_lattice_point p Λ v) = (Λ.ω₂ ^ 2)⁻¹ * weierstrass_p_at_lattice_point p v τ := by
    have hω : Λ.ω₁ = τ * Λ.ω₂ := by rw [hτ, div_mul_cancel₀ _ ha]
    have hP : scaled_lattice_point p Λ v = Λ.ω₂ * lattice_point_from_zmod_pair p v τ := by
      rw [scaled_lattice_point, lattice_point_from_zmod_pair, hω]
      ring
    rw [hP, weierstrass_p_scaling_valuation_height_bounds_5_2 ha (lattice_membership_tau_valuation_height_bounds_5_3 hτ)]
    rfl
  rw [h₂, h₃, hx]
  refine ⟨?_, ?_, ?_⟩ <;>
    refine ratio_invariant_under_scaling_valuation_height_bounds_5 hc ?_ ?_ <;>
    simp only [discriminant_j_invariant, eisenstein_g2_scaled, eisenstein_g3_scaled] <;>
    ring

theorem j_invariant_formula_valuation_height_bounds_5_2 (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (Λ : PeriodPair) (τ : ℍ)
    (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    modular_j_invariant_ratio τ = (12 * Λ.g₂) ^ 3 / (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728) := by
  have hc : (Λ.ω₂ ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (omega2_nonzero Λ))
  obtain ⟨h₂, h₃⟩ := g2_g3_scaling_by_omega2 hτ
  rw [← left_kernel_of_one_minus_eps τ, j_invariant_ratio, discriminant_j_invariant, eisenstein_g2_scaled, eisenstein_g3_scaled, h₂, h₃]
  refine ratio_invariant_under_scaling_valuation_height_bounds_5 hc ?_ ?_ <;> ring

end valuation_height_bounds_4
