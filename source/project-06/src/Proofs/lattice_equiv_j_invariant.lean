module
public import Proofs.modular_invariant_axioms

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private noncomputable def lattice_equiv_of_scalar (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) : M.lattice ≃ L.lattice where
  toFun l := ⟨c * l, (h l).1 l.2⟩
  invFun l := ⟨c⁻¹ * l, (h _).2 (by rw [mul_inv_cancel_left₀ hc]; exact l.2)⟩
  left_inv l := Subtype.ext (by simp [hc])
  right_inv l := Subtype.ext (by simp [hc])

private lemma generator_scaling (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) (n : ℕ) :
    L.G n = (c ^ n)⁻¹ * M.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (lattice_equiv_of_scalar L M c hc h).tsum_eq, ← tsum_mul_left]
  congr 1 with l
  simp [lattice_equiv_of_scalar, mul_pow]
  ring

private lemma lattice_membership_via_tau (Λ : PeriodPair) (τ : ℍ) (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (hω : Λ.ω₂ ≠ 0) (x : ℂ) : x ∈ (period_pair_from_tau τ).lattice ↔ Λ.ω₂ * x ∈ Λ.lattice := by
  simp only [PeriodPair.mem_lattice, period_pair_from_tau, mul_one]
  constructor
  · rintro ⟨m, n, rfl⟩
    refine ⟨n, m, ?_⟩
    rw [hτ]
    field_simp
    ring
  · rintro ⟨m, n, e⟩
    refine ⟨n, m, mul_left_cancel₀ hω ?_⟩
    rw [← e, hτ]
    field_simp
    ring


theorem j_invariant_equality_for_weierstrass_curve (left_kernel_of_one_minus_eps : j_equals_analytic_j_valuation_height_bounds_5) (W : WeierstrassCurve ℂ) (hΔ : W.Δ ≠ 0)
    (Λ : PeriodPair) (hΛ : period_pair_matches_invariants W Λ) (τ : ℍ) (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    modular_j_invariant_ratio τ = j_invariant_variant W := by
  have hω : Λ.ω₂ ≠ 0 := by simpa using Λ.indep.ne_zero 1
  have h := lattice_membership_via_tau Λ τ hτ hω
  have h4 := generator_scaling Λ (period_pair_from_tau τ) Λ.ω₂ hω h 4
  have reduction_coordinate_height_dichotomy := generator_scaling Λ (period_pair_from_tau τ) Λ.ω₂ hω h 6
  obtain ⟨h2, h3⟩ := hΛ
  have h_c_sq_bound : W.c₄ = (Λ.ω₂ ^ 4)⁻¹ * eisenstein_g2_scaled τ := by
    have e : W.c₄ = 12 * Λ.g₂ := by rw [h2]; ring
    rw [e, PeriodPair.g₂, h4, eisenstein_g2_scaled, PeriodPair.g₂]
    ring
  have h_c6_eq : W.c₆ = (Λ.ω₂ ^ 6)⁻¹ * eisenstein_g3_scaled τ := by
    have e : W.c₆ = 216 * Λ.g₃ := by rw [h3]; ring
    rw [e, PeriodPair.g₃, reduction_coordinate_height_dichotomy, eisenstein_g3_scaled, PeriodPair.g₃]
    ring
  have hD : W.Δ = ((Λ.ω₂ ^ 4)⁻¹) ^ 3 * discriminant_j_invariant τ := by
    refine mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) ?_
    rw [W.c_relation, h_c_sq_bound, h_c6_eq, discriminant_j_invariant]
    field_simp
  have hk : ((Λ.ω₂ ^ 4)⁻¹) ^ 3 ≠ 0 := by simp [hω]
  rw [← left_kernel_of_one_minus_eps τ, j_invariant_ratio, j_invariant_variant, hD, h_c_sq_bound, mul_pow, mul_div_mul_left _ _ hk]

end valuation_height_bounds_3
