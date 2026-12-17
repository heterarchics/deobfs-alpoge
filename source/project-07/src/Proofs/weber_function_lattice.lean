module
public import Proofs.modular_invariant_axioms

@[expose] public section

namespace valuation_height_bounds_4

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

private lemma weierstrassP_lattice_scaling_valuation_height_bounds_5_2 (L M : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ x : ℂ, x ∈ M.lattice ↔ c * x ∈ L.lattice) (z : ℂ) :
    L.weierstrassP (c * z) = (c ^ 2)⁻¹ * M.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (lattice_equiv_of_scalar L M c hc h).tsum_eq,
    ← tsum_mul_left]
  congr 1 with l
  change 1 / (c * z - c * (l : ℂ)) ^ 2 - 1 / (c * (l : ℂ)) ^ 2 =
    (c ^ 2)⁻¹ * (1 / (z - (l : ℂ)) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv]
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

open Classical in
noncomputable def weber_function_value {K L : Type} [Field K] [Field L] [Algebra K L] (k : Fin 3) (p : ℕ)
    (W : WeierstrassCurve K) (P : (W.baseChange L).toAffine.Point) : L :=
  let x := P.xRep 0 + algebraMap K L W.b₂ / 12
  (power_of_twelve_p k p : L) * match k with
  | 0 => algebraMap K L W.c₄ * algebraMap K L W.c₆ * x / algebraMap K L W.Δ
  | 1 => algebraMap K L W.c₄ ^ 2 * x ^ 2 / algebraMap K L W.Δ
  | 2 => algebraMap K L W.c₆ * x ^ 3 / algebraMap K L W.Δ

open Classical in
theorem weber_function_analytic_identity {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, period_pair_matches_invariants (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (hΔ : W.Δ ≠ 0) (k : Fin 3) (v : Fin 2 → ZMod p) (boolean_component_weight : v ≠ 0) :
    ι (weber_function_value k p W (e v)) = power_of_twelve_p k p * scaled_weierstrass_triple k p v τ := by
  obtain ⟨Λ, ⟨h2, h3⟩, hτ', hx⟩ := hτ
  have hω : Λ.ω₂ ≠ 0 := by simpa using Λ.indep.ne_zero 1
  have h := lattice_membership_via_tau Λ τ hτ' hω
  have h4 := generator_scaling Λ (period_pair_from_tau τ) Λ.ω₂ hω h 4
  have reduction_coordinate_height_dichotomy := generator_scaling Λ (period_pair_from_tau τ) Λ.ω₂ hω h 6
  have h_c_sq_bound : ι (algebraMap K L W.c₄) = (Λ.ω₂ ^ 4)⁻¹ * eisenstein_g2_scaled τ := by
    have e : ι (algebraMap K L W.c₄) = 12 * Λ.g₂ := by
      rw [h2, WeierstrassCurve.map_c₄, RingHom.comp_apply]
      ring
    rw [e, PeriodPair.g₂, h4, eisenstein_g2_scaled, PeriodPair.g₂]
    ring
  have h_c6_eq : ι (algebraMap K L W.c₆) = (Λ.ω₂ ^ 6)⁻¹ * eisenstein_g3_scaled τ := by
    have e : ι (algebraMap K L W.c₆) = 216 * Λ.g₃ := by
      rw [h3, WeierstrassCurve.map_c₆, RingHom.comp_apply]
      ring
    rw [e, PeriodPair.g₃, reduction_coordinate_height_dichotomy, eisenstein_g3_scaled, PeriodPair.g₃]
    ring
  have hD : ι (algebraMap K L W.Δ) = ((Λ.ω₂ ^ 4)⁻¹) ^ 3 * discriminant_j_invariant τ := by
    have e : ι (algebraMap K L W.Δ) = (W.map (ι.comp (algebraMap K L))).Δ := by
      rw [WeierstrassCurve.map_Δ, RingHom.comp_apply]
    refine mul_left_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0) ?_
    rw [e, WeierstrassCurve.c_relation, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆,
      RingHom.comp_apply, RingHom.comp_apply, h_c_sq_bound, h_c6_eq, discriminant_j_invariant]
    field_simp
  have hX : ι ((e v).xRep 0) + ι (algebraMap K L W.b₂) / 12 = (Λ.ω₂ ^ 2)⁻¹ * weierstrass_p_at_lattice_point p v τ := by
    rw [hx v boolean_component_weight, sub_add_cancel, weierstrass_p_at_lattice_point, ← weierstrassP_lattice_scaling_valuation_height_bounds_5_2 Λ (period_pair_from_tau τ) Λ.ω₂ hω h]
    congr 1
    rw [lattice_point_from_zmod_pair, hτ', ← mul_div_assoc]
    congr 1
    field_simp
  have hk : ((Λ.ω₂ ^ 4)⁻¹) ^ 3 ≠ 0 := by simp [hω]
  fin_cases k
  all_goals
    simp only [weber_function_value, scaled_weierstrass_triple, map_mul, map_div₀, map_pow, map_natCast, map_add, map_ofNat,
      h_c_sq_bound, h_c6_eq, hD, hX]
    congr 1
  · rw [← mul_div_mul_left (eisenstein_g2_scaled τ * eisenstein_g3_scaled τ * weierstrass_p_at_lattice_point p v τ) (discriminant_j_invariant τ) hk]
    congr 1
    field_simp
  · rw [← mul_div_mul_left (eisenstein_g2_scaled τ ^ 2 * weierstrass_p_at_lattice_point p v τ ^ 2) (discriminant_j_invariant τ) hk]
    congr 1
    field_simp
  · rw [← mul_div_mul_left (eisenstein_g3_scaled τ * weierstrass_p_at_lattice_point p v τ ^ 3) (discriminant_j_invariant τ) hk]
    congr 1
    field_simp

end valuation_height_bounds_4
