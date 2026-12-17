module
public import Proofs.galois_torsion_weierstrass
public import Proofs.elliptic_invariants_lattice

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma period_pair_omega2_nonzero_valuation_height_bounds_5_3 (Λ : PeriodPair) : Λ.ω₂ ≠ 0 := by
  simpa using Λ.indep.ne_zero 1

private lemma lattice_membership_via_tau {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) {z : ℂ} :
    z ∈ (period_pair_from_tau τ).lattice ↔ Λ.ω₂ * z ∈ Λ.lattice := by
  have hc := period_pair_omega2_nonzero_valuation_height_bounds_5_3 Λ
  simp only [PeriodPair.mem_lattice, period_pair_from_tau, hτ]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, by field_simp; ring⟩
  · rintro ⟨m, n, h⟩
    refine ⟨n, m, mul_left_cancel₀ hc ?_⟩
    rw [← h]
    field_simp
    ring

private noncomputable def lattice_equiv_via_tau {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) :
    Λ.lattice ≃ (period_pair_from_tau τ).lattice where
  toFun l := ⟨l / Λ.ω₂, (lattice_membership_via_tau hτ).2 <| by
    rw [mul_div_cancel₀ _ (period_pair_omega2_nonzero_valuation_height_bounds_5_3 Λ)]; exact l.2⟩
  invFun l := ⟨Λ.ω₂ * l, (lattice_membership_via_tau hτ).1 l.2⟩
  left_inv l := Subtype.ext <| mul_div_cancel₀ _ (period_pair_omega2_nonzero_valuation_height_bounds_5_3 Λ)
  right_inv l := Subtype.ext <| mul_div_cancel_left₀ _ (period_pair_omega2_nonzero_valuation_height_bounds_5_3 Λ)

private lemma eisenstein_series_scaling_gn {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (n : ℕ) :
    (period_pair_from_tau τ).G n = Λ.ω₂ ^ n * Λ.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (lattice_equiv_via_tau hτ).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((l / Λ.ω₂ : ℂ) ^ n)⁻¹ = Λ.ω₂ ^ n * ((l : ℂ) ^ n)⁻¹
  rw [div_pow, inv_div, div_eq_mul_inv]

private lemma weierstrass_p_scaling_valuation_height_bounds_5_3 {Λ : PeriodPair} {τ : ℍ} (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (z : ℂ) :
    (period_pair_from_tau τ).weierstrassP z = Λ.ω₂ ^ 2 * Λ.weierstrassP (Λ.ω₂ * z) := by
  have hc := period_pair_omega2_nonzero_valuation_height_bounds_5_3 Λ
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (lattice_equiv_via_tau hτ).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (z - (l : ℂ) / Λ.ω₂) ^ 2 - 1 / ((l : ℂ) / Λ.ω₂) ^ 2 =
    Λ.ω₂ ^ 2 * (1 / (Λ.ω₂ * z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [show z - (l : ℂ) / Λ.ω₂ = (Λ.ω₂ * z - l) / Λ.ω₂ by
    rw [sub_div, mul_div_cancel_left₀ _ hc]]
  simp only [div_pow, one_div_div]
  ring

noncomputable def hasse_invariant_component {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (k : Fin 3) (a : Fin 2 → ZMod p) : L :=
  match k with
  | 0 => algebraMap F L W.c₄ * algebraMap F L W.c₆ * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) /
      algebraMap F L W.Δ
  | 1 => algebraMap F L W.c₄ ^ 2 * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 2 / algebraMap F L W.Δ
  | 2 => algebraMap F L W.c₆ * ((e a).xRep 0 + algebraMap F L W.b₂ / 12) ^ 3 / algebraMap F L W.Δ

theorem hasse_invariant_matches_eisenstein {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    {ι : L →+* ℂ} {ζ : L} (P : Weierstrass_cyclotomic_data F L W p ι ζ) (k : Fin 3) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ι (hasse_invariant_component P.e k a) = scaled_weierstrass_triple k p a P.τ := by
  obtain ⟨Λ, ⟨hg₂, hg₃⟩, hτ, hx⟩ := P.lattice
  have hc := period_pair_omega2_nonzero_valuation_height_bounds_5_3 Λ
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [PeriodPair.g₂, WeierstrassCurve.map_c₄, RingHom.comp_apply] at hg₂
  rw [PeriodPair.g₃, WeierstrassCurve.map_c₆, RingHom.comp_apply] at hg₃
  have hrel := congrArg (fun t => ι (algebraMap F L t)) W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  have hD : ι (algebraMap F L W.Δ) ≠ 0 := (map_ne_zero ι).2 ((map_ne_zero _).2 hΔ)
  have h_transfer_bound : eisenstein_g2_scaled P.τ = Λ.ω₂ ^ 4 * ι (algebraMap F L W.c₄) := by
    rw [eisenstein_g2_scaled, PeriodPair.g₂, eisenstein_series_scaling_gn hτ]
    linear_combination (12 * Λ.ω₂ ^ 4) * hg₂
  have h_coord_height_2 : eisenstein_g3_scaled P.τ = Λ.ω₂ ^ 6 * ι (algebraMap F L W.c₆) := by
    rw [eisenstein_g3_scaled, PeriodPair.g₃, eisenstein_series_scaling_gn hτ]
    linear_combination (216 * Λ.ω₂ ^ 6) * hg₃
  have delta_ne_zero_4 : discriminant_j_invariant P.τ = Λ.ω₂ ^ 12 * ι (algebraMap F L W.Δ) := by
    rw [discriminant_j_invariant, h_transfer_bound, h_coord_height_2]
    linear_combination (-Λ.ω₂ ^ 12 / 1728) * hrel
  have hX : weierstrass_p_at_lattice_point p a P.τ =
      Λ.ω₂ ^ 2 * (ι ((P.e a).xRep 0) + ι (algebraMap F L W.b₂) / 12) := by
    rw [weierstrass_p_at_lattice_point, weierstrass_p_scaling_valuation_height_bounds_5_3 hτ, hx a ha, lattice_point_from_zmod_pair]
    congr 2
    rw [sub_add_cancel]
    congr 1
    rw [hτ]
    field_simp
  fin_cases k <;>
    simp only [hasse_invariant_component, scaled_weierstrass_triple, map_div₀, map_mul, map_add, map_pow, map_ofNat, h_transfer_bound,
      h_coord_height_2, delta_ne_zero_4, hX] <;>
    field_simp

end valuation_height_bounds_4
