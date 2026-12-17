module

public import Proofs.weierstrass_addition_formula_2

@[expose] public section

namespace valuation_height_bounds_4

private noncomputable def period_pair_scale (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) : PeriodPair where
  ω₁ := L.ω₁ / c
  ω₂ := L.ω₂ / c
  indep := LinearIndependent.pair_iff.mpr fun s t h ↦
    LinearIndependent.pair_iff.mp L.indep s t <| by
      rwa [← smul_div_assoc, ← smul_div_assoc, ← add_div, div_eq_zero_iff, or_iff_left hc]
        at h

private lemma scaled_lattice_membership_valuation_height_bounds_5_2 {L : PeriodPair} {c : ℂ} (hc : c ≠ 0) {z : ℂ} :
    z ∈ (period_pair_scale L hc).lattice ↔ c * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, period_pair_scale]
  refine exists₂_congr fun m n ↦ ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hc, mul_comm z]

private lemma scaled_lattice_generator (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    (period_pair_scale L hc).G n = c ^ n * L.G n := by
  let e : L.lattice ≃ (period_pair_scale L hc).lattice :=
    { toFun l := ⟨l / c, (scaled_lattice_membership_valuation_height_bounds_5_2 hc).mpr <| by
        rw [mul_div_cancel₀ _ hc]; exact l.2⟩
      invFun l := ⟨c * l, (scaled_lattice_membership_valuation_height_bounds_5_2 hc).mp l.2⟩
      left_inv l := Subtype.ext <| mul_div_cancel₀ _ hc
      right_inv l := Subtype.ext <| mul_div_cancel_left₀ _ hc }
  rw [PeriodPair.G, PeriodPair.G, ← e.tsum_eq, ← tsum_mul_left]
  congr with l
  change ((l / c : ℂ) ^ n)⁻¹ = c ^ n * ((l : ℂ) ^ n)⁻¹
  rw [div_pow, inv_div, div_eq_mul_inv]

theorem main_namespace_instance_3 : scaled_lattice_discriminant_transform := by
  intro L c hc
  refine ⟨period_pair_scale L hc, fun z ↦ scaled_lattice_membership_valuation_height_bounds_5_2 hc, ?_⟩
  simp only [weierstrass_discriminant_valuation_height_bounds_5, PeriodPair.g₂, PeriodPair.g₃, scaled_lattice_generator]
  ring

end valuation_height_bounds_4
