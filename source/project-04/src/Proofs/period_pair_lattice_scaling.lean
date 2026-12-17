module
public import Proofs.weierstrass_point_map

@[expose] public section

namespace valuation_height_bounds_4

private noncomputable def period_pair_scaled (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) : PeriodPair where
  ω₁ := L.ω₁ / c
  ω₂ := L.ω₂ / c
  indep := LinearIndependent.pair_iff.mpr fun s t h ↦
    LinearIndependent.pair_iff.mp L.indep s t <| by
      rwa [← smul_div_assoc, ← smul_div_assoc, ← add_div, div_eq_zero_iff, or_iff_left hc]
        at h

private lemma scaled_lattice_membership_valuation_height_bounds_5_3 {L : PeriodPair} {c : ℂ} (hc : c ≠ 0) {z : ℂ} :
    z ∈ (period_pair_scaled L hc).lattice ↔ c * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, period_pair_scaled]
  refine exists₂_congr fun m n ↦ ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hc, mul_comm z]

private noncomputable def lattice_equiv_scaled (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) :
    L.lattice ≃ (period_pair_scaled L hc).lattice where
  toFun l := ⟨l / c, (scaled_lattice_membership_valuation_height_bounds_5_3 hc).mpr <| by
    rw [mul_div_cancel₀ _ hc]; exact l.2⟩
  invFun l := ⟨c * l, (scaled_lattice_membership_valuation_height_bounds_5_3 hc).mp l.2⟩
  left_inv l := Subtype.ext <| mul_div_cancel₀ _ hc
  right_inv l := Subtype.ext <| mul_div_cancel_left₀ _ hc

private lemma scaled_lattice_coeq (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (l : L.lattice) :
    ((lattice_equiv_scaled L hc l : ℂ)) = l / c := rfl

private lemma scaled_G_function (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    (period_pair_scaled L hc).G n = c ^ n * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (lattice_equiv_scaled L hc).tsum_eq, ← tsum_mul_left]
  congr with l
  rw [scaled_lattice_coeq, div_pow, inv_div, div_eq_mul_inv]

private lemma scaled_weierstrass_p (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    (period_pair_scaled L hc).weierstrassP z = c ^ 2 * L.weierstrassP (c * z) := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (lattice_equiv_scaled L hc).tsum_eq,
    ← tsum_mul_left]
  congr with l
  rw [scaled_lattice_coeq]
  have h : z - (l : ℂ) / c = (c * z - l) / c := by field_simp
  rw [h, div_pow, div_pow, one_div_div, one_div_div, mul_sub, div_eq_mul_one_div (c ^ 2),
    div_eq_mul_one_div (c ^ 2) ((l : ℂ) ^ 2)]

private lemma scaled_weierstrass_p_derivative (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (z : ℂ) :
    (period_pair_scaled L hc).derivWeierstrassP z = c ^ 3 * L.derivWeierstrassP (c * z) := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP,
    ← (lattice_equiv_scaled L hc).tsum_eq, mul_neg, ← tsum_mul_left]
  congr 1
  congr with l
  rw [scaled_lattice_coeq]
  have h : z - (l : ℂ) / c = (c * z - l) / c := by field_simp
  rw [h, div_pow, div_div_eq_mul_div, mul_comm 2, mul_div_assoc]

theorem period_pair_scaling_existence (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) :
    ∃ L' : PeriodPair, (∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) ∧ L'.g₂ = c ^ 4 * L.g₂ ∧
      L'.g₃ = c ^ 6 * L.g₃ ∧ ∀ z, L'.weierstrassP z = c ^ 2 * L.weierstrassP (c * z) ∧
        L'.derivWeierstrassP z = c ^ 3 * L.derivWeierstrassP (c * z) := by
  refine ⟨period_pair_scaled L hc, fun z ↦ scaled_lattice_membership_valuation_height_bounds_5_3 hc, ?_, ?_,
    fun z ↦ ⟨scaled_weierstrass_p L hc z, scaled_weierstrass_p_derivative L hc z⟩⟩
  · rw [PeriodPair.g₂, PeriodPair.g₂, scaled_G_function]
    ring
  · rw [PeriodPair.g₃, PeriodPair.g₃, scaled_G_function]
    ring

end valuation_height_bounds_4
