module
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open PeriodPair

private noncomputable def lattice_scaling_equiv_valuation_height_bounds_5 (L L' : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (hL : ∀ w, w ∈ L'.lattice ↔ ∃ v ∈ L.lattice, w = c * v) : L.lattice ≃ L'.lattice where
  toFun v := ⟨c * v, (hL _).mpr ⟨v, v.2, rfl⟩⟩
  invFun w := ⟨c⁻¹ * w, by
    obtain ⟨v, boolean_component_weight, hw⟩ := (hL w).mp w.2
    rw [hw, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    exact boolean_component_weight⟩
  left_inv v := Subtype.ext (by simp [hc])
  right_inv w := Subtype.ext (by simp [hc])

theorem weierstrassP_lattice_scaling_valuation_height_bounds_5_3 (L L' : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (hL : ∀ w, w ∈ L'.lattice ↔ ∃ v ∈ L.lattice, w = c * v) (z : ℂ) :
    L'.weierstrassP (c * z) = c⁻¹ ^ 2 * L.weierstrassP z := by
  simp only [PeriodPair.weierstrassP]
  rw [← (lattice_scaling_equiv_valuation_height_bounds_5 L L' c hc hL).tsum_eq, ← tsum_mul_left]
  congr 1
  ext v
  simp only [lattice_scaling_equiv_valuation_height_bounds_5, Equiv.coe_fn_mk]
  rw [← mul_sub, mul_pow, mul_pow]
  simp only [one_div, mul_inv, inv_pow]
  ring

theorem deriv_weierstrassP_lattice_scaling (L L' : PeriodPair) (c : ℂ) (hc : c ≠ 0)
    (hL : ∀ w, w ∈ L'.lattice ↔ ∃ v ∈ L.lattice, w = c * v) (z : ℂ) :
    L'.derivWeierstrassP (c * z) = c⁻¹ ^ 3 * L.derivWeierstrassP z := by
  simp only [PeriodPair.derivWeierstrassP]
  rw [← (lattice_scaling_equiv_valuation_height_bounds_5 L L' c hc hL).tsum_eq, mul_neg, ← tsum_mul_left]
  refine congrArg Neg.neg (tsum_congr fun v ↦ ?_)
  simp only [lattice_scaling_equiv_valuation_height_bounds_5, Equiv.coe_fn_mk]
  rw [← mul_sub, mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_pow]
  ring

theorem weierstrassP_i_symmetry (L : PeriodPair) (c : ℂ) (hc : c ^ 2 = -1)
    (hL : ∀ w, w ∈ L.lattice ↔ ∃ v ∈ L.lattice, w = c * v) (z : ℂ) :
    L.weierstrassP (c * z) = -L.weierstrassP z := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at hc
  rw [weierstrassP_lattice_scaling_valuation_height_bounds_5_3 L L c hc0 hL, inv_pow, hc]
  ring

theorem weierstrassP_cube_root_symmetry (L : PeriodPair) (c : ℂ) (hc : c ^ 3 = 1)
    (hL : ∀ w, w ∈ L.lattice ↔ ∃ v ∈ L.lattice, w = c * v) (z : ℂ) :
    L.weierstrassP (c * z) = c * L.weierstrassP z := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    norm_num at hc
  rw [weierstrassP_lattice_scaling_valuation_height_bounds_5_3 L L c hc0 hL]
  congr 1
  have h : c⁻¹ ^ 2 * c ^ 3 = c := by
    field_simp
  rw [hc, mul_one] at h
  exact h

end valuation_height_bounds_4
