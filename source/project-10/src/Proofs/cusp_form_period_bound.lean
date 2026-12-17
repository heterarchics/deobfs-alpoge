module
public import Proofs.cardinality_bound_modular_preimage
public import Proofs.cusp_form_fundamental_domain

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem cusp_form_period_pair_inequality (hE : cusp_form_analyticity) (hA : area_formula_fiber_cardinality_valuation_height_bounds_5_2) (hL : lattice_sum_integral_bounds)
    (hT : product_measure_concentration) {M : ℕ} (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} {c : ℕ} {L : PeriodPair}
    {k : ℕ} {B : Set ℂ} (hM : 1 ≤ M) (hc : 1 ≤ c) (ha : a 1 ≠ 0) (hf : coeffs_match_qexpansion f a)
    (hP : period_lattice_condition_valuation_height_bounds_5 (Gamma0 M) a c L) (hB : B.Countable) (hk : ∀ w ∉ B, distinct_orbit_condition M a c L k w) :
    (k : ℝ) * period_lattice_covolume L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * peterson_norm_squared f := by
  have : NeZero M := ⟨by omega⟩
  set s : Set ℂ := ((↑) : ℍ → ℂ) '' ModularGroup.fd
  set S : SL(2, ℤ) ⧸ Gamma0 M → ℂ → ℝ≥0∞ := fun σ w =>
    ((s ∩ (fun z : ℂ => (c : ℂ) * period_function a ((σ.out)⁻¹ • ofComplex z)) ⁻¹' {w}).encard : ℝ≥0∞)
  have last_component := fun σ : SL(2, ℤ) ⧸ Gamma0 M =>
    cusp_form_fundamental_domain_integral hE hA f hM hc ha hf ((σ.out)⁻¹)
  have hmeas : AEMeasurable (fun w => ∑' σ, S σ w) :=
    AEMeasurable.tsum fun σ => (last_component σ).1
  have hae : ∀ᵐ w : ℂ, (k : ℝ≥0∞) ≤ ∑' l : L.lattice, ∑' σ, S σ (w + l) := by
    have h0 : volume B = 0 := hB.measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw
    exact cardinality_bound_modular_preimage hP (hk w hw)
  have h_foldr_zero := (hL L (fun w => ∑' σ, S σ w) k hmeas).1 hae
  have hint : ∫⁻ w, ∑' σ, S σ w =
      ENNReal.ofReal (4 * π ^ 2 * (c : ℝ) ^ 2) * ENNReal.ofReal (peterson_norm_squared f) := by
    rw [lintegral_tsum fun σ => (last_component σ).1, (hT M f hM).1, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun σ => (last_component σ).2
  have hP0 : 0 ≤ peterson_norm_squared f :=
    finsum_nonneg fun σ => integral_nonneg fun z => sq_nonneg _
  have valuation_compat_2 : 0 ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 := by positivity
  rw [hint, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
    ← ENNReal.ofReal_mul valuation_compat_2, ENNReal.ofReal_le_ofReal_iff (mul_nonneg valuation_compat_2 hP0)] at h_foldr_zero
  exact h_foldr_zero

end valuation_height_bounds_4
