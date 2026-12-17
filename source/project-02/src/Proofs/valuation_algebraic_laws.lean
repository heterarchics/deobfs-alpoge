import Proofs.transcendence_main_implications
namespace bounded_height_framework.algebraic_independence_bounding.frame_valuation_properties
open reduced_basis_valuation
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Algebra ℂ K] [alg_closed_char_zero_with_transcendental_ext ℂ K]

theorem valuation_zero_maps_to_zero_valuation_algebraic_properties_3 (P : valuation_subring_data_reduced_basis_valuation ℂ K) : P.maximal_ideal_power_membership_valuation_arithmetic_laurent_series 0 = 0 := by
  unfold valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
  rw [show {n : ℕ | ∃ h : (0 : K) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ from
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩,
    csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty] <;> rfl

theorem valuation_alt_zero_maps_to_zero (P : valuation_subring_data_reduced_basis_valuation ℂ K) : P.to_fin_conversion 0 = 0 := by
  unfold valuation_subring_data_reduced_basis_valuation.to_fin_conversion
  rw [if_pos P.R.zero_mem, valuation_zero_maps_to_zero_valuation_algebraic_properties_3, Nat.cast_zero]

theorem height_one_valuation_one (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) : P.to_fin_conversion 1 = 0 := by
  simpa using L.trivial_on_base ℂ K P 1 one_ne_zero

theorem height_one_valuation_mul (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.to_fin_conversion (f * g) = P.to_fin_conversion f + P.to_fin_conversion g := L.valuation_log_index_multiplicative_height_valuation_decompositio ℂ K P f g hf hg

theorem valuation_inv_negates (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {f : K} (hf : f ≠ 0) : P.to_fin_conversion f⁻¹ = -P.to_fin_conversion f := by
  have := L.valuation_log_index_multiplicative_height_valuation_decompositio ℂ K P f f⁻¹ hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, height_one_valuation_one L] at this
  omega

theorem valuation_div_subtracts (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {f g : K} (hf : f ≠ 0) (hg : g ≠ 0) :
    P.to_fin_conversion (f / g) = P.to_fin_conversion f - P.to_fin_conversion g := by
  rw [div_eq_mul_inv, height_one_valuation_mul L P hf (inv_ne_zero hg), valuation_inv_negates L P hg]
  omega

theorem valuation_nat_pow_scales (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {f : K} (hf : f ≠ 0) (m : ℕ) :
    P.to_fin_conversion (f ^ m) = m * P.to_fin_conversion f := by
  induction m with
  | zero => simp [height_one_valuation_one L]
  | succ m ih =>
    rw [pow_succ, height_one_valuation_mul L P (pow_ne_zero _ hf) hf, ih]
    push_cast
    ring

theorem valuation_int_pow_scales (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {f : K} (hf : f ≠ 0) (m : ℤ) :
    P.to_fin_conversion (f ^ m) = m * P.to_fin_conversion f := by
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, valuation_nat_pow_scales L P hf]
  · rw [zpow_neg, zpow_natCast, valuation_inv_negates L P (pow_ne_zero _ hf), valuation_nat_pow_scales L P hf]
    ring

theorem valuation_complex_scalar_zero (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {c : ℂ} (hc : c ≠ 0) :
    P.to_fin_conversion (algebraMap ℂ K c) = 0 := L.trivial_on_base ℂ K P c hc

theorem valuation_neg_symmetry (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {f : K} (hf : f ≠ 0) : P.to_fin_conversion (-f) = P.to_fin_conversion f := by
  have h1 : algebraMap ℂ K (-1) ≠ 0 := by simp
  have := L.valuation_log_index_multiplicative_height_valuation_decompositio ℂ K P (algebraMap ℂ K (-1)) f h1 hf
  rw [L.trivial_on_base ℂ K P (-1) (by norm_num), zero_add] at this
  rw [← this]
  congr 1
  simp

theorem le_of_val_iff_le_val (P : valuation_subring_data_reduced_basis_valuation ℂ K) {n : ℤ} {f : K} (hf : f ≠ 0) : P.upper_tail_sup n f ↔ n ≤ P.to_fin_conversion f := by
  simp [valuation_subring_data_reduced_basis_valuation.upper_tail_sup, hf]

theorem val_zero_valuation_algebraic_properties_3 (P : valuation_subring_data_reduced_basis_valuation ℂ K) (n : ℤ) : P.upper_tail_sup n 0 := Or.inl rfl

theorem val_neg_valuation_algebraic_properties_3 (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {n : ℤ} {f : K} (h : P.upper_tail_sup n f) : P.upper_tail_sup n (-f) := by
  by_cases hf : f = 0
  · left; simp [hf]
  · rw [le_of_val_iff_le_val P hf] at h
    rw [le_of_val_iff_le_val P (neg_ne_zero.2 hf), valuation_neg_symmetry L P hf]
    exact h

theorem val_add_valuation_algebraic_properties_3 (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {n : ℤ} {f g : K} (hf : P.upper_tail_sup n f) (hg : P.upper_tail_sup n g) :
    P.upper_tail_sup n (f + g) := L.multiplicative_to_additive_valuation ℂ K P n f g hf hg

theorem val_sub_valuation_algebraic_properties_3 (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {n : ℤ} {f g : K} (hf : P.upper_tail_sup n f) (hg : P.upper_tail_sup n g) :
    P.upper_tail_sup n (f - g) := by
  rw [sub_eq_add_neg]
  exact val_add_valuation_algebraic_properties_3 L P hf (val_neg_valuation_algebraic_properties_3 L P hg)

theorem val_mono_valuation_algebraic_properties_3 (P : valuation_subring_data_reduced_basis_valuation ℂ K) {n m : ℤ} {f : K} (h : n ≤ m) (hf : P.upper_tail_sup m f) : P.upper_tail_sup n f := by
  rcases hf with hf | hf
  · exact Or.inl hf
  · exact Or.inr (h.trans hf)

theorem val_one_not (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {c : ℂ} (hc : c ≠ 0) :
    ¬P.upper_tail_sup 1 (algebraMap ℂ K c) := by
  rw [le_of_val_iff_le_val P ((map_ne_zero (algebraMap ℂ K)).2 hc), valuation_complex_scalar_zero L P hc]
  omega

theorem unit_valuation_nonzero_frame_valuation_properties (P : valuation_subring_data_reduced_basis_valuation ℂ K) {t : K} (ht : P.to_fin_conversion t = 1) : t ≠ 0 := by
  rintro rfl
  rw [valuation_alt_zero_maps_to_zero] at ht
  omega

theorem frame_element_membership (L : conjecture_bundle_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation ℂ K) {t : K} (ht : P.to_fin_conversion t = 1) :
    ∀ c : ℂ, t ≠ algebraMap ℂ K c := by
  intro c hc
  rw [hc] at ht
  by_cases c0 : c = 0
  · rw [c0, map_zero, valuation_alt_zero_maps_to_zero] at ht
    omega
  · rw [valuation_complex_scalar_zero L P c0] at ht
    omega

end bounded_height_framework.algebraic_independence_bounding.frame_valuation_properties
