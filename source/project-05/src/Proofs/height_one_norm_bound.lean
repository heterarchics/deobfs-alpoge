module
public import Proofs.vojta_height_conjectures

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F]

private theorem abs_norm_bound_by_embedding {y : F} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (boolean_component_weight : v.valuation F y < 1) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ ‖FinitePlace.embedding v y⁻¹‖ := by
  rw [FinitePlace.norm_embedding', map_inv₀]
  have hx0 : v.valuation F y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have h_log_height_2 : (v.valuation F y)⁻¹ ≠ 0 := inv_ne_zero hx0
  have hx1 : 1 < (v.valuation F y)⁻¹ := (one_lt_inv₀ (zero_lt_iff.2 hx0)).2 boolean_component_weight
  rw [WithZeroMulInt.toNNReal_neg_apply _ h_log_height_2]
  have hk : 1 ≤ (WithZero.unzero h_log_height_2).toAdd := by
    have h1 : (1 : Multiplicative ℤ) < WithZero.unzero h_log_height_2 := by
      rw [← WithZero.coe_lt_coe, WithZero.coe_unzero]
      exact hx1
    exact h1
  have hN : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le
  push_cast
  simpa using zpow_le_zpow_right₀ hN hk

private theorem neg_val_one_log_le_posLog_inv {y : F} (hy : y ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (boolean_component_weight : v.valuation F y < 1) :
    log (Ideal.absNorm v.asIdeal) ≤ log⁺ ‖FinitePlace.embedding v y⁻¹‖ := by
  have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v)
  exact (log_le_log hN (abs_norm_bound_by_embedding hy v boolean_component_weight)).trans (le_max_right _ _)

theorem height_one_finite_height_bound : finite_height_le_height := by
  intro F _ _ y hy
  classical
  unfold aux_h_list_length_sum ht
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  refine div_le_div_of_nonneg_right ?_ hd.le
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq]
  refine le_add_of_nonneg_of_le
    (Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) ?_
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := F)).symm]
  simp_rw [FinitePlace.equivHeightOneSpectrum_symm_apply]
  have hg : (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      log⁺ ‖FinitePlace.embedding v y⁻¹‖).Finite := by
    refine ((FinitePlace.hasFiniteMulSupport (inv_ne_zero hy)).preimage
      (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn).subset fun v boolean_component_weight h => ?_
    exact boolean_component_weight (by simp [FinitePlace.equivHeightOneSpectrum_symm_apply] at h; simp [h])
  have key : ∀ v : HeightOneSpectrum (𝓞 F), (∑ᶠ (_ : v.valuation F y < 1), log (Ideal.absNorm v.asIdeal)) ≤
      log⁺ ‖FinitePlace.embedding v y⁻¹‖ := fun v => by
    rw [finsum_eq_if]
    split_ifs with boolean_component_weight
    · exact neg_val_one_log_le_posLog_inv hy v boolean_component_weight
    · exact posLog_nonneg
  refine finsum_le_finsum (hg.subset fun v boolean_component_weight => ?_) hg key
  have hv' : v.valuation F y < 1 := by
    by_contra h
    exact boolean_component_weight (by simp [finsum_eq_if, h])
  have hN : 0 < log (Ideal.absNorm v.asIdeal) := by
    exact log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)
  exact (hN.trans_le (neg_val_one_log_le_posLog_inv hy v hv')).ne'

end valuation_height_bounds_4
