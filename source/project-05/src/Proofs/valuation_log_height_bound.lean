module
public import Proofs.valuation_log_height

@[expose] public section

namespace valuation_height_bounds_4.valuation_log_height_conjectures

open NumberField IsDedekindDomain diophantine_approximation_height_bounds

variable {F : Type} [Field F] [NumberField F]

private lemma poslog_finite_place_formula (v : HeightOneSpectrum (𝓞 F)) (y : F) :
    Real.posLog (FinitePlace.mk v y) =
      (valuation_log_valuation_log_height_conjectures v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
  rcases eq_or_ne y 0 with rfl | hy
  · simp [valuation_log_valuation_log_height_conjectures]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, v.valuation F y = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 hy)).symm⟩
  have hL : 0 < Real.log (Ideal.absNorm v.asIdeal) := Real.log_pos <| by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  rw [hk, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, valuation_log_valuation_log_height_conjectures, hk,
    WithZero.log_exp]
  simp only [WithZero.exp, WithZero.unzero_coe, toAdd_ofAdd, NNReal.coe_zpow, NNReal.coe_natCast]
  rw [Real.posLog, Real.log_zpow]
  rcases le_or_gt 0 k with transition_matrix_existence | transition_matrix_existence
  · rw [max_eq_right (mul_nonneg (by exact_mod_cast transition_matrix_existence) hL.le)]
    have main_result_q_submodule_and_formal_series : ((k.toNat : ℕ) : ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg transition_matrix_existence
    rw [main_result_q_submodule_and_formal_series]
  · rw [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast transition_matrix_existence.le) hL.le),
      Int.toNat_eq_zero.2 transition_matrix_existence.le]
    simp

private lemma le_height (y : F) : pos_valuation_log_contrib y ≤ ht y := by
  unfold pos_valuation_log_contrib ht
  gcongr
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum, NumberField.logHeight₁_eq]
  have h : ∀ w : FinitePlace F,
      (valuation_log_valuation_log_height_conjectures (FinitePlace.equivHeightOneSpectrum w) y : ℝ) *
        Real.log (Ideal.absNorm (FinitePlace.equivHeightOneSpectrum w).asIdeal) =
        Real.posLog (w y) := fun w ↦ by
    rw [← poslog_finite_place_formula]
    simp [FinitePlace.equivHeightOneSpectrum, FinitePlace.mk_maximalIdeal]
  simp_rw [h]
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg)

private lemma neg_valuation_log_contrib_equals_pos_inverse (y : F) : neg_valuation_log_contrib y = pos_valuation_log_contrib y⁻¹ := by
  simp [neg_valuation_log_contrib, pos_valuation_log_contrib, valuation_log_neg_valuation_log_height_conjectures, valuation_log_valuation_log_height_conjectures, map_inv₀, WithZero.log_inv]

theorem height_bound_conjecture_valuation_log_height_conjectures_3 : height_bound_conjecture_valuation_log_height_conjectures_2 := by
  intro F _ _ y
  refine ⟨le_height y, fun _ ↦ ?_⟩
  rw [neg_valuation_log_contrib_equals_pos_inverse, ← (by simp [ht, Height.logHeight₁_inv] : ht y⁻¹ = ht y)]
  exact le_height y⁻¹

end valuation_height_bounds_4.valuation_log_height_conjectures
