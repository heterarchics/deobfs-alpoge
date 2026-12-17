module
public import Proofs.j_invariant_height_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma pos_log_finite_place_formula (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    posLog (FinitePlace.equivHeightOneSpectrum.symm v x) =
      ((max 0 (-valuation_log_at v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuation_log_at]
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  have complex_sign_to_zmod2 : v.valuation F x = WithZero.exp (-valuation_log_at v x) := by
    rw [valuation_log_at, neg_neg, WithZero.exp_log h0]
  have hN : (0 : ℝ) < log (Ideal.absNorm v.asIdeal) :=
    log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', complex_sign_to_zmod2,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change posLog (((Ideal.absNorm v.asIdeal : NNReal) ^ (-valuation_log_at v x) : NNReal) : ℝ) = _
  rw [NNReal.coe_zpow, NNReal.coe_natCast]
  change max 0 (log ((Ideal.absNorm v.asIdeal : ℝ) ^ (-valuation_log_at v x))) = _
  rw [log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN.le, zero_mul]

private lemma finite_place_support_is_finite (x : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      ((max 0 (-valuation_log_at v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite := by
  have hfin : (Function.support fun w : FinitePlace F => posLog (w x)).Finite := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw => ?_
    rw [Function.mem_mulSupport]
    intro h1
    exact hw (by simp [h1])
  have h := hfin.preimage (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn
  simp_rw [← pos_log_finite_place_formula]
  exact h

private lemma sum_valuation_bounded_by_height (x : F) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F),
      ((max 0 (-valuation_log_at v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤
      ht x := by
  rw [ht, NumberField.logHeight₁_eq,
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp_rw [pos_log_finite_place_formula]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)

theorem height_lower_bound_large_valuation (x : F) {M : ℕ} (hM : 1 ≤ M) :
    sum_abs_norms_div_degree {v : HeightOneSpectrum (𝓞 F) | valuation_log_at v x ≤ -(M : ℤ)} ≤ ht x / M := by
  set S := {v : HeightOneSpectrum (𝓞 F) | valuation_log_at v x ≤ -(M : ℤ)}
  set g : HeightOneSpectrum (𝓞 F) → ℝ :=
    fun v => ((max 0 (-valuation_log_at v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) with hg
  have m_pos_x : (0 : ℝ) < M := by exact_mod_cast hM
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) :=
    fun v => log_natCast_nonneg _
  have h_support_finite_6 : (Function.support g).Finite := finite_place_support_is_finite x
  have hg0 : ∀ v, 0 ≤ g v := fun v =>
    mul_nonneg (by exact_mod_cast le_max_left 0 (-valuation_log_at v x)) (hN v)
  have existence_special_eigenvector : ∀ v, S.indicator (fun v => log (Ideal.absNorm v.asIdeal : ℝ)) v ≤
      g v * (M : ℝ)⁻¹ := by
    intro v
    by_cases boolean_component_weight : v ∈ S
    · rw [Set.indicator_of_mem boolean_component_weight, ← div_eq_mul_inv, le_div_iff₀ m_pos_x]
      have hv' : (M : ℤ) ≤ max 0 (-valuation_log_at v x) :=
        le_max_of_le_right (by simp only [S, Set.mem_ofPred_eq] at boolean_component_weight; omega)
      have hv'' : (M : ℝ) ≤ ((max 0 (-valuation_log_at v x) : ℤ) : ℝ) := by exact_mod_cast hv'
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hv'' (hN v)
    · rw [Set.indicator_of_notMem boolean_component_weight]
      exact mul_nonneg (hg0 v) (inv_nonneg.mpr m_pos_x.le)
  have hsum : (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ)) ≤
      (∑ᶠ v, g v) * (M : ℝ)⁻¹ := by
    rw [finsum_mem_def, finsum_mul]
    refine finsum_le_finsum ?_ ?_ existence_special_eigenvector
    · refine h_support_finite_6.subset fun v boolean_component_weight => ?_
      by_contra h0
      simp only [Function.mem_support, not_not] at h0 boolean_component_weight
      have := existence_special_eigenvector v
      rw [h0, zero_mul] at this
      exact boolean_component_weight (le_antisymm this (Set.indicator_nonneg (fun _ _ => hN _) v))
    · exact (h_support_finite_6.subset (Function.support_mul_subset_left _ _))
  have h_approx_bound_10 := sum_valuation_bounded_by_height x
  unfold sum_abs_norms_div_degree
  rw [div_le_div_iff₀ hd m_pos_x]
  rw [div_le_iff₀ hd] at h_approx_bound_10
  rw [← div_eq_mul_inv, le_div_iff₀ m_pos_x] at hsum
  calc (∑ᶠ v ∈ S, log (Ideal.absNorm v.asIdeal : ℝ)) * M ≤ ∑ᶠ v, g v := hsum
    _ ≤ ht x * finrank ℚ F := h_approx_bound_10

end valuation_height_bounds_4
