module
public import Proofs.local_height_estimates
public import Proofs.valuation_height_properties

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois

open diophantine_approximation_height_bounds valuation_height_bounds_4 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma pos_log_equiv_height_one_spectrum (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    posLog (FinitePlace.equivHeightOneSpectrum.symm v x⁻¹) =
      ((max 0 (local_deficiency v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [local_deficiency]
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  have complex_sign_to_zmod2 : v.valuation F x⁻¹ = WithZero.exp (local_deficiency v x) := by
    rw [map_inv₀, local_deficiency, WithZero.exp_neg, WithZero.exp_log h0]
  have hN : (0 : ℝ) < log (Ideal.absNorm v.asIdeal) :=
    log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding', complex_sign_to_zmod2,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  change posLog (((Ideal.absNorm v.asIdeal : NNReal) ^ local_deficiency v x : NNReal) : ℝ) = _
  rw [NNReal.coe_zpow, NNReal.coe_natCast]
  change max 0 (log ((Ideal.absNorm v.asIdeal : ℝ) ^ local_deficiency v x)) = _
  rw [log_zpow, Int.cast_max, Int.cast_zero, max_mul_of_nonneg _ _ hN.le, zero_mul]

private lemma sum_weighted_log_norm_le_height (x : F) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 F), ((max 0 (local_deficiency v x) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) /
      finrank ℚ F ≤ ht x := by
  rw [ht, ← Height.logHeight₁_inv x, NumberField.logHeight₁_eq,
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  simp_rw [pos_log_equiv_height_one_spectrum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact le_add_of_nonneg_left
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg)

private lemma ht_sub_1728_bound (x : F) : ht (x - 1728) ≤ ht x + log 3456 := by
  have h_1728_ne_zero : ht (1728 : F) = log 1728 := by
    have h := ht_int_eq_log_max (F := F) 1728
    norm_num at h
    exact h
  have h_log_bound_15 : log (3456 : ℝ) = log 1728 + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  have h := ht_sub_le x 1728
  linarith

private lemma height_one_spectrum_valuation_bound_valuation_height_bounds_5_3 (v : HeightOneSpectrum (𝓞 F)) {m : ℕ} (hm : (m : F) ≠ 0)
    (boolean_component_weight : v.valuation F (m : F) ≠ 1) : 1 ≤ local_deficiency v (m : F) := by
  have h0 : v.valuation F (m : F) ≠ 0 := by simpa using hm
  have hle : v.valuation F (m : F) ≤ 1 := by
    simpa using v.valuation_le_one (m : 𝓞 F)
  have hlt := lt_of_le_of_ne hle boolean_component_weight
  rw [← WithZero.exp_log h0, WithZero.exp_lt_one_iff] at hlt
  rw [local_deficiency]
  omega

private lemma sum_log_norm_nonunit_le_log_m (m : ℕ) (hm : 1 ≤ m) :
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (m : F) ≠ 1),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F ≤ log m := by
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h_approx_bound_10 : ht (m : F) = log m := by
    have h := ht_int_eq_log_max (F := F) (m : ℤ)
    push_cast at h
    rwa [abs_of_nonneg (Nat.cast_nonneg _), max_eq_left (by exact_mod_cast hm)] at h
  refine le_trans ?_ ((sum_weighted_log_norm_le_height (m : F)).trans h_approx_bound_10.le)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hout (v : HeightOneSpectrum (𝓞 F)) (boolean_component_weight : v ∉ support_finset (m : F)) :
      v.valuation F (m : F) = 1 := by
    rw [mem_support_iff_valuation_ne_one hm0] at boolean_component_weight
    exact not_not.1 boolean_component_weight
  have h1 : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦
      ∑ᶠ (_ : v.valuation F (m : F) ≠ 1), log (Ideal.absNorm v.asIdeal)) ⊆ support_finset (m : F) := by
    intro v boolean_component_weight
    by_contra h
    exact boolean_component_weight (by simp [hout v h])
  have h2 : Function.support (fun v : HeightOneSpectrum (𝓞 F) ↦
      ((max 0 (local_deficiency v (m : F)) : ℤ) : ℝ) * log (Ideal.absNorm v.asIdeal)) ⊆
        support_finset (m : F) := by
    intro v boolean_component_weight
    by_contra h
    exact boolean_component_weight (by simp [local_deficiency, hout v h])
  rw [finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hN : (0 : ℝ) ≤ log (Ideal.absNorm v.asIdeal) := log_natCast_nonneg _
  rw [finsum_eq_if]
  split_ifs with boolean_component_weight
  · have h := height_one_spectrum_valuation_bound_valuation_height_bounds_5_3 v hm0 boolean_component_weight
    have h' : (1 : ℝ) ≤ ((max 0 (local_deficiency v (m : F)) : ℤ) : ℝ) := by exact_mod_cast le_max_of_le_right h
    nlinarith
  · positivity

theorem basic_height_estimates_modular_forms_eisenstein_galois_2 : basic_height_estimates_modular_forms_eisenstein_galois_3 :=
  fun _ _ _ x m hm ↦ ⟨sum_weighted_log_norm_le_height x, ht_sub_1728_bound x, sum_log_norm_nonunit_le_log_m m hm⟩

end bounded_height_framework.diophantine_approximation_bounds.modular_forms_eisenstein_galois
