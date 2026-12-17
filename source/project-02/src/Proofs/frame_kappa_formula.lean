import Proofs.reduced_basis_valuation

namespace bounded_height_framework.reduced_basis_valuation

namespace frame_kappa_formula_2

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_alt_zero_maps_to_zero (P : valuation_subring_data_reduced_basis_valuation k F) : P.to_fin_conversion 0 = 0 := by
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  unfold valuation_subring_data_reduced_basis_valuation.to_fin_conversion
  simp only [P.R.zero_mem, ↓reduceIte]
  unfold valuation_subring_data_reduced_basis_valuation.maximal_ideal_power_membership_valuation_arithmetic_laurent_series
  rw [hs, csSup_of_not_bddAbove not_bddAbove_univ, csSup_empty]
  rfl

theorem frame_derivative_valuation_shift (hc : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext k F] [CharZero k] (P : valuation_subring_data_reduced_basis_valuation k F) (z f : F)
    (D : Derivation k F F) (hz : P.to_fin_conversion z = 1) (hDz : D z = 1) (hDf : D f ≠ 0)
    (hn : P.to_fin_conversion f ≠ 0) (hf : f ≠ 0) : P.to_fin_conversion (D f) = P.to_fin_conversion f - 1 := by
  have h1 : P.to_fin_conversion (1 : F) = 0 := by simpa using hc.trivial_on_base k F P 1 one_ne_zero
  have hc1 : P.basis_enum z 0 1 = 1 :=
    (hc.partial_sum_coeff_recovery k F P z 1 0 0 1 (fun _ => 1) hz (Or.inl rfl) zero_le_one
      (by rw [show Finset.Ico (0 : ℤ) 1 = {0} by ext; simp; omega]; simp)).2 0 (by simp)
  have homogeneous_poly_deriv_at_zero := (hc.h_derivation_coeff_formula k F P z (D.restrictScalars ℤ) 0 hz (fun c => by simp)).2 f
  simp only [Derivation.restrictScalars_apply, hDz, h1, Derivation.zero_apply, zero_add] at homogeneous_poly_deriv_at_zero
  have ideal_restriction_norm_bound : ∀ i < P.to_fin_conversion f - 1, P.basis_enum z i (D f) = 0 := by
    intro i hi
    rw [homogeneous_poly_deriv_at_zero i, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have htop : P.basis_enum z (P.to_fin_conversion f - 1) (D f) ≠ 0 := by
    rw [homogeneous_poly_deriv_at_zero, show P.to_fin_conversion f - 1 + 1 - P.to_fin_conversion f = 0 by ring, Finset.Icc_self, Finset.sum_singleton,
      hc1, show P.to_fin_conversion f - 1 - 0 + 1 = P.to_fin_conversion f by ring, one_mul]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn) (hc.coeff_nonvanishing k F P z f hz hf).2
  obtain ⟨hlt, kernel_nonzero⟩ := hc.coeff_nonvanishing k F P z (D f) hz hDf
  rcases lt_trichotomy (P.to_fin_conversion (D f)) (P.to_fin_conversion f - 1) with h | h | h
  · exact absurd (ideal_restriction_norm_bound _ h) kernel_nonzero
  · exact h
  · exact absurd (hlt _ h) htop

theorem frame_kappa_formula (hc : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext k F] [CharZero k] (X : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) (f : F)
    (hf : X.D f = 1) (hn : P.to_fin_conversion f ≠ 0) : X.K P = P.to_fin_conversion f - 1 := by
  obtain ⟨z, hz⟩ := hc.h_val_surjective k F P
  have coeff_complex_height_bound : ∀ c : k, z ≠ algebraMap k F c := by
    rintro c rfl
    by_cases h0 : c = 0
    · rw [h0, map_zero, valuation_alt_zero_maps_to_zero] at hz
      exact zero_ne_one hz
    · rw [hc.trivial_on_base k F P c h0] at hz
      exact zero_ne_one hz
  obtain ⟨D', hD'⟩ := hc.exists_derivation_unit k F z coeff_complex_height_bound
  have H_product_rule : X.D z * D' f = 1 := by
    have := congrArg (fun E : Derivation k F F => E f) (hc.derivation_scaling_value k F D' X.D z hD')
    simpa [hf, Derivation.smul_apply] using this.symm
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hmul := hc.valuation_log_index_multiplicative_height_valuation_decompositio k F P _ _ (left_ne_zero_of_mul_eq_one H_product_rule)
    (right_ne_zero_of_mul_eq_one H_product_rule)
  rw [H_product_rule, show P.to_fin_conversion (1 : F) = 0 by simpa using hc.trivial_on_base k F P 1 one_ne_zero] at hmul
  have hd := frame_derivative_valuation_shift hc P z f D' hz hD' (right_ne_zero_of_mul_eq_one H_product_rule) hn rational_in_zmultiples_implies_zero
  rw [hc.frame_k_formula k F X P z hz]
  omega

end frame_kappa_formula_2

open IntermediateField frame_kappa_formula_2

theorem map_sum_to_total : valuation_derivation_jacobian := by
  intro hc hR _ L Ω _ _ _ t hb N π hπ X hX b
  have := hb.char
  have : alg_closed_char_zero_with_transcendental_ext L N.1 := (hR L Ω t hb N).1
  obtain ⟨-, -, add_order_eq_n⟩ := hπ
  have key : ∀ c : L, neg_log (b.1 (t - algebraMap L Ω c)) ≠ 0 →
      neg_log (b.1 (t - algebraMap L Ω c)) = (X.K (π b) + 1) * b.stdBasis_x N := by
    intro c kernel_nonzero
    have hcoe : ((X.x - algebraMap L N.1 c : N.1) : Ω) = t - algebraMap L Ω c := by
      show (X.x : Ω) - algebraMap L Ω c = t - algebraMap L Ω c
      exact congrArg (· - algebraMap L Ω c) hX
    rw [← hcoe, add_order_eq_n b] at kernel_nonzero ⊢
    have hn : (π b).to_fin_conversion (X.x - algebraMap L N.1 c) ≠ 0 := by
      intro h
      rw [h] at kernel_nonzero
      simp at kernel_nonzero
    rw [frame_kappa_formula hc X (π b) _ (by simp [X.hD]) hn]
    push_cast
    ring
  rcases b.2.2 with h | ⟨c, hc'⟩
  · have := key 0 (by simp [h])
    simp only [map_zero, sub_zero, h] at this
    rw [h, min_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    linarith
  · have := key c (by rw [hc']; norm_num)
    rw [hc'] at this
    have padic_val_bound : b.1 (t - algebraMap L Ω c) ≤ 1 := by
      by_contra hgt
      have : 0 < Real.log (b.1 (t - algebraMap L Ω c)) :=
        Real.log_pos (by exact_mod_cast not_le.mp hgt)
      simp only [neg_log] at hc'
      linarith
    have hcle : b.1 (algebraMap L Ω c) ≤ 1 := by
      by_cases h0 : c = 0
      · simp [h0]
      · rw [b.2.1 c h0]
    have hle : b.1 t ≤ 1 := by
      exact (congrArg b.1 (sub_add_cancel t (algebraMap L Ω c)).symm).le.trans
        ((b.1.map_add _ _).trans (max_le padic_val_bound hcle))
    have hlg : 0 ≤ neg_log (b.1 t) := by
      simp only [neg_log, neg_nonneg]
      exact Real.log_nonpos (NNReal.coe_nonneg _) (by exact_mod_cast hle)
    rw [min_eq_left hlg]
    linarith

end bounded_height_framework.reduced_basis_valuation
