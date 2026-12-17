module
public import Proofs.newform_cusp_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma one_is_strict_period (N : ℕ) :
    (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  simp

private lemma cuspForm_qParam_hasSum {N : ℕ} (f : CuspForm (Gamma0 N) 2) (a : ℕ → ℤ)
    (hf : coeffs_match_qexpansion f a) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (a m : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f τ) := by
  have h1 := one_is_strict_period N
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hf' : ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ) := hf
  simpa [hf'] using ModularForm.hasSum_qExpansion f one_pos h1 τ

private lemma cusp_form_unique_by_coefficients {M N : ℕ} (f : CuspForm (Gamma0 M) 2)
    (g : CuspForm (Gamma0 N) 2) (a : ℕ → ℤ) (hf : coeffs_match_qexpansion f a) (hg : coeffs_match_qexpansion g a) (τ : ℍ) :
    f τ = g τ :=
  (cuspForm_qParam_hasSum f a hf τ).unique (cuspForm_qParam_hasSum g a hg τ)

private lemma Atkin_F_atkin_lehner_inv_in_Gamma0 (N : ℕ) : lower_unipotent_matrix_valuation_height_bounds_5_3 N ∈ Gamma0 N := by
  rw [Gamma0_mem]
  simp [lower_unipotent_matrix_valuation_height_bounds_5_3]

private lemma cusp_form_invariance_under_translation {M p : ℕ} (hM : 1 ≤ M) (h_mem_filter_snd : p ∣ M)
    (f : CuspForm (Gamma0 M) 2) (hfr : is_period_function f)
    (hinv : ∀ τ : ℍ, f (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / p) • τ) =
      denom (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / p)) τ ^ (2 : ℤ) * f τ) (τ : ℍ) :
    f ((-(1 / p : ℝ)) +ᵥ τ) = f τ := by
  obtain ⟨w, hw⟩ := hfr
  set c := M / p with hc
  have m_eq_p_c : (M : ℂ) = p * c := by
    rw [hc]; exact_mod_cast (Nat.mul_div_cancel' h_mem_filter_snd).symm
  have hp0 : (p : ℂ) ≠ 0 := by
    rintro h
    have : p = 0 := by exact_mod_cast h
    subst this
    simp at h_mem_filter_snd
    omega
  have omega1_relation : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hz : (τ : ℂ) ≠ 0 := τ.ne_zero
  have h_m_le_z : 0 < ((M : ℂ) * τ).im := by
    simpa using mul_pos (by exact_mod_cast (by omega : 0 < M)) τ.im_pos
  have hu : 0 < (-((M : ℂ) * τ))⁻¹.im := by
    rw [Complex.inv_im, Complex.neg_im, neg_neg]
    exact div_pos h_m_le_z (Complex.normSq_pos.mpr (neg_ne_zero.mpr (by
      intro h; rw [h] at h_m_le_z; simp at h_m_le_z)))
  set u : ℍ := UpperHalfPlane.mk _ hu
  have h_u_def : (u : ℂ) = (-((M : ℂ) * τ))⁻¹ := rfl
  have hden : denom (lower_unipotent_matrix_valuation_height_bounds_5_3 c) u = c * u + 1 := by
    have h1 : (lower_unipotent_matrix_valuation_height_bounds_5_3 c : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = c := by simp [lower_unipotent_matrix_valuation_height_bounds_5_3]
    have h2 : (lower_unipotent_matrix_valuation_height_bounds_5_3 c : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by simp [lower_unipotent_matrix_valuation_height_bounds_5_3]
    simp [denom, h1, h2]
  have h_poly_coeff_nonneg : (c : ℂ) * u + 1 ≠ 0 := hden ▸ denom_ne_zero _ u
  have h_update_preserves_bound : ((lower_unipotent_matrix_valuation_height_bounds_5_3 c • u : ℍ) : ℂ) = u / (c * u + 1) := by
    rw [coe_specialLinearGroup_apply]
    simp [lower_unipotent_matrix_valuation_height_bounds_5_3]
  set v : ℍ := (-(1 / p : ℝ)) +ᵥ τ with v_def_x
  have v_eq_tau_sub : (v : ℂ) = τ - 1 / p := by
    rw [v_def_x, coe_vadd]; push_cast; ring
  have cons_le_sum_pairs : (v : ℂ) ≠ 0 := v.ne_zero
  have h_det_eq : ((c : ℂ) * u + 1) * τ = v := by
    rw [v_eq_tau_sub, h_u_def]
    field_simp
    rw [m_eq_p_c]
    field_simp
    ring
  have weighted_summable_submodule : f u = (w : ℤ) * M * (τ : ℂ) ^ 2 * f τ := hw τ u (by
    rw [h_u_def]; field_simp)
  have zmod_two : f (lower_unipotent_matrix_valuation_height_bounds_5_3 c • u) = (w : ℤ) * M * (v : ℂ) ^ 2 * f v := hw v _ (by
    rw [h_update_preserves_bound, ← h_det_eq]
    calc (M : ℂ) * (((c : ℂ) * u + 1) * τ) * (u / ((c : ℂ) * u + 1)) = M * τ * u := by
          field_simp
      _ = -1 := by rw [h_u_def]; field_simp)
  have S : f (lower_unipotent_matrix_valuation_height_bounds_5_3 c • u) = ((c : ℂ) * u + 1) ^ 2 * f u := by
    rw [hinv u, hden]; norm_cast
  have hw0 : ((w : ℤ) : ℂ) ≠ 0 := by exact_mod_cast w.ne_zero
  have key : ((w : ℤ) * M * (v : ℂ) ^ 2) * f v = ((w : ℤ) * M * (v : ℂ) ^ 2) * f τ := by
    rw [← zmod_two, S, weighted_summable_submodule, ← h_det_eq]; ring
  exact mul_left_cancel₀ (by simp [hw0, omega1_relation, cons_le_sum_pairs]) key

theorem nonzero_leading_coeff_implies_newform_valuation_height_bounds_5_3 : nonzero_leading_coeff_implies_newform_valuation_height_bounds_5_2 := by
  intro M f a hM bilinear_form_add_left_pointwise_product_bilinear_shift imaginary_part_inequality hfr
  refine ⟨hM, ⟨f, bilinear_form_add_left_pointwise_product_bilinear_shift⟩, fun p hp h_mem_filter_snd ⟨g, hga⟩ ↦ ?_⟩
  have hinv : ∀ τ : ℍ, f (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / p) • τ) =
      denom (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / p)) τ ^ (2 : ℤ) * f τ := fun τ ↦ by
    rw [cusp_form_unique_by_coefficients f g a bilinear_form_add_left_pointwise_product_bilinear_shift hga, cusp_form_unique_by_coefficients f g a bilinear_form_add_left_pointwise_product_bilinear_shift hga]
    exact SlashInvariantForm.slash_action_eqn_SL'' g (Atkin_F_atkin_lehner_inv_in_Gamma0 _) τ
  have hper : ∀ τ : ℍ, f ((1 / p : ℝ) +ᵥ τ) = f τ := fun τ ↦ by
    have := cusp_form_invariance_under_translation hM h_mem_filter_snd f hfr hinv ((1 / p : ℝ) +ᵥ τ)
    rw [vadd_vadd, neg_add_cancel, zero_vadd] at this
    exact this.symm
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / p) with hζ
  have hq : ∀ τ : ℍ, Function.Periodic.qParam 1 ((((1 / p : ℝ) +ᵥ τ : ℍ)) : ℂ) =
      ζ * Function.Periodic.qParam 1 (τ : ℂ) := fun τ ↦ by
    rw [coe_vadd, hζ, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ ((a m : ℂ) * ζ ^ m) •
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (f τ) := fun τ ↦ by
    have := cuspForm_qParam_hasSum f a bilinear_form_add_left_pointwise_product_bilinear_shift ((1 / p : ℝ) +ᵥ τ)
    rw [hper, hq] at this
    convert this using 2 with m
    rw [smul_eq_mul, mul_pow]
    ring
  have h1 := ModularFormClass.qExpansion_coeff_unique one_pos
    (one_is_strict_period M) hsum 1
  rw [bilinear_form_add_left_pointwise_product_bilinear_shift 1, pow_one] at h1
  have hζ1 : ζ = 1 := by
    have ha : (a 1 : ℂ) ≠ 0 := by exact_mod_cast imaginary_part_inequality
    exact mul_left_cancel₀ ha (h1.trans (mul_one _).symm)
  exact (Complex.isPrimitiveRoot_exp p hp.ne_zero).ne_one hp.one_lt hζ1

end valuation_height_bounds_4
