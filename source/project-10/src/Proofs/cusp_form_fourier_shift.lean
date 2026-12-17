module
public import Proofs.newform_cusp_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane CongruenceSubgroup ModularForm Complex
open scoped MatrixGroups ModularForm Manifold

private noncomputable def cusp_form_shift (F : ℍ → ℂ) (h : ℕ) (j : ℤ) : ℍ → ℂ :=
  fun τ ↦ F (((j : ℝ) / h) +ᵥ τ)

private lemma cusp_form_weight2_transform {M : ℕ} (f : CuspForm (Gamma0 M) 2) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 M) (τ : ℍ) : f (g • τ) = f τ * denom g τ ^ 2 := by
  have h1 : (⇑f ∣[(2 : ℤ)] g) = ⇑f := by
    rw [SL_slash]
    exact SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hg)
  have h2 := congrFun h1 τ
  rw [SL_slash_apply] at h2
  have h3 : denom g τ ≠ 0 := denom_ne_zero _ _
  rw [← h2, mul_assoc, ← zpow_natCast, ← zpow_add₀ h3]
  simp

private lemma cusp_form_shift_mod_h_eq {M h : ℕ} [NeZero h] (f : CuspForm (Gamma0 M) 2) {j j' : ℤ}
    (hj : (j : ZMod h) = j') : cusp_form_shift f h j = cusp_form_shift f h j' := by
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hj
  have hh : (h : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  have hT : ModularGroup.T ^ t ∈ Gamma0 M := by
    rw [Gamma0_mem, ModularGroup.coe_T_zpow]
    simp
  funext τ
  have key : ((j' : ℝ) / h) +ᵥ τ = ModularGroup.T ^ t • (((j : ℝ) / h) +ᵥ τ) := by
    rw [modular_T_zpow_smul, vadd_vadd]
    congr 1
    have : (j' : ℝ) = j + h * t := by exact_mod_cast (by linarith [ht] : j' = j + h * t)
    rw [this]
    field_simp
    ring
  simp only [cusp_form_shift]
  rw [key, cusp_form_weight2_transform f hT, ModularGroup.denom_apply, ModularGroup.coe_T_zpow]
  simp

private lemma slash_transform_cusp_form_coeff {M h m : ℕ} (hM : M = h ^ 2 * m) (hh : h ≠ 0)
    (f : CuspForm (Gamma0 M) 2) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 M) (j : ℤ) :
    cusp_form_shift f h j ∣[(2 : ℤ)] g = cusp_form_shift f h (j * g 1 1 ^ 2) := by
  obtain ⟨c₀, hc⟩ : (M : ℤ) ∣ g 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  rw [hM] at hc
  push_cast at hc
  have det_bound_divisibility : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  rw [hc] at det_bound_divisibility
  let g' : SL(2, ℤ) := ⟨!![g 0 0 + h * m * c₀ * j,
    g 0 1 - g 1 1 * j * g 0 1 * h * m * c₀ - m * c₀ * j * (j * g 1 1 ^ 2);
    h ^ 2 * m * c₀, g 1 1 - h * m * c₀ * (j * g 1 1 ^ 2)], by
      rw [Matrix.det_fin_two_of]
      linear_combination (1 - h * m * c₀ * j * g 1 1) * det_bound_divisibility⟩
  have hg' : g' ∈ Gamma0 M := by
    rw [Gamma0_mem]
    simp only [g', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hM]
    push_cast
    rw [show ((h : ZMod (h ^ 2 * m)) ^ 2 * m * c₀) = ((h ^ 2 * m : ℕ) : ZMod (h ^ 2 * m)) * c₀ by
      push_cast; ring, ZMod.natCast_self, zero_mul]
  funext τ
  have h_upper_bound_2 : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh
  have hD : denom g τ ≠ 0 := denom_ne_zero _ _
  have h_det_map : ((g 0 0 : ℤ) : ℂ) * (g 1 1 : ℤ) - (g 0 1 : ℤ) * (h ^ 2 * m * c₀) = 1 := by
    exact_mod_cast det_bound_divisibility
  have h_witness_41 : ((g 1 0 : ℤ) : ℂ) = h ^ 2 * m * c₀ := by exact_mod_cast hc
  have existence_special_eigenvector : ((j : ℝ) / h) +ᵥ (g • τ) = g' • ((((j * g 1 1 ^ 2 : ℤ) : ℝ) / h) +ᵥ τ) := by
    apply UpperHalfPlane.ext
    rw [coe_vadd, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply, coe_vadd]
    rw [ModularGroup.denom_apply] at hD
    simp only [g', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one, algebraMap_int_eq,
      eq_intCast] at hD ⊢
    push_cast at hD ⊢
    rw [h_witness_41] at hD ⊢
    have hD' : (h : ℂ) ^ 2 * m * c₀ * ((j * g 1 1 ^ 2 : ℂ) / h + τ) +
        (g 1 1 - h * m * c₀ * (j * g 1 1 ^ 2)) = h ^ 2 * m * c₀ * τ + g 1 1 := by
      field_simp
      ring
    rw [hD', eq_div_iff hD, add_mul, div_mul_cancel₀ _ hD]
    field_simp
    linear_combination (-(j : ℂ) * (g 1 1 : ℤ)) * h_det_map
  have hden : denom g' ((((j * g 1 1 ^ 2 : ℤ) : ℝ) / h) +ᵥ τ) = denom g τ := by
    rw [ModularGroup.denom_apply, ModularGroup.denom_apply, coe_vadd]
    simp only [g', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    rw [h_witness_41]
    field_simp
    ring
  rw [SL_slash_apply]
  simp only [cusp_form_shift]
  rw [existence_special_eigenvector, cusp_form_weight2_transform f hg', hden, mul_assoc, ← zpow_natCast, ← zpow_add₀ hD]
  simp

private lemma std_add_char_eq_exp (h : ℕ) [NeZero h] (n : ℕ) :
    ZMod.stdAddChar (n : ZMod h) = cexp (2 * Real.pi * Complex.I * n / h) := by
  simpa using ZMod.stdAddChar_coe (N := h) (n : ℤ)

private lemma qParam_shift_addChar (s : ℝ) (τ : ℍ) (n : ℕ) :
    Function.Periodic.qParam 1 ((s +ᵥ τ : ℍ) : ℂ) ^ n =
      cexp (2 * Real.pi * Complex.I * n * s) * Function.Periodic.qParam 1 (τ : ℂ) ^ n := by
  simp only [Function.Periodic.qParam, coe_vadd, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma twisted_sum_shift_by_one_over_h (a : ℕ → ℤ) (h : ℕ) [NeZero h] (x : ZMod h) (τ : ℍ) :
    residue_class_q_series a h x (((1 : ℝ) / h) +ᵥ τ) = ZMod.stdAddChar x * residue_class_q_series a h x τ := by
  simp only [residue_class_q_series]
  rw [← tsum_mul_left]
  congr 1
  funext n
  split_ifs with hn
  · rw [qParam_shift_addChar, ← hn, std_add_char_eq_exp]
    push_cast
    ring_nf
  · simp

private lemma twisted_sum_as_fourier_expansion {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM : 1 ≤ M)
    (f : CuspForm (Gamma0 M) 2) (hf : coeffs_match_qexpansion f a) (x : ZMod h) :
    residue_class_q_series a h x = fun τ ↦ (h : ℂ)⁻¹ *
      ∑ i : ZMod h, ZMod.stdAddChar (-(x * i)) * cusp_form_shift f h (i.val : ℤ) τ := by
  have : NeZero M := ⟨by omega⟩
  have hsum : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n)
      (f τ) := by
    intro τ
    have := ModularForm.hasSum_qExpansion (h := 1) f one_pos (by simp) τ
    simpa [hf _] using this
  have hshift : ∀ (τ : ℍ) (i : ZMod h), HasSum (fun n : ℕ ↦
      (a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n * ZMod.stdAddChar ((n : ZMod h) * i))
      (cusp_form_shift f h (i.val : ℤ) τ) := by
    intro τ i
    convert hsum ((((i.val : ℤ) : ℝ) / h) +ᵥ τ) using 1
    swap
    · rfl
    funext n
    have hc : ZMod.stdAddChar ((n : ZMod h) * i) =
        cexp (2 * Real.pi * Complex.I * ((n * i.val : ℕ) : ℂ) / h) := by
      rw [← std_add_char_eq_exp]
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [qParam_shift_addChar, hc]
    have he : cexp (2 * Real.pi * Complex.I * ((n * i.val : ℕ) : ℂ) / h) =
        cexp (2 * Real.pi * Complex.I * n * ((((i.val : ℤ) : ℝ) / h : ℝ) : ℂ)) := by
      congr 1
      push_cast
      ring
    rw [he]
    ring
  funext τ
  have h_sum_bound_8 := (hasSum_sum (fun i (_ : i ∈ Finset.univ) ↦
    (hshift τ i).mul_left (ZMod.stdAddChar (-(x * i))))).mul_left (h : ℂ)⁻¹
  simp only [residue_class_q_series]
  refine HasSum.tsum_eq ?_
  convert h_sum_bound_8 using 1
  funext n
  have hchar : ∑ i : ZMod h, ZMod.stdAddChar (-(x * i)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n * ZMod.stdAddChar ((n : ZMod h) * i)) =
      (a n : ℂ) * Function.Periodic.qParam 1 (τ : ℂ) ^ n *
        ∑ i : ZMod h, ZMod.stdAddChar (i * ((n : ZMod h) - x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring_nf
  rw [hchar, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar h), ZMod.card]
  have hh : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  by_cases hn : (n : ZMod h) = x
  · simp [hn]
    field_simp
  · simp [hn, sub_eq_zero]

private lemma twisted_sum_slash_gamma0 {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM1 : 1 ≤ M) (hM : h ^ 2 ∣ M)
    (hf : has_modular_coefficients a M) (x : ZMod h) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 M) :
    residue_class_q_series a h x ∣[(2 : ℤ)] g = residue_class_q_series a h ((g 0 0 : ZMod h) ^ 2 * x) := by
  obtain ⟨f, bilinear_form_add_left_pointwise_product_bilinear_shift⟩ := hf
  obtain ⟨m, hm⟩ := hM
  have hh : h ≠ 0 := NeZero.ne h
  have block_sign_matrix : (g 0 0 : ZMod h) * (g 1 1 : ZMod h) = 1 := by
    have det_bound_divisibility : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.det_coe
      rwa [Matrix.det_fin_two] at this
    have hc : (h : ℤ) ∣ g 1 0 := by
      have h0 := (Gamma0_mem.mp hg)
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      exact dvd_trans ⟨h * m, by push_cast [hm]; ring⟩ h0
    have : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ZMod h) = 1 := by rw [det_bound_divisibility]; simp
    push_cast at this
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc] at this
    simpa using this
  have key : ∀ j : ℤ, ∀ τ : ℍ, cusp_form_shift f h j (g • τ) * denom g τ ^ (-(2 : ℤ)) =
      cusp_form_shift f h (j * g 1 1 ^ 2) τ := by
    intro j τ
    have := congrFun (slash_transform_cusp_form_coeff hm hh f hg j) τ
    rwa [SL_slash_apply] at this
  funext τ
  rw [SL_slash_apply, twisted_sum_as_fourier_expansion hM1 f bilinear_form_add_left_pointwise_product_bilinear_shift, twisted_sum_as_fourier_expansion hM1 f bilinear_form_add_left_pointwise_product_bilinear_shift]
  simp only [Finset.mul_sum, Finset.sum_mul]
  let D : (ZMod h)ˣ := ⟨(g 1 1 : ZMod h) ^ 2, (g 0 0 : ZMod h) ^ 2,
    by rw [← mul_pow, mul_comm, block_sign_matrix, one_pow], by rw [← mul_pow, block_sign_matrix, one_pow]⟩
  refine Fintype.sum_equiv (Units.mulRight D) _ _ (fun i ↦ ?_)
  rw [mul_assoc, mul_assoc, key, cusp_form_shift_mod_h_eq f (j' := ((i * (g 1 1 : ZMod h) ^ 2).val : ℤ))
    (by simp)]
  simp only [Units.mulRight_apply, D]
  congr 3
  linear_combination (x * i * ((g 0 0 : ZMod h) * (g 1 1 : ZMod h) + 1)) * block_sign_matrix

private lemma sl2z_action_as_mobius (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) := by
  rw [coe_specialLinearGroup_apply]
  simp

private lemma denom_eq_bottom_row (g : SL(2, ℤ)) (z : ℂ) : denom g z = (g 1 0 : ℂ) * z + g 1 1 := by
  simp [denom]

private lemma mobius_shift_identity (K H m z : ℂ) (hH : H ≠ 0) (hD : K * H ^ 2 * m * z + 1 ≠ 0)
    (hE : K * H ^ 2 * m * (z + 1 / H) + 1 ≠ 0) :
    (z + 1 / H) / (K * H ^ 2 * m * (z + 1 / H) + 1) =
      1 / H + ((1 - K * H * m + K ^ 2 * H ^ 2 * m ^ 2) * (z / (K * H ^ 2 * m * z + 1)) + -(K * m)) /
        (-(K ^ 2 * H ^ 3 * m ^ 2) * (z / (K * H ^ 2 * m * z + 1)) + (1 + K * H * m)) := by
  have hW : -(K ^ 2 * H ^ 3 * m ^ 2) * (z / (K * H ^ 2 * m * z + 1)) + (1 + K * H * m) =
      (K * H ^ 2 * m * (z + 1 / H) + 1) / (K * H ^ 2 * m * z + 1) := by
    field_simp
    ring
  rw [hW, div_div_eq_mul_div, add_mul, mul_assoc (1 - K * H * m + K ^ 2 * H ^ 2 * m ^ 2),
    div_mul_cancel₀ z hD,
    div_add_div _ _ hH hE, div_eq_div_iff hE (mul_ne_zero hH hE)]
  field_simp
  ring

private lemma denom_factorization_identity (K H m z : ℂ) (hH : H ≠ 0) (hD : K * H ^ 2 * m * z + 1 ≠ 0) :
    K * H ^ 2 * m * (z + 1 / H) + 1 =
      (-(K ^ 2 * H ^ 3 * m ^ 2) * (z / (K * H ^ 2 * m * z + 1)) + (1 + K * H * m)) *
        (K * H ^ 2 * m * z + 1) := by
  field_simp
  ring

private lemma upper_unipotent_matrix_valuation_height_bounds_5_3 (N : ℕ) :
    (lower_unipotent_matrix_valuation_height_bounds_5_3 N : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (N : ℤ), 1] := rfl

private lemma eisenstein_power_mul (N k : ℕ) : lower_unipotent_matrix_valuation_height_bounds_5_3 N ^ k = lower_unipotent_matrix_valuation_height_bounds_5_3 (k * N) := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp [upper_unipotent_matrix_valuation_height_bounds_5_3]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [upper_unipotent_matrix_valuation_height_bounds_5_3, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two]
    ring

private lemma conjugate_preserves_gamma0_and_diagonal {M h : ℕ} [NeZero h] (hM : h ^ 3 ∣ M) {g : SL(2, ℤ)}
    (hg : g ∈ Gamma0 M) (k : ZMod h) :
    lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ k.val * g *
        (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ (((g 0 0 : ZMod h) ^ 2 * k).val))⁻¹ ∈ Gamma0 M ∧
      (((lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ k.val * g *
        (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ (((g 0 0 : ZMod h) ^ 2 * k).val))⁻¹) 0 0 : ℤ) : ZMod h) =
        (g 0 0 : ZMod h) := by
  obtain ⟨m, rfl⟩ := hM
  have hh : h ≠ 0 := NeZero.ne h
  have hN : h ^ 3 * m / h = h ^ 2 * m := by
    rw [show h ^ 3 * m = h * (h ^ 2 * m) by ring]
    exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)
  rw [hN]
  set k' := ((g 0 0 : ZMod h) ^ 2 * k).val with hk'
  have det_bound_divisibility : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  obtain ⟨c₀, hc⟩ : ((h ^ 3 * m : ℕ) : ℤ) ∣ g 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hg)
  have h0 : ((h : ℕ) : ZMod h) = 0 := ZMod.natCast_self h
  have hd : (g 0 0 : ZMod h) * (g 1 1 : ZMod h) = 1 := by
    have : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ZMod h) = 1 := by rw [det_bound_divisibility]; simp
    rw [hc] at this
    push_cast at this
    simpa [h0] using this
  have v_le_bound_expr : ((h : ℕ) : ℤ) ∣ (k.val : ℤ) * g 0 0 - (k' : ℤ) * g 1 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hk', ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    linear_combination (-(k * (g 0 0 : ZMod h))) * hd
  obtain ⟨e, he⟩ := v_le_bound_expr
  simp only [eisenstein_power_mul, Gamma0_mem]
  constructor
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨e + c₀ - k.val * k' * h * m * g 0 1, ?_⟩
    simp [upper_unipotent_matrix_valuation_height_bounds_5_3, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.vecMul, dotProduct]
    simp only [ZMod.natCast_val] at he
    push_cast at hc
    linear_combination ((h : ℤ) ^ 2 * m) * he + hc
  · simp [upper_unipotent_matrix_valuation_height_bounds_5_3, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.vecMul, dotProduct]

private def conjugation_matrix_valuation_height_bounds_5 (h m k : ℤ) : SL(2, ℤ) :=
  ⟨!![1 - k * h * m + k ^ 2 * h ^ 2 * m ^ 2, -(k * m); -(k ^ 2 * h ^ 3 * m ^ 2), 1 + k * h * m],
    by simp [Matrix.det_fin_two]; ring⟩

private lemma twisted_sum_slash_unipotent_shift {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM1 : 1 ≤ M) (hM : h ^ 3 ∣ M)
    (hf : has_modular_coefficients a M) (x : ZMod h) (k : ℕ) (τ : ℍ) :
    (residue_class_q_series a h x ∣[(2 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ k)) (((1 : ℝ) / h) +ᵥ τ) =
      ZMod.stdAddChar x * (residue_class_q_series a h x ∣[(2 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ k)) τ := by
  have hM2 : h ^ 2 ∣ M := dvd_trans (pow_dvd_pow h (by norm_num)) hM
  obtain ⟨m, rfl⟩ := hM
  have hh : h ≠ 0 := NeZero.ne h
  have hN : h ^ 3 * m / h = h ^ 2 * m := by
    rw [show h ^ 3 * m = h * (h ^ 2 * m) by ring]
    exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)
  rw [hN, eisenstein_power_mul]
  set γ := lower_unipotent_matrix_valuation_height_bounds_5_3 (k * (h ^ 2 * m)) with hγ
  set w := conjugation_matrix_valuation_height_bounds_5 h m k with hw
  have h_bound_result_2 : w ∈ Gamma0 (h ^ 3 * m) := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨-((k : ℤ) ^ 2 * m), by simp [w, conjugation_matrix_valuation_height_bounds_5]; ring⟩
  have hw0 : ((w 0 0 : ℤ) : ZMod h) = 1 := by
    simp [w, conjugation_matrix_valuation_height_bounds_5]
  have h_choose_r : ∀ y : ℍ, residue_class_q_series a h x (w • y) = residue_class_q_series a h x y * denom w y ^ 2 := by
    intro y
    have := congrFun (twisted_sum_slash_gamma0 hM1 hM2 hf x h_bound_result_2) y
    rw [hw0, one_pow, one_mul, SL_slash_apply] at this
    have hd := denom_ne_zero w y
    rw [← this, mul_assoc, ← zpow_natCast, ← zpow_add₀ hd]
    norm_num
  have hγ' : ∀ i j, (γ i j : ℂ) = ((!![1, 0; ((k * (h ^ 2 * m) : ℕ) : ℤ), 1] :
      Matrix (Fin 2) (Fin 2) ℤ) i j : ℂ) := fun i j ↦ by rw [hγ, upper_unipotent_matrix_valuation_height_bounds_5_3]
  have hw' : ∀ i j, (w i j : ℂ) = ((!![1 - k * h * m + k ^ 2 * h ^ 2 * m ^ 2, -(k * m);
      -(k ^ 2 * h ^ 3 * m ^ 2), 1 + k * h * m] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℂ) :=
    fun i j ↦ rfl
  have hH : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh
  have hD : (k : ℂ) * h ^ 2 * m * τ + 1 ≠ 0 := by
    have := denom_ne_zero γ τ
    rw [denom_eq_bottom_row, hγ', hγ'] at this
    simpa [mul_assoc] using this
  have hE : (k : ℂ) * h ^ 2 * m * ((τ : ℂ) + 1 / h) + 1 ≠ 0 := by
    have := denom_ne_zero γ (((1 : ℝ) / h) +ᵥ τ)
    rw [denom_eq_bottom_row, hγ', hγ', coe_vadd] at this
    simpa [mul_assoc, add_comm] using this
  have hden : denom γ (((1 : ℝ) / h) +ᵥ τ) = denom w ((γ • τ : ℍ) : ℂ) * denom γ τ := by
    rw [denom_eq_bottom_row, denom_eq_bottom_row, denom_eq_bottom_row, sl2z_action_as_mobius, coe_vadd]
    simp only [hγ', hw']
    have := denom_factorization_identity k h m τ hH hD
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at this ⊢
    push_cast at this ⊢
    linear_combination this
  have existence_special_eigenvector : γ • (((1 : ℝ) / h) +ᵥ τ) = ((1 : ℝ) / h) +ᵥ (w • (γ • τ)) := by
    apply UpperHalfPlane.ext
    rw [sl2z_action_as_mobius, coe_vadd, coe_vadd, sl2z_action_as_mobius, sl2z_action_as_mobius]
    simp only [hγ', hw', Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    push_cast
    have := mobius_shift_identity k h m τ hH hD hE
    linear_combination this
  rw [SL_slash_apply, SL_slash_apply, existence_special_eigenvector, twisted_sum_shift_by_one_over_h, h_choose_r, hden]
  have h1 := denom_ne_zero γ τ
  have h2 := denom_ne_zero w (γ • τ)
  simp only [zpow_neg, zpow_two, mul_inv]
  field_simp

private def is_cusp_form_like (φ : ℍ → ℂ) : Prop :=
  MDiff φ ∧ ∀ g : SL(2, ℤ), IsZeroAtImInfty (φ ∣[(2 : ℤ)] g)

private lemma cusp_form_sl2_action_preserves_property {M : ℕ} [NeZero M] (f : CuspForm (Gamma1 M) 2)
    (γ : SL(2, ℤ)) : is_cusp_form_like (⇑f ∣[(2 : ℤ)] γ) := by
  refine ⟨?_, fun g ↦ ?_⟩
  · rw [← CuspForm.coe_translate]
    exact ModularFormClass.holo _
  · rw [← SlashAction.slash_mul]
    exact CuspFormClass.zero_at_infty_slash f _

private lemma finset_sum_preserves_property_valuation_height_bounds_5_3 {ι : Type*} (s : Finset ι) (φ : ι → ℍ → ℂ)
    (hφ : ∀ i ∈ s, is_cusp_form_like (φ i)) : is_cusp_form_like (∑ i ∈ s, φ i) := by
  refine Finset.sum_induction φ is_cusp_form_like (fun u v hu boolean_component_weight ↦ ⟨hu.1.add boolean_component_weight.1, fun g ↦ ?_⟩)
    ⟨?_, fun g ↦ ?_⟩ hφ
  · rw [SlashAction.add_slash]
    exact (hu.2 g).add (boolean_component_weight.2 g)
  · exact mdifferentiable_const
  · rw [SlashAction.zero_slash]
    exact Filter.zero_zeroAtFilter _

private lemma scalar_mult_preserves_property_valuation_height_bounds_5 {φ : ℍ → ℂ} (c : ℂ) (hφ : is_cusp_form_like φ) :
    is_cusp_form_like (c • φ) :=
  ⟨hφ.1.const_smul c, fun g ↦ by rw [SL_smul_slash]; exact (hφ.2 g).smul c⟩

private lemma qexp_coeff_vanishing {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM1 : 1 ≤ M) (hM : h ^ 3 ∣ M)
    (hres : residue_class_series_is_cusp_form) (hf : has_modular_coefficients a M) (x : ZMod h) (k n : ℕ)
    (hn : (n : ZMod h) ≠ x) :
    (qExpansion 1 (residue_class_q_series a h x ∣[(2 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ k))).coeff n = 0 := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨g, hg⟩ := hres a M h x hM1 (dvd_trans (pow_dvd_pow h (by norm_num)) hM) hf
  set G := residue_class_q_series a h x ∣[(2 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ k) with hG
  have h_aeval_ne_zero : is_cusp_form_like G := by rw [hG, ← hg]; exact cusp_form_sl2_action_preserves_property g _
  have non_splitting_chain : MDiff G := h_aeval_ne_zero.1
  have hbdd : IsBoundedAtImInfty G := by
    have := h_aeval_ne_zero.2 1
    rw [SlashAction.slash_one] at this
    exact this.boundedAtFilter
  have reduce_polynomial_identity_to_S : ∀ (j : ℕ) (τ : ℍ),
      G (((j : ℝ) / h) +ᵥ τ) = ZMod.stdAddChar x ^ j * G τ := by
    intro j
    induction j with
    | zero => intro τ; simp
    | succ j ih =>
      intro τ
      have e : (((j + 1 : ℕ) : ℝ) / h) +ᵥ τ = ((1 : ℝ) / h) +ᵥ (((j : ℝ) / h) +ᵥ τ) := by
        rw [vadd_vadd]; congr 1; push_cast; ring
      rw [e, hG, twisted_sum_slash_unipotent_shift hM1 hM hf x k, ← hG, ih, pow_succ]; ring
  have height_bound_with_discriminant_height_and_lattice_definitions : (h : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne h
  have hper : Function.Periodic (G ∘ ofComplex) 1 := by
    refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
    have := reduce_polynomial_identity_to_S h τ
    rw [div_self height_bound_with_discriminant_height_and_lattice_definitions, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one, one_mul] at this
    exact this
  have hsum := fun τ : ℍ ↦ hasSum_qExpansion (f := G) one_pos hper non_splitting_chain hbdd τ
  set c := fun m : ℕ ↦ (qExpansion 1 G).coeff m
  have hq : ∀ τ : ℍ, Function.Periodic.qParam 1 (((1 : ℝ) / h +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 τ * ZMod.stdAddChar (1 : ZMod h) := by
    intro τ
    have := ZMod.stdAddChar_coe (N := h) 1
    push_cast at this
    rw [this, Function.Periodic.qParam, Function.Periodic.qParam, ← Complex.exp_add,
      UpperHalfPlane.coe_vadd]
    congr 1
    push_cast
    ring
  have hsum' : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (ZMod.stdAddChar (-x) * ZMod.stdAddChar (m : ZMod h) *
      c m) • Function.Periodic.qParam 1 τ ^ m) (G τ) := by
    intro τ
    have h1 := (hsum ((1 : ℝ) / h +ᵥ τ)).mul_left (ZMod.stdAddChar (-x))
    have h2 : ZMod.stdAddChar (-x) * G ((1 : ℝ) / h +ᵥ τ) = G τ := by
      have := reduce_polynomial_identity_to_S 1 τ
      rw [Nat.cast_one, pow_one] at this
      rw [this, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one,
        one_mul]
    rw [h2] at h1
    convert h1 using 2 with m
    rw [hq, mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, smul_eq_mul,
      smul_eq_mul]
    ring
  have h_analytic_eval := analyticAt_cuspFunction_zero one_pos hper non_splitting_chain hbdd
  have h1 := (hasFPowerSeriesOnBall_cuspFunction one_pos h_analytic_eval hsum').hasFPowerSeriesAt
  have h2 := (hasFPowerSeriesOnBall_cuspFunction one_pos h_analytic_eval hsum).hasFPowerSeriesAt
  have huniq : ZMod.stdAddChar (-x) * ZMod.stdAddChar (n : ZMod h) * c n = c n := by
    simpa using congr_arg (FormalMultilinearSeries.coeff · n) (h1.eq_formalMultilinearSeries h2)
  have kernel_nonzero : ZMod.stdAddChar (-x) * ZMod.stdAddChar (n : ZMod h) ≠ 1 := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := h)),
      Ne, ZMod.injective_stdAddChar.eq_iff]
    intro h0
    exact hn (by linear_combination h0)
  have : (ZMod.stdAddChar (-x) * ZMod.stdAddChar (n : ZMod h) - 1) * c n = 0 := by
    rw [sub_mul, one_mul, huniq, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr kernel_nonzero)

private lemma satisfies_property_valuation_height_bounds_5 {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM1 : 1 ≤ M) (hM : h ^ 3 ∣ M)
    (hres : residue_class_series_is_cusp_form) (hf : has_modular_coefficients a M) (t : ZMod h) :
    is_cusp_form_like (twisted_residue_class_cusp_form a M h t) := by
  have : NeZero M := ⟨by omega⟩
  unfold twisted_residue_class_cusp_form
  refine finset_sum_preserves_property_valuation_height_bounds_5_3 _ _ fun x _ ↦ finset_sum_preserves_property_valuation_height_bounds_5_3 _ _ fun k _ ↦
    scalar_mult_preserves_property_valuation_height_bounds_5 _ ?_
  obtain ⟨g, hg⟩ := hres a M h x hM1 (dvd_trans (pow_dvd_pow h (by norm_num)) hM) hf
  rw [← hg]
  exact cusp_form_sl2_action_preserves_property g _

private lemma gamma0_invariant {a : ℕ → ℤ} {M h : ℕ} [NeZero h] (hM1 : 1 ≤ M) (hM : h ^ 3 ∣ M)
    (hf : has_modular_coefficients a M) (t : ZMod h) {g : SL(2, ℤ)} (hg : g ∈ Gamma0 M) :
    twisted_residue_class_cusp_form a M h t ∣[(2 : ℤ)] g = twisted_residue_class_cusp_form a M h t := by
  have hM2 : h ^ 2 ∣ M := dvd_trans (pow_dvd_pow h (by norm_num)) hM
  have block_sign_matrix : (g 0 0 : ZMod h) * (g 1 1 : ZMod h) = 1 := by
    have det_bound_divisibility : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have := g.det_coe
      rwa [Matrix.det_fin_two] at this
    have hc : (h : ℤ) ∣ g 1 0 := by
      have h0 := (Gamma0_mem.mp hg)
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      exact dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans (dvd_pow_self h (by norm_num)) hM)) h0
    have : ((g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℤ) : ZMod h) = 1 := by rw [det_bound_divisibility]; simp
    push_cast at this
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hc] at this
    simpa using this
  set A : (ZMod h)ˣ := ⟨(g 0 0 : ZMod h) ^ 2, (g 1 1 : ZMod h) ^ 2,
    by rw [← mul_pow, block_sign_matrix, one_pow], by rw [← mul_pow, mul_comm, block_sign_matrix, one_pow]⟩ with hA
  have term : ∀ (x : (ZMod h)ˣ) (k : ZMod h),
      (residue_class_q_series a h x ∣[(2 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ k.val)) ∣[(2 : ℤ)] g =
        residue_class_q_series a h ((A * x : (ZMod h)ˣ) : ZMod h) ∣[(2 : ℤ)]
          (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ (((A : ZMod h) * k).val)) := by
    intro x k
    obtain ⟨hmem, h_val_bound_6⟩ := conjugate_preserves_gamma0_and_diagonal hM hg k
    set v := lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h)
    set epsilon_choice_satisfies_compatible := v ^ k.val * g * (v ^ (((g 0 0 : ZMod h) ^ 2 * k).val))⁻¹
    have H_product_rule : v ^ k.val * g = epsilon_choice_satisfies_compatible * v ^ (((g 0 0 : ZMod h) ^ 2 * k).val) := by
      simp [epsilon_choice_satisfies_compatible]
    rw [← SlashAction.slash_mul, H_product_rule, SlashAction.slash_mul,
      twisted_sum_slash_gamma0 hM1 hM2 hf _ hmem, h_val_bound_6]
    simp [hA]
  unfold twisted_residue_class_cusp_form
  simp only [SlashAction.sum_slash, SL_smul_slash, term]
  refine Fintype.sum_equiv (Equiv.mulLeft A) _ _ (fun x ↦ ?_)
  refine Fintype.sum_equiv (Units.mulLeft A) _ _ (fun k ↦ ?_)
  simp only [Equiv.coe_mulLeft, Units.mulLeft_apply]
  congr 3
  simp only [mul_inv_rev, Units.val_mul]
  rw [mul_comm (A : ZMod h) k]
  have : ((A⁻¹ : (ZMod h)ˣ) : ZMod h) * (A : ZMod h) = 1 := by simp
  have h_poly_coeff_nonneg : (A : ZMod h) = (g 0 0 : ZMod h) ^ 2 := rfl
  rw [h_poly_coeff_nonneg] at this
  linear_combination (t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k) * this

theorem implies_q_expansion_vanishing_valuation_height_bounds_5_3 : implies_q_expansion_vanishing_valuation_height_bounds_5_2 := by
  intro hres a M h _ hM1 hM hf
  refine ⟨fun x k n hn ↦ qexp_coeff_vanishing hM1 hM hres hf x k n hn, fun t ↦ ?_⟩
  have : NeZero M := ⟨by omega⟩
  obtain ⟨gaussians_is_gaussian, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := satisfies_property_valuation_height_bounds_5 hM1 hM hres hf t
  refine ⟨⟨⟨twisted_residue_class_cusp_form a M h t, ?_⟩, gaussians_is_gaussian, ?_⟩, rfl⟩
  · intro γ hγ
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hγ
    exact gamma0_invariant hM1 hM hf t hg
  · intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff'] at hc
    obtain ⟨g, rfl⟩ := hc
    rw [OnePoint.IsZeroAt.smul_iff, OnePoint.isZeroAt_infty_iff]
    exact house_zero_eq_zero_house_function_and_theta_polynomials g

end valuation_height_bounds_4
