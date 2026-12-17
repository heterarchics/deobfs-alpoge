import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private lemma coeff_eq_x (P : valuation_subring_data_reduced_basis_valuation k F) (z f : F) (i : ℤ) :
    (P.transition_sum_vanishes z f).coeff i = P.basis_enum z i f := by
  have hsupp : (Function.support fun i => P.basis_enum z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.to_fin_conversion f, fun j hj => ?_⟩).isPWO
    by_contra hlt
    exact hj (by simp [valuation_subring_data_reduced_basis_valuation.basis_enum, lt_of_not_ge hlt])
  simp only [valuation_subring_data_reduced_basis_valuation.transition_sum_vanishes, hsupp, ↓reduceDIte]

private lemma height_one_valuation_one (hC : valuation_trivial_on_base_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F) : P.to_fin_conversion (1 : F) = 0 := by
  simpa using hC k F P 1 one_ne_zero

private lemma valuation_inv_negates (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F) {a : F}
    (ha : a ≠ 0) : P.to_fin_conversion a⁻¹ = -P.to_fin_conversion a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, height_one_valuation_one hC] at h
  omega

private lemma valuation_neg_symmetry (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F) {a : F}
    (ha : a ≠ 0) : P.to_fin_conversion (-a) = P.to_fin_conversion a := by
  have h1 : P.to_fin_conversion (-1 : F) = 0 := by
    simpa using hC k F P (-1) (neg_ne_zero.mpr one_ne_zero)
  have h := hM k F P (-1) a (neg_ne_zero.mpr one_ne_zero) ha
  rw [neg_one_mul, h1, zero_add] at h
  exact h

private lemma val_one_eq (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F)
    {a : F} {c : k} (h : P.upper_tail_sup 1 (a - algebraMap k F c)) : P.val a = c := by
  have hex : ∃ c : k, P.upper_tail_sup 1 (a - algebraMap k F c) := ⟨c, h⟩
  have hc' := Classical.choose_spec hex
  have frame_derivative_formula : P.val a = Classical.choose hex := by simp only [valuation_subring_data_reduced_basis_valuation.val, hex, ↓reduceDIte]
  rw [frame_derivative_formula]
  set c' := Classical.choose hex
  have hneg : P.upper_tail_sup 1 (-(a - algebraMap k F c)) := by
    rcases h with h | h
    · left; rw [h, neg_zero]
    · by_cases h0 : a - algebraMap k F c = 0
      · left; rw [h0, neg_zero]
      · right; rwa [valuation_neg_symmetry hM hC P h0]
  have hsum := hA k F P 1 _ _ hc' hneg
  have heq : a - algebraMap k F c' + -(a - algebraMap k F c) = algebraMap k F (c - c') := by
    rw [map_sub]; ring
  rw [heq] at hsum
  by_contra kernel_nonzero
  have hd : c - c' ≠ 0 := sub_ne_zero.mpr (Ne.symm kernel_nonzero)
  rcases hsum with h0 | h0
  · exact hd ((map_eq_zero_iff _ (algebraMap k F).injective).mp h0)
  · rw [hC k F P _ hd] at h0
    omega

private lemma valuation_of_scaled_power (hP : valuation_surjective_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F) : P.to_fin_conversion P.frame_K_of_other_place = 1 := by
  have hex := hP k F P
  simp only [valuation_subring_data_reduced_basis_valuation.frame_K_of_other_place, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

private lemma exists_linear_form_evaluating (hE : uniformizer_embedding_laurent) [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1)
    (i : ℤ) (f g : F) (c : k) :
    P.basis_enum z i (f + g) = P.basis_enum z i f + P.basis_enum z i g ∧
      P.basis_enum z i (algebraMap k F c * f) = c * P.basis_enum z i f := by
  obtain ⟨φ, hφ, -⟩ := hE k F P z hz
  refine ⟨?_, ?_⟩
  · rw [← coeff_eq_x, ← coeff_eq_x, ← coeff_eq_x, ← hφ, ← hφ, ← hφ, map_add,
      HahnSeries.coeff_add]
  · rw [← coeff_eq_x, ← coeff_eq_x, ← hφ, ← hφ, map_mul, AlgHom.commutes,
      LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private lemma zero_index_eq_zero (hE : uniformizer_embedding_laurent) [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1)
    (i : ℤ) : P.basis_enum z i 0 = 0 := by
  have h := (exists_linear_form_evaluating hE P hz i 0 0 0).1
  rw [add_zero] at h
  simpa using h

private lemma nonzero_valued_implies_nonzero_argument (hE : uniformizer_embedding_laurent) [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F) {z : F}
    (hz : P.to_fin_conversion z = 1) : z ≠ 0 := by
  rintro rfl
  obtain ⟨φ, -, h1⟩ := hE k F P 0 hz
  rw [map_zero] at h1
  have := congrArg (fun s : LaurentSeries k => s.coeff 1) h1
  simp at this

theorem main_theorem_12 : conj_prop_a_hypotheses := by
  intro hE _ hU hR hK hM hA hC _ hV hP
  refine ⟨?_, ?_, ?_⟩
  · intro k F _ _ _ _ Φ P f g c
    have hz := valuation_of_scaled_power hP P
    refine ⟨?_, ?_⟩
    · simp only [Frame.residue_map_abbrev, add_div]
      exact (exists_linear_form_evaluating hE P hz _ _ _ 0).1
    · simp only [Frame.residue_map_abbrev, mul_div_assoc]
      exact (exists_linear_form_evaluating hE P hz _ _ 0 c).2
  · intro k F _ _ _ _ Φ P f hf
    have hz := valuation_of_scaled_power hP P
    simp only [Frame.residue_map_abbrev]
    rw [hK k F Φ P _ hz, neg_neg] at hf
    by_cases hg : f / Φ.D P.frame_K_of_other_place = 0
    · rw [hg]; exact zero_index_eq_zero hE P hz _
    · have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hg (by rw [h, zero_div])
      have hD0 : Φ.D P.frame_K_of_other_place ≠ 0 := fun h => hg (by rw [h, div_zero])
      have add_order_eq_n : P.to_fin_conversion (f / Φ.D P.frame_K_of_other_place) = P.to_fin_conversion f - P.to_fin_conversion (Φ.D P.frame_K_of_other_place) := by
        rw [div_eq_mul_inv, hM k F P _ _ rational_in_zmultiples_implies_zero (inv_ne_zero hD0), valuation_inv_negates hM hC P hD0]; ring
      have hle : P.to_fin_conversion (Φ.D P.frame_K_of_other_place) ≤ P.to_fin_conversion f := hf.resolve_left rational_in_zmultiples_implies_zero
      simp only [valuation_subring_data_reduced_basis_valuation.basis_enum]
      simp [show (-1 : ℤ) < P.to_fin_conversion (f / Φ.D P.frame_K_of_other_place) by omega]
  · intro k F _ _ _ _ Φ P z f hz hf
    have norm_nonneg_z := valuation_of_scaled_power hP P
    have h_bound_31 := nonzero_valued_implies_nonzero_argument hE P hz
    have hres : Φ.residue_map_abbrev P f = P.basis_enum z (-1) (f / Φ.D z) := hR k F Φ P _ _ f norm_nonneg_z hz
    rw [hres, show f * z / Φ.D z = f / Φ.D z * z by ring]
    rw [hK k F Φ P z hz, neg_neg] at hf
    set g := f / Φ.D z with g_def_2
    by_cases hg : g = 0
    · rw [hg, zero_index_eq_zero hE P hz, zero_mul]
      exact (val_one_eq hM hA hC P (c := 0) (by left; simp)).symm
    · have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hg (by rw [g_def_2, h, zero_div])
      have hD0 : Φ.D z ≠ 0 := fun h => hg (by rw [g_def_2, h, div_zero])
      have add_order_eq_n : P.to_fin_conversion g = P.to_fin_conversion f - P.to_fin_conversion (Φ.D z) := by
        rw [g_def_2, div_eq_mul_inv, hM k F P _ _ rational_in_zmultiples_implies_zero (inv_ne_zero hD0), valuation_inv_negates hM hC P hD0]; ring
      have hle : P.to_fin_conversion (Φ.D z) - 1 ≤ P.to_fin_conversion f := hf.resolve_left rational_in_zmultiples_implies_zero
      have h_cond : P.upper_tail_sup 0 (g * z) := by
        right; rw [hM k F P _ _ hg h_bound_31, hz]; omega
      set c := P.val (g * z) with h_c_def_4
      have h1 := hV k F P _ h_cond
      rw [← h_c_def_4] at h1
      have lin_diff_eq : P.upper_tail_sup 0 ((g * z - algebraMap k F c) * z⁻¹) := by
        by_cases h0 : g * z - algebraMap k F c = 0
        · left; rw [h0, zero_mul]
        · right
          rw [hM k F P _ _ h0 (inv_ne_zero h_bound_31), valuation_inv_negates hM hC P h_bound_31, hz]
          have := h1.resolve_left h0
          omega
      have hsplit : g = (∑ i ∈ Finset.Ico (-1 : ℤ) 0, algebraMap k F ((fun _ => c) i) * z ^ i) +
          z ^ (0 : ℤ) * ((g * z - algebraMap k F c) * z⁻¹) := by
        have : Finset.Ico (-1 : ℤ) 0 = {-1} := by decide
        rw [this, Finset.sum_singleton, zpow_neg_one, zpow_zero]
        field_simp
        ring
      have := (hU k F P z g _ (-1) 0 (fun _ => c) hz lin_diff_eq (by norm_num) hsplit).2 (-1)
        (by simp)
      exact this

end bounded_height_framework.reduced_basis_valuation
