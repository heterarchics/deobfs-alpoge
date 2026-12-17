import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

namespace adic_expansion_valuation

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F] (P : valuation_subring_data_reduced_basis_valuation k F)

private theorem unit_is_nonzero {z : F} (hz : P.to_fin_conversion z = 1) : z ≠ 0 := by
  rintro rfl
  rw [P.valuation_alt_zero_maps_to_zero] at hz
  exact absurd hz (by norm_num)

private theorem valuation_of_scalar_power (hM : valuation_multiplicative_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) {z : F} (hz : P.to_fin_conversion z = 1) (c : k)
    {n i : ℤ} (hi : n ≤ i) : P.upper_tail_sup n (algebraMap k F c * z ^ i) := by
  by_cases hc : c = 0
  · exact Or.inl (by simp [hc])
  · refine Or.inr ?_
    rw [P.valuation_algebra_map_smul hM hC hc, P.valuation_int_pow_scales hM (unit_is_nonzero P hz), hz, mul_one]
    exact hi

private theorem valuation_of_unit_power_times_nonneg (hM : valuation_multiplicative_reduced_basis_valuation) {z g : F} (hz : P.to_fin_conversion z = 1) (hg : P.upper_tail_sup 0 g) {n N : ℤ}
    (hN : n ≤ N) : P.upper_tail_sup n (z ^ N * g) := by
  have h1 : P.upper_tail_sup N (z ^ N) :=
    Or.inr (by rw [P.valuation_int_pow_scales hM (unit_is_nonzero P hz), hz, mul_one])
  exact P.val_mono_valuation_algebraic_properties_3 hN (by simpa using P.field_valuation_mul hM h1 hg)

private theorem valuation_of_polynomial_plus_tail (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) {z g : F} (hz : P.to_fin_conversion z = 1)
    (c : ℤ → k) (hg : P.upper_tail_sup 0 g) {m N : ℤ} (hmN : m ≤ N) :
    P.upper_tail_sup m ((∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g) :=
  hA k F P m _ _ (P.valuation_sum_of_each_ge hA _ m _ fun i hi =>
      valuation_of_scalar_power P hM hC hz (c i) (Finset.mem_Ico.mp hi).1)
    (valuation_of_unit_power_times_nonneg P hM hz hg hmN)

private theorem uniqueness_of_z_adic_expansion (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) {z g : F}
    (hz : P.to_fin_conversion z = 1) (c : ℤ → k) (hg : P.upper_tail_sup 0 g) (n : ℕ) :
    ∀ m N : ℤ, N - m = n →
      (∑ i ∈ Finset.Ico m N, algebraMap k F (c i) * z ^ i) + z ^ N * g = 0 →
      ∀ i ∈ Finset.Ico m N, c i = 0 := by
  have norm_nonneg_z := unit_is_nonzero P hz
  induction n with
  | zero =>
    intro m N hn _ i hi
    rw [Finset.mem_Ico] at hi
    omega
  | succ n ih =>
    intro m N hn hsum
    have hmN : m < N := by omega
    rw [← Finset.insert_Ico_add_one_left_eq_Ico hmN, Finset.sum_insert (by simp),
      add_assoc] at hsum
    have h_prod_bound := valuation_of_polynomial_plus_tail P hM hA hC hz c hg (show m + 1 ≤ N by omega)
    have preservation : c m = 0 := by
      by_contra hc
      have h1 := eq_neg_of_add_eq_zero_left hsum
      have h2 := P.val_neg_valuation_algebraic_properties_3 hM h_prod_bound
      rw [← h1] at h2
      have kernel_nonzero : algebraMap k F (c m) * z ^ m ≠ 0 :=
        mul_ne_zero ((map_ne_zero _).mpr hc) (zpow_ne_zero _ norm_nonneg_z)
      rw [P.iff_le_valuation kernel_nonzero, P.valuation_algebra_map_smul hM hC hc, P.valuation_int_pow_scales hM norm_nonneg_z, hz] at h2
      omega
    rw [preservation, map_zero, zero_mul, zero_add] at hsum
    intro i hi
    by_cases hasFDeriv_im_of_hasDerivAt : i = m
    · rw [hasFDeriv_im_of_hasDerivAt]
      exact preservation
    · exact ih (m + 1) N (by omega) hsum i (by rw [Finset.mem_Ico] at hi ⊢; omega)

private theorem z_adic_expansion_decomposition (hM : valuation_multiplicative_reduced_basis_valuation) (hV : valuation_residue_approximation) {z : F}
    (hz : P.to_fin_conversion z = 1) (f : F) (n : ℕ) :
    P.upper_tail_sup 0 (P.reduced_power z f n) ∧
      f = (∑ i ∈ Finset.Ico (P.to_fin_conversion f) (P.to_fin_conversion f + n), algebraMap k F (P.basis_enum z i f) * z ^ i) +
        z ^ (P.to_fin_conversion f + n) * P.reduced_power z f n := by
  have norm_nonneg_z := unit_is_nonzero P hz
  induction n with
  | zero =>
    have hr : P.reduced_power z f 0 = f * z ^ (-P.to_fin_conversion f) := rfl
    refine ⟨?_, ?_⟩
    · by_cases hf : f = 0
      · exact Or.inl (by rw [hr, hf, zero_mul])
      · refine Or.inr ?_
        rw [hr, hM k F P _ _ hf (zpow_ne_zero _ norm_nonneg_z), P.valuation_int_pow_scales hM norm_nonneg_z, hz]
        omega
    · rw [hr, Nat.cast_zero, add_zero, Finset.Ico_self, Finset.sum_empty, zero_add, zpow_neg,
        mul_comm f, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ norm_nonneg_z), one_mul]
  | succ n ih =>
    obtain ⟨h0, hf⟩ := ih
    have hr : P.reduced_power z f (n + 1) =
        (P.reduced_power z f n - algebraMap k F (P.val (P.reduced_power z f n))) / z := rfl
    have h_deg : P.basis_enum z (P.to_fin_conversion f + n) f = P.val (P.reduced_power z f n) := by
      have hn : ¬P.to_fin_conversion f + n < P.to_fin_conversion f := by omega
      unfold valuation_subring_data_reduced_basis_valuation.basis_enum
      simp only [hn, ↓reduceIte]
      congr 2
      omega
    refine ⟨?_, ?_⟩
    · rw [hr, div_eq_mul_inv]
      have hi : P.upper_tail_sup (-1) z⁻¹ := Or.inr (by rw [P.valuation_inv_negates hM norm_nonneg_z, hz])
      simpa using P.field_valuation_mul hM (P.val_residue_exists hV h0) hi
    · rw [Nat.cast_succ, ← add_assoc,
        ← Finset.insert_Ico_right_eq_Ico_add_one (by omega : P.to_fin_conversion f ≤ P.to_fin_conversion f + n),
        Finset.sum_insert Finset.right_notMem_Ico, h_deg, hr, zpow_add_one₀ norm_nonneg_z]
      conv_lhs => rw [hf]
      field_simp
      ring

private theorem taylor_expansion_upto_n (hM : valuation_multiplicative_reduced_basis_valuation) (hV : valuation_residue_approximation) {z f : F}
    (hz : P.to_fin_conversion z = 1) (hf : f ≠ 0) {m : ℤ} (hm : m ≤ P.to_fin_conversion f) (N : ℤ) :
    ∃ g, P.upper_tail_sup 0 g ∧
      f = (∑ i ∈ Finset.Ico m N, algebraMap k F (P.basis_enum z i f) * z ^ i) + z ^ N * g := by
  have norm_nonneg_z := unit_is_nonzero P hz
  have ideal_restriction_norm_bound : ∀ i < P.to_fin_conversion f, P.basis_enum z i f = 0 := fun i hi => by
    unfold valuation_subring_data_reduced_basis_valuation.basis_enum
    simp only [hi, ↓reduceIte]
  by_cases hN : N ≤ P.to_fin_conversion f
  · refine ⟨f * z ^ (-N), Or.inr ?_, ?_⟩
    · rw [hM k F P _ _ hf (zpow_ne_zero _ norm_nonneg_z), P.valuation_int_pow_scales hM norm_nonneg_z, hz]
      omega
    · rw [Finset.sum_eq_zero fun i hi => by
          rw [ideal_restriction_norm_bound i (by rw [Finset.mem_Ico] at hi; omega), map_zero, zero_mul],
        zero_add, zpow_neg, mul_comm f, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ norm_nonneg_z),
        one_mul]
  · obtain ⟨h0, exp_nilpotent_intertiner⟩ := z_adic_expansion_decomposition P hM hV hz f (N - P.to_fin_conversion f).toNat
    have hN' : P.to_fin_conversion f + ((N - P.to_fin_conversion f).toNat : ℤ) = N := by omega
    rw [hN'] at exp_nilpotent_intertiner
    refine ⟨_, h0, ?_⟩
    rw [← Finset.sum_subset (Finset.Ico_subset_Ico_left hm) fun i hi hi' => by
      rw [ideal_restriction_norm_bound i (by rw [Finset.mem_Ico] at hi hi'; omega), map_zero, zero_mul]]
    exact exp_nilpotent_intertiner

private theorem z_adic_remainder_of_zero (hM : valuation_multiplicative_reduced_basis_valuation) (hA : valuation_additive_reduced_basis_valuation) (hC : valuation_trivial_on_base_reduced_basis_valuation) (hV : valuation_residue_approximation) (z : F) (n : ℕ) :
    P.reduced_power z 0 n = 0 := by
  induction n with
  | zero => exact zero_mul _
  | succ n ih =>
    have hr : P.reduced_power z 0 (n + 1) =
        (P.reduced_power z 0 n - algebraMap k F (P.val (P.reduced_power z 0 n))) / z := rfl
    have frame_derivative_formula : P.val (0 : F) = 0 := by
      simpa using P.val_algebraMap_eq_id hM hA hC hV (0 : k)
    rw [hr, ih, frame_derivative_formula, map_zero, sub_zero, zero_div]

end adic_expansion_valuation

theorem main_result_instance_reduced_basis_valuation : implication_conjunction_two_props := by
  intro hM hA hC _ hV _
  refine ⟨?_, ?_⟩
  · intro k F _ _ _ _ P z f hz hf
    refine ⟨fun i hi => by unfold valuation_subring_data_reduced_basis_valuation.basis_enum; simp only [hi, ↓reduceIte], ?_⟩
    unfold valuation_subring_data_reduced_basis_valuation.basis_enum
    simp only [lt_irrefl, ↓reduceIte, sub_self, Int.toNat_zero]
    intro frame_derivative_formula
    have h0 := (adic_expansion_valuation.z_adic_expansion_decomposition P hM hV hz f 0).1
    have h1 := P.val_residue_exists hV h0
    rw [frame_derivative_formula, map_zero, sub_zero] at h1
    have norm_nonneg_z := adic_expansion_valuation.unit_is_nonzero P hz
    have hr : P.reduced_power z f 0 = f * z ^ (-P.to_fin_conversion f) := rfl
    have kernel_nonzero : P.reduced_power z f 0 ≠ 0 := by
      rw [hr]
      exact mul_ne_zero hf (zpow_ne_zero _ norm_nonneg_z)
    rw [P.iff_le_valuation kernel_nonzero, hr, hM k F P _ _ hf (zpow_ne_zero _ norm_nonneg_z), P.valuation_int_pow_scales hM norm_nonneg_z, hz] at h1
    omega
  · intro k F _ _ _ _ P z f g m N c hz hg hmN hf
    have ideal_restriction_norm_bound : ∀ i < P.to_fin_conversion f, P.basis_enum z i f = 0 := fun i hi => by
      unfold valuation_subring_data_reduced_basis_valuation.basis_enum
      simp only [hi, ↓reduceIte]
    by_cases rational_in_zmultiples_implies_zero : f = 0
    · have h_deg : ∀ i, P.basis_enum z i f = 0 := fun i => by
        unfold valuation_subring_data_reduced_basis_valuation.basis_enum
        split_ifs
        · rfl
        · rw [rational_in_zmultiples_implies_zero, adic_expansion_valuation.z_adic_remainder_of_zero P hM hA hC hV]
          simpa using P.val_algebraMap_eq_id hM hA hC hV (0 : k)
      have hsum := hf.symm.trans rational_in_zmultiples_implies_zero
      refine ⟨fun i _ => h_deg i, fun i hi => ?_⟩
      rw [h_deg i, eq_comm]
      exact adic_expansion_valuation.uniqueness_of_z_adic_expansion P hM hA hC hz c hg (N - m).toNat m N
        (by omega) hsum i hi
    · have independent_on_Z : P.upper_tail_sup m f := by
        rw [hf]
        exact adic_expansion_valuation.valuation_of_polynomial_plus_tail P hM hA hC hz c hg hmN
      have hm : m ≤ P.to_fin_conversion f := (P.iff_le_valuation rational_in_zmultiples_implies_zero).mp independent_on_Z
      refine ⟨fun i hi => ideal_restriction_norm_bound i (by omega), fun i hi => ?_⟩
      obtain ⟨g', hg', exp_nilpotent_intertiner⟩ := adic_expansion_valuation.taylor_expansion_upto_n P hM hV hz rational_in_zmultiples_implies_zero hm N
      have hdiff : (∑ j ∈ Finset.Ico m N, algebraMap k F (P.basis_enum z j f - c j) * z ^ j) +
          z ^ N * (g' - g) = 0 := by
        have h : (∑ j ∈ Finset.Ico m N, algebraMap k F (P.basis_enum z j f - c j) * z ^ j) +
            z ^ N * (g' - g) =
            ((∑ j ∈ Finset.Ico m N, algebraMap k F (P.basis_enum z j f) * z ^ j) + z ^ N * g') -
            ((∑ j ∈ Finset.Ico m N, algebraMap k F (c j) * z ^ j) + z ^ N * g) := by
          simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
          ring
        rw [h, ← exp_nilpotent_intertiner, ← hf, sub_self]
      exact sub_eq_zero.mp (adic_expansion_valuation.uniqueness_of_z_adic_expansion P hM hA hC hz _
        (P.val_sub_valuation_algebraic_properties_3 hM hA hg' hg) (N - m).toNat m N (by omega) hdiff i hi)

end bounded_height_framework.reduced_basis_valuation
