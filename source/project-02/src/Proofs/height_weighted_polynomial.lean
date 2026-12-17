import Proofs.adelic_height_approximation
import Proofs.height_valuation_approx

namespace bounded_height_framework.reduced_basis_valuation.Height

open scoped Classical

namespace height_bounded_element_construction

variable {L : Type} [Field L] (S : galois_frame_structure L)

noncomputable def height_weighted_polynomial (i : S.ι) : divisor_data L (S.K i) := (3 : ℤ) • (S.X i).K + (3 : ℤ) • S.indicator_divisor i

theorem gen_cubed_evaluates_to_weighted_poly (hC : conjecture_bundle_reduced_basis_valuation) (hM : main_structure_reduced_basis_valuation) (i : S.ι) (P : valuation_subring_data_reduced_basis_valuation L (S.K i)) :
    S.gen ⟨i, P⟩ ^ (3 : ℤ) ≠ 0 ∧ P.to_fin_conversion (S.gen ⟨i, P⟩ ^ (3 : ℤ)) = height_weighted_polynomial S i P := by
  obtain ⟨h0, add_order_eq_n⟩ := (hM.skel L S).2.2.1 ⟨i, P⟩
  refine ⟨zpow_ne_zero _ h0, ?_⟩
  rw [P.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio h0, add_order_eq_n]
  simp [height_weighted_polynomial]
  ring

theorem support_coefficients_are_one (hM : main_structure_reduced_basis_valuation) (i : S.ι) : ∀ P ∈ (S.indicator_divisor i).support, S.indicator_divisor i P = 1 := by
  intro P hP
  rw [Finsupp.mem_support_iff, (hM.skel L S).2.1 i P] at hP
  rw [(hM.skel L S).2.1 i P]
  split_ifs at hP ⊢ <;> simp_all

theorem delta_second_component_in_support (hM : main_structure_reduced_basis_valuation) {δ : S.dependent_pair_type} (hδ : δ ∈ S.count_in_N) : δ.2 ∈ (S.indicator_divisor δ.1).support := by
  rw [Finsupp.mem_support_iff, (hM.skel L S).2.1 δ.1 δ.2]
  simp [hδ]

theorem mem_module_from_radical_membership (y : ∀ i, S.K i) (hy : ∀ i, y i ∈ bounded_element_submodule L (height_weighted_polynomial S i))
    (hnd : ∀ δ ∈ S.count_in_N, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
      (-1) ^ (3 : ℤ) * (S.H_dominates_image δ).2.val (y (S.H_dominates_image δ).1 * S.gen (S.H_dominates_image δ) ^ (3 : ℤ))) : y ∈ S.poly_degree_bound_structure 3 0 :=
  Submodule.subset_span ⟨fun i => by simpa [Frame.R, height_weighted_polynomial] using hy i, hnd⟩

theorem existence_of_interpolating_function_height_bounded_element_construction (hC : conjecture_bundle_reduced_basis_valuation) (hM : main_structure_reduced_basis_valuation) (i : S.ι) (hi : 0 < S.d i) (B : divisor_data L (S.K i))
    (hB : ∀ P ∈ B.support, B P = 1) (h_l1_norm_height : B.degree_2 ≤ (S.indicator_divisor i).degree_2 + 1) (c : valuation_subring_data_reduced_basis_valuation L (S.K i) → L) :
    ∃ f ∈ bounded_element_submodule L (height_weighted_polynomial S i), ∀ P ∈ B.support, P.upper_tail_sup 0 (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) ∧
      P.val (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) = c P :=
  height_prescribed_valuation hC (height_weighted_polynomial S i) B hB (by
    have hK := hC.rank_formula_3 L (S.K i) (S.X i)
    have hd : S.d i = ((S.X i).K).degree_2 + (S.indicator_divisor i).degree_2 := divisor_data.add_is_additive _ _
    rw [height_weighted_polynomial, divisor_data.degree_sub, divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, divisor_data.divisor_smul_coeff]
    omega) (fun P => S.gen ⟨i, P⟩ ^ (3 : ℤ)) (fun P _ => gen_cubed_evaluates_to_weighted_poly S hC hM i P) c

theorem conjunction_2 (hC : conjecture_bundle_reduced_basis_valuation) (hM : main_structure_reduced_basis_valuation) (hS : S.degree_parity_condition) (j : S.ι) (hj : S.d j = 0) :
    ∃ y ∈ S.poly_degree_bound_structure 3 0, (∀ i (P : valuation_subring_data_reduced_basis_valuation L (S.K i)), P.upper_tail_sup 0 (y i * S.gen ⟨i, P⟩ ^ (3 : ℤ))) ∧
      (∀ δ ∈ S.count_in_N, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
        (-1) ^ (3 : ℤ) * (S.H_dominates_image δ).2.val (y (S.H_dominates_image δ).1 * S.gen (S.H_dominates_image δ) ^ (3 : ℤ))) ∧
      y j ≠ 0 ∧ ∀ P : valuation_subring_data_reduced_basis_valuation L (S.K j), P.to_fin_conversion (y j * S.gen ⟨j, P⟩ ^ (3 : ℤ)) = 0 := by
  obtain ⟨hd, extended_node_to_base⟩ := hS
  obtain ⟨s, hs, hs0, hsP⟩ := exists_ideal_pow_exact hC (height_weighted_polynomial S j) ((hd j).2 hj) (by
    have h : S.d j = ((S.X j).K).degree_2 + (S.indicator_divisor j).degree_2 := divisor_data.add_is_additive _ _
    rw [height_weighted_polynomial, divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, divisor_data.divisor_smul_coeff]
    omega)
  let z : ∀ i, S.K i := Pi.single j s
  have frame_derivative_formula : ∀ i, ∃ f : S.K i, 0 < S.d i → f ∈ bounded_element_submodule L (height_weighted_polynomial S i) ∧ ∀ P ∈ (S.indicator_divisor i).support,
      P.upper_tail_sup 0 (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) ∧ P.val (f * S.gen ⟨i, P⟩ ^ (3 : ℤ)) =
        -(S.H_dominates_image ⟨i, P⟩).2.val (z (S.H_dominates_image ⟨i, P⟩).1 * S.gen (S.H_dominates_image ⟨i, P⟩) ^ (3 : ℤ)) := fun i => by
    by_cases hi : 0 < S.d i
    · obtain ⟨f, hf, hfv⟩ := existence_of_interpolating_function_height_bounded_element_construction S hC hM i hi (S.indicator_divisor i) (support_coefficients_are_one S hM i) (by omega) _
      exact ⟨f, fun _ => ⟨hf, hfv⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using frame_derivative_formula
  let y : ∀ i, S.K i := fun i => if 0 < S.d i then f i else z i
  have h_full_commute : ∀ i, y i ∈ bounded_element_submodule L (height_weighted_polynomial S i) := fun i => by
    by_cases hi : 0 < S.d i
    · simp only [y, hi, ↓reduceIte]
      exact (hf i hi).1
    · simp only [y, hi, z, ↓reduceIte]
      by_cases hij : i = j
      · subst hij
        simpa using hs
      · rw [Pi.single_eq_of_ne hij]
        exact Submodule.zero_mem _
  have h_rxj_in_o : y j = s := by simp [y, hj, z]
  have hnd : ∀ δ ∈ S.count_in_N, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) =
      (-1) ^ (3 : ℤ) * (S.H_dominates_image δ).2.val (y (S.H_dominates_image δ).1 * S.gen (S.H_dominates_image δ) ^ (3 : ℤ)) := by
    intro δ hδ
    by_cases hi : 0 < S.d δ.1
    · have h_le_two_s_minus_t : ¬ 0 < S.d (S.H_dominates_image δ).1 := fun h => by have := (extended_node_to_base δ hδ).mpr h; omega
      have := ((hf δ.1 hi).2 δ.2 (delta_second_component_in_support S hM hδ)).2
      simp only [y, hi, h_le_two_s_minus_t, ↓reduceIte]
      rw [this]
      norm_num
    · have det_nonzero_2 : S.d δ.1 = 0 := le_antisymm (not_lt.mp hi) (hd δ.1).1
      have h_le_two_s_minus_t : 0 < S.d (S.H_dominates_image δ).1 := (extended_node_to_base δ hδ).mp det_nonzero_2
      have := ((hf _ h_le_two_s_minus_t).2 _ (delta_second_component_in_support S hM (S.action_membership_equiv.mpr hδ))).2
      simp only [y, hi, h_le_two_s_minus_t, ↓reduceIte]
      rw [this, S.involution_is_identity]
      norm_num
  refine ⟨y, mem_module_from_radical_membership S y h_full_commute hnd, fun i P => valuation_zero_mul hC (h_full_commute i) (gen_cubed_evaluates_to_weighted_poly S hC hM i P).2, hnd,
    h_rxj_in_o ▸ hs0, fun P => ?_⟩
  rw [h_rxj_in_o, hC.valuation_log_index_multiplicative_height_valuation_decompositio L (S.K j) P _ _ hs0 (gen_cubed_evaluates_to_weighted_poly S hC hM j P).1, hsP, (gen_cubed_evaluates_to_weighted_poly S hC hM j P).2]
  ring

end height_bounded_element_construction

open height_bounded_element_construction in
theorem height_implication_chain_2_holds : height_implication_chain_2 := by
  intro hC hM L _ S hS β
  obtain ⟨hd, extended_node_to_base⟩ := hS
  have h3 : S.gen β ^ 3 = S.gen β ^ (3 : ℤ) := (zpow_ofNat _ 3).symm
  rw [h3]
  by_cases corollary_Q : S.d β.1 = 0
  · obtain ⟨y, hy, -, -, hy0, hyo⟩ := conjunction_2 S hC hM ⟨hd, extended_node_to_base⟩ β.1 corollary_Q
    exact ⟨y, hy, hy0, hyo β.2⟩
  by_cases hn : β ∈ S.count_in_N
  · have hj : S.d (S.H_dominates_image β).1 = 0 := by
      have h2 := extended_node_to_base β hn
      have := (hd (S.H_dominates_image β).1).1
      by_contra h
      exact corollary_Q (h2.mpr (lt_of_le_of_ne this (Ne.symm h)))
    obtain ⟨y, hy, hreg, hnd, hy0, hyo⟩ := conjunction_2 S hC hM ⟨hd, extended_node_to_base⟩ _ hj
    have kernel_nonzero : (S.H_dominates_image β).2.val (y (S.H_dominates_image β).1 * S.gen (S.H_dominates_image β) ^ (3 : ℤ)) ≠ 0 := by
      have hp := hyo (S.H_dominates_image β).2
      have h0 : y (S.H_dominates_image β).1 * S.gen (S.H_dominates_image β) ^ (3 : ℤ) ≠ 0 :=
        mul_ne_zero hy0 (gen_cubed_evaluates_to_weighted_poly S hC hM _ (S.H_dominates_image β).2).1
      exact ((S.H_dominates_image β).2.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC h0 (Or.inr hp.ge)).mpr hp
    have complex_sign_to_zmod2 : β.2.val (y β.1 * S.gen β ^ (3 : ℤ)) ≠ 0 := by
      rw [hnd β hn]
      simpa using kernel_nonzero
    have h0 : y β.1 * S.gen β ^ (3 : ℤ) ≠ 0 := fun h => complex_sign_to_zmod2 (by rw [h]; exact valuation_zero_at_zero_valuation_residue_field_approximation hC _)
    exact ⟨y, hy, left_ne_zero_of_mul h0, (β.2.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC h0 (hreg β.1 β.2)).mp complex_sign_to_zmod2⟩
  have hi : 0 < S.d β.1 := lt_of_le_of_ne (hd β.1).1 (Ne.symm corollary_Q)
  have beta_ne_zero : S.indicator_divisor β.1 β.2 = 0 := by
    rw [(hM.skel L S).2.1 β.1 β.2]
    simp [hn]
  set B : divisor_data L (S.K β.1) := S.indicator_divisor β.1 + Finsupp.single β.2 1 with b_def
  have hB : ∀ P ∈ B.support, B P = 1 := by
    intro P hP
    by_cases product_bound_pow : P = β.2
    · subst product_bound_pow
      simp [b_def, beta_ne_zero]
    · rw [Finsupp.mem_support_iff] at hP
      simp only [b_def, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Ne.symm product_bound_pow, ↓reduceIte,
        add_zero] at hP ⊢
      exact support_coefficients_are_one S hM β.1 P (Finsupp.mem_support_iff.mpr hP)
  obtain ⟨f, hf, hfv⟩ := existence_of_interpolating_function_height_bounded_element_construction S hC hM β.1 hi _ hB
    (by rw [b_def, divisor_data.add_is_additive, witt_vector_single_valuation]) (fun P => if P = β.2 then 1 else 0)
  have hsupp : ∀ P, S.indicator_divisor β.1 P ≠ 0 → P ∈ B.support := by
    intro P hP
    by_cases product_bound_pow : P = β.2
    · subst product_bound_pow; simp [b_def, beta_ne_zero]
    · rw [Finsupp.mem_support_iff]
      simpa [b_def, Finsupp.single_apply, Ne.symm product_bound_pow] using hP
  let y : ∀ i, S.K i := Pi.single β.1 f
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ δ ∈ S.count_in_N, δ.2.val (y δ.1 * S.gen δ ^ (3 : ℤ)) = 0 := by
    rintro ⟨j, P⟩ hδ
    obtain rfl | hj := eq_or_ne j β.1
    · have hP : P ≠ β.2 := fun h => hn (by subst h; exact hδ)
      have hc := (hfv P (hsupp P (by rw [support_coefficients_are_one S hM _ P (delta_second_component_in_support S hM hδ)]; norm_num))).2
      simp only [y, Pi.single_eq_same]
      simp only [hc, hP, ↓reduceIte]
    · simp only [y, Pi.single_eq_of_ne hj, zero_mul]
      exact valuation_zero_at_zero_valuation_residue_field_approximation hC _
  have h_full_commute : ∀ i, y i ∈ bounded_element_submodule L (height_weighted_polynomial S i) := fun i => by
    obtain rfl | hij := eq_or_ne i β.1
    · simpa [y] using hf
    · simp only [y, Pi.single_eq_of_ne hij]
      exact Submodule.zero_mem _
  have hy := mem_module_from_radical_membership S y h_full_commute fun δ hδ => by
    rw [house_zero_eq_zero_house_function_and_theta_polynomials δ hδ, house_zero_eq_zero_house_function_and_theta_polynomials _ (S.action_membership_equiv.mpr hδ), mul_zero]
  have h_graded_ring_cond : β.2 ∈ B.support := by simp [b_def, beta_ne_zero]
  obtain ⟨hreg, complex_sign_to_zmod2⟩ := hfv β.2 h_graded_ring_cond
  simp only [↓reduceIte] at complex_sign_to_zmod2
  have h0 : f * S.gen β ^ (3 : ℤ) ≠ 0 := fun h => by rw [h, valuation_zero_at_zero_valuation_residue_field_approximation hC] at complex_sign_to_zmod2; exact zero_ne_one complex_sign_to_zmod2
  refine ⟨y, hy, ?_, ?_⟩
  · simpa [y] using left_ne_zero_of_mul h0
  · simp only [y, Pi.single_eq_same]
    exact (β.2.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC h0 hreg).mp (by rw [complex_sign_to_zmod2]; exact one_ne_zero)

end bounded_height_framework.reduced_basis_valuation.Height
