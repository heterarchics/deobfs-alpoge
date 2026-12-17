import Proofs.valuation_determinant_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Loc

open Module reduced_basis_valuation Val
open scoped NNReal Classical

namespace local_implication_single_e

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem exists_ideal_pow_exact (hC : conjecture_bundle_reduced_basis_valuation) (E : divisor_data k F) (P : valuation_subring_data_reduced_basis_valuation k F)
    (h : 2 * (genus_2 k F : ℤ) ≤ E.degree_2) : ∃ f ∈ bounded_element_submodule k E, f ≠ 0 ∧ P.to_fin_conversion f = -E P := by
  have hn := hC.rank_decrease k F E P h
  have := hC.h_finite_dim_7 k F (E - Finsupp.single P 1)
  have hnot : ¬ bounded_element_submodule k E ≤ bounded_element_submodule k (E - Finsupp.single P 1) := by
    intro hle
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨f, hf, hf'⟩ := Set.not_subset.mp hnot
  have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h0 => hf' (h0 ▸ Submodule.zero_mem _)
  have hI := hC.valuation_ring_membership
  have hE := (hI k F E f).mp hf
  have h_k_exists : ¬ ∀ Q : valuation_subring_data_reduced_basis_valuation k F, Q.upper_tail_sup (-((E - Finsupp.single P 1 : divisor_data k F) Q)) f :=
    fun h' => hf' ((hI k F _ f).mpr h')
  push Not at h_k_exists
  obtain ⟨Q, hQ⟩ := h_k_exists
  have hQP : Q = P := by
    by_contra kernel_nonzero
    apply hQ
    have hs : (E - Finsupp.single P 1 : divisor_data k F) Q = E Q := by
      have hPQ : P ≠ Q := fun h => kernel_nonzero h.symm
      simp [hPQ]
    rw [hs]
    exact hE Q
  subst hQP
  refine ⟨f, hf, rational_in_zmultiples_implies_zero, ?_⟩
  have h1 := (Q.iff_le_valuation rational_in_zmultiples_implies_zero).mp (hE Q)
  have h2 : ¬ (-((E - Finsupp.single Q 1 : divisor_data k F) Q) ≤ Q.to_fin_conversion f) := fun h' => hQ (Or.inr h')
  simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_eq_same] at h2
  omega

theorem quadratic_form_implies_val_zero (hC : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k F) {a : F} (h : Q.upper_tail_sup 1 a) : Q.val a = 0 :=
  Q.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx (by simpa using h)

theorem ring_hom_invertible_nonzero (hC : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : a ≠ 0) (h : Q.to_fin_conversion a = 0) :
    Q.val a ≠ 0 := by
  intro frame_derivative_formula
  have h1 := Q.val_residue_exists hC.val_residue_approx ((Q.iff_le_valuation ha).mpr h.ge)
  rw [frame_derivative_formula, map_zero, sub_zero, Q.iff_le_valuation ha] at h1
  omega

omit [alg_closed_char_zero_with_transcendental_ext k F] in
theorem witt_vector_single_valuation (P : valuation_subring_data_reduced_basis_valuation k F) (a : ℤ) : divisor_data.degree_2 (Finsupp.single P a : divisor_data k F) = a := by
  unfold divisor_data.degree_2
  simp [Finsupp.sum_single_index]

end local_implication_single_e

open local_implication_single_e in
theorem local_quadratic_form_section_restated : local_implication_single_e := by
  intro T L _ S γ n hd
  have hC := T.extended_scheme_structure_instance.def_X
  obtain ⟨-, h_second_component_18, hgen, -, -, cone_witt_cond, -⟩ := T.loc.skel L S
  obtain ⟨i, P⟩ := γ
  set G : divisor_data L (S.K i) := n • (S.X i).K + n • S.indicator_divisor i with hG
  have canonical_in_open : ∀ Q, G Q = n * (S.X i).K Q + n * S.indicator_divisor i Q := fun Q => by simp [hG]
  have hc : ∀ Q, S.indicator_divisor i Q = if (⟨i, Q⟩ : S.dependent_pair_type) ∈ S.count_in_N then 1 else 0 := h_second_component_18 i
  have h_val_bound_2 : ∀ (Q : valuation_subring_data_reduced_basis_valuation L (S.K i)) (f : S.K i), f ≠ 0 →
      Q.to_fin_conversion (f * S.gen ⟨i, Q⟩ ^ n) = Q.to_fin_conversion f + G Q := by
    intro Q f hf
    have hg := hgen ⟨i, Q⟩
    rw [hC.valuation_log_index_multiplicative_height_valuation_decompositio _ _ Q f _ hf (zpow_ne_zero n hg.1), Q.valuation_int_pow_scales hC.valuation_log_index_multiplicative_height_valuation_decompositio hg.1, hg.2, canonical_in_open]
    ring
  have comm_relation_product_nonzero : ∀ (E : divisor_data L (S.K i)) (f : S.K i), f ∈ bounded_element_submodule L E → f ≠ 0 → ∀ Q,
      -E Q ≤ Q.to_fin_conversion f := fun E f hf rational_in_zmultiples_implies_zero Q => (Q.iff_le_valuation rational_in_zmultiples_implies_zero).mp ((hC.valuation_ring_membership _ _ E f).mp hf Q)
  have build : ∀ f : S.K i, f ∈ bounded_element_submodule L (n • (S.X i).K + (n • S.indicator_divisor i + 0)) →
      (∀ Q : valuation_subring_data_reduced_basis_valuation L (S.K i), (⟨i, Q⟩ : S.dependent_pair_type) ∈ S.count_in_N → Q.upper_tail_sup 1 (f * S.gen ⟨i, Q⟩ ^ n)) →
      (Pi.single i f : ∀ j, S.K j) ∈ S.poly_degree_bound_structure n 0 := by
    intro f hf frame_derivative_formula
    have embed_residue_class : ∀ β ∈ S.count_in_N,
        β.2.val ((Pi.single i f : ∀ j, S.K j) β.1 * S.gen β ^ n) = 0 := by
      rintro ⟨j, Q⟩ hβ
      by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same]
        exact quadratic_form_implies_val_zero hC Q (frame_derivative_formula Q hβ)
      · simp only [Pi.single_eq_of_ne hj, zero_mul]
        exact quadratic_form_implies_val_zero hC Q (Or.inl rfl)
    rw [cone_witt_cond n 0 _ (fun _ _ => rfl)]
    refine ⟨fun j => ?_, fun β hβ => ?_⟩
    · by_cases hj : j = i
      · subst hj
        simp only [Pi.single_eq_same]
        exact hf
      · rw [Pi.single_eq_of_ne hj]
        exact Submodule.zero_mem _
    · rw [embed_residue_class β hβ, embed_residue_class (S.H_dominates_image β) (S.action_membership_equiv.mpr hβ), mul_zero]
  have hK := hC.rank_formula_3 L (S.K i) (S.X i)
  have hdi : S.d i = (S.X i).K.degree_2 + (S.indicator_divisor i).degree_2 := divisor_data.add_is_additive _ _
  have h_log_height_bound_15 : G.degree_2 = n * (S.X i).K.degree_2 + n * (S.indicator_divisor i).degree_2 := by
    rw [hG, divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, divisor_data.divisor_smul_coeff]
  have hd' : 0 < S.d i := hd
  have indicator_divisor_bounds : ∀ Q, 0 ≤ S.indicator_divisor i Q ∧ S.indicator_divisor i Q ≤ 1 := fun Q => by rw [hc Q]; split_ifs <;> simp
  refine ⟨fun h3 hP => ?_, fun h7 => ?_⟩
  ·
    obtain ⟨f, hfE, rational_in_zmultiples_implies_zero, hfP⟩ := exists_ideal_pow_exact hC (G - S.indicator_divisor i) P (by
      rw [divisor_data.degree_sub, h_log_height_bound_15]
      nlinarith)
    have next_witness : S.indicator_divisor i P = 0 := by simp [hc P, hP]
    have ideal_restriction_norm_bound := comm_relation_product_nonzero _ f hfE rational_in_zmultiples_implies_zero
    refine ⟨Pi.single i f, build f ?_ ?_, ?_⟩
    · rw [hC.valuation_ring_membership]
      intro Q
      rw [Q.iff_le_valuation rational_in_zmultiples_implies_zero]
      have h1 : -(G Q - S.indicator_divisor i Q) ≤ Q.to_fin_conversion f := by simpa using ideal_restriction_norm_bound Q
      have h2 := (indicator_divisor_bounds Q).1
      have h4 : (n • (S.X i).K + (n • S.indicator_divisor i + 0)) Q = G Q := by simp [hG]
      rw [h4]
      linarith
    · intro Q hQ
      rw [Q.iff_le_valuation (mul_ne_zero rational_in_zmultiples_implies_zero (zpow_ne_zero n (hgen ⟨i, Q⟩).1)), h_val_bound_2 Q f rational_in_zmultiples_implies_zero]
      have h1 := ideal_restriction_norm_bound Q
      have h2 : S.indicator_divisor i Q = 1 := by simp [hc Q, hQ]
      simp only [Finsupp.coe_sub, Pi.sub_apply] at h1
      linarith
    · show P.val ((Pi.single i f : ∀ j, S.K j) i * S.gen ⟨i, P⟩ ^ n) ≠ 0
      rw [Pi.single_eq_same]
      apply ring_hom_invertible_nonzero hC P (mul_ne_zero rational_in_zmultiples_implies_zero (zpow_ne_zero n (hgen ⟨i, P⟩).1))
      rw [h_val_bound_2 P f rational_in_zmultiples_implies_zero, hfP]
      simp [next_witness]
  ·
    set E : divisor_data L (S.K i) := G - (2 : ℤ) • S.indicator_divisor i + Finsupp.single P (2 * S.indicator_divisor i P - 1)
      with hE
    have h_adjoin_le_q : ∀ Q, E Q = G Q - 2 * S.indicator_divisor i Q + if P = Q then 2 * S.indicator_divisor i P - 1 else 0 :=
      fun Q => by by_cases h : P = Q <;> simp [hE, h]
    obtain ⟨f, hfE, rational_in_zmultiples_implies_zero, hfP⟩ := exists_ideal_pow_exact hC E P (by
      rw [hE, divisor_data.add_is_additive, divisor_data.degree_sub, divisor_data.divisor_smul_coeff, witt_vector_single_valuation, h_log_height_bound_15]
      have := (indicator_divisor_bounds P).1
      have mul_le_scaled_4 : 7 * S.d i ≤ n * S.d i := by nlinarith
      nlinarith)
    have ideal_restriction_norm_bound := comm_relation_product_nonzero _ f hfE rational_in_zmultiples_implies_zero
    have add_order_eq_n : ∀ Q, Q.to_fin_conversion (f * S.gen ⟨i, Q⟩ ^ n) = Q.to_fin_conversion f + G Q := fun Q => h_val_bound_2 Q f rational_in_zmultiples_implies_zero
    have h_proj_orth : P.to_fin_conversion (f * S.gen ⟨i, P⟩ ^ n) = 1 := by
      rw [add_order_eq_n, hfP, h_adjoin_le_q]
      simp only [↓reduceIte]
      ring
    have ideal_le_lies_over : ∀ Q, (⟨i, Q⟩ : S.dependent_pair_type) ∈ S.count_in_N → Q ≠ P → 2 ≤ Q.to_fin_conversion (f * S.gen ⟨i, Q⟩ ^ n) := by
      intro Q hQ kernel_nonzero
      have h1 := ideal_restriction_norm_bound Q
      have hPQ : P ≠ Q := fun h => kernel_nonzero h.symm
      rw [h_adjoin_le_q] at h1
      simp only [hPQ, ↓reduceIte, add_zero] at h1
      have h2 : S.indicator_divisor i Q = 1 := by simp [hc Q, hQ]
      rw [add_order_eq_n]
      linarith
    have hg0 : ∀ Q, f * S.gen ⟨i, Q⟩ ^ n ≠ 0 := fun Q => mul_ne_zero rational_in_zmultiples_implies_zero (zpow_ne_zero n (hgen ⟨i, Q⟩).1)
    refine ⟨Pi.single i f, build f ?_ ?_, ?_, ?_⟩
    · rw [hC.valuation_ring_membership]
      intro Q
      rw [Q.iff_le_valuation rational_in_zmultiples_implies_zero]
      have h1 := ideal_restriction_norm_bound Q
      have h2 := indicator_divisor_bounds Q
      have h3 := indicator_divisor_bounds P
      rw [h_adjoin_le_q] at h1
      have h4 : (n • (S.X i).K + (n • S.indicator_divisor i + 0)) Q = G Q := by simp [hG]
      rw [h4]
      split_ifs at h1 with hPQ
      · subst hPQ
        linarith
      · linarith
    · intro Q hQ
      rw [Q.iff_le_valuation (hg0 Q)]
      by_cases hQP : Q = P
      · subst hQP
        rw [h_proj_orth]
      · linarith [ideal_le_lies_over Q hQ hQP]
    · show P.to_fin_conversion ((Pi.single i f : ∀ j, S.K j) i * S.gen ⟨i, P⟩ ^ n) = 1
      rw [Pi.single_eq_same]
      exact h_proj_orth
    · rintro ⟨j, Q⟩ hβ kernel_nonzero
      by_cases hj : j = i
      · subst hj
        have hQP : Q ≠ P := fun h => kernel_nonzero (by rw [h])
        show Q.upper_tail_sup 2 ((Pi.single j f : ∀ j, S.K j) j * S.gen ⟨j, Q⟩ ^ n)
        rw [Pi.single_eq_same, Q.iff_le_valuation (hg0 Q)]
        exact ideal_le_lies_over Q hβ hQP
      · show Q.upper_tail_sup 2 ((Pi.single i f : ∀ j, S.K j) j * S.gen ⟨j, Q⟩ ^ n)
        rw [Pi.single_eq_of_ne hj, zero_mul]
        exact Or.inl rfl

end bounded_height_framework.scheme_height_bounds.Loc
