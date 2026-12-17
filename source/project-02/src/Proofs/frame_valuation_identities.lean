import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace countability_condition

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : galois_frame_structure L} {M : reduction_problem_data Ω F S} {X : Frame Ω F} {b : Valuation Ω ℝ≥0}

omit [Algebra L Ω] in
theorem valuation_divisor_identity_frame_valuation_divisor_identities {i : S.ι} {β : S.dependent_pair_type} (h1 : M.v i (M.gen X β * X.D (M.z i)) = 1) (g : F) :
    M.v i (g / M.gen X β) = M.v i (g * X.D (M.z i)) := by
  have h0 : M.gen X β * X.D (M.z i) ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have e : g / M.gen X β = g * X.D (M.z i) / (M.gen X β * X.D (M.z i)) := by
    rw [mul_div_mul_right _ _ (right_ne_zero_of_mul h0)]
  rw [e, map_div₀, h1, div_one]

theorem reduction_multiplicativity (hV : compatible_valuation_axioms b M.tovaluation_reduction_data_reduced_basis_valuation) {i : S.ι} {β : S.dependent_pair_type}
    (h1 : M.v i (M.gen X β * X.D (M.z i)) = 1) {g : F} (hg : M.v i (g * X.D (M.z i)) ≤ 1) :
    M.red i (g / M.gen X β) * M.red i (M.gen X β * X.D (M.z i)) = M.red i (g * X.D (M.z i)) := by
  have h0 : M.gen X β ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at h1
    exact zero_ne_one h1
  rw [← hV.cast_zmod_mul i _ _ ((valuation_divisor_identity_frame_valuation_divisor_identities h1 g).trans_le hg) h1.le]
  congr 1
  field_simp

variable [alg_closed_char_zero_with_transcendental_ext Ω F]

theorem comp (hC : conjecture_bundle_reduced_basis_valuation) (hsk : skeleton_axioms) (hM : full_reduction_structure_axioms X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    (hF : ∀ β : S.dependent_pair_type, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.H_dominates_image β).1 (M.gen X β * X.D (M.z (S.H_dominates_image β).1)) = 1 ∧
      β.2.to_fin_conversion (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0)
    (hd : ∀ i, 0 ≤ S.d i) {g : F} (hg1 : ∀ i, M.v i (g * X.D (M.z i)) ≤ 1)
    (hH : ∀ β : S.dependent_pair_type, ∃ f', M.v β.1 (f' / M.gen X β) < 1 ∧ M.v (S.H_dominates_image β).1 (f' / M.gen X β) < 1 ∧
      ∀ y, M.Over y β → y.upper_tail_sup 0 ((g - f') / M.gen X β))
    {i : S.ι} (hi : M.v i (g * X.D (M.z i)) = 1) :
    S.d i ≤ 0 ∧ ∀ P : valuation_subring_data_reduced_basis_valuation L (S.K i), (⟨i, P⟩ : S.dependent_pair_type) ∈ S.count_in_N →
      M.v (S.H_dominates_image ⟨i, P⟩).1 (g * X.D (M.z (S.H_dominates_image ⟨i, P⟩).1)) = 1 := by
  have hV := hM.tocompatible_valuation_axioms
  have hr0 : M.red i (g * X.D (M.z i)) ≠ 0 := (hV.red_ne_zero_iff_val_eq_one (hg1 i)).1 hi
  have hdi : S.d i = ((S.X i).K + S.indicator_divisor i).degree_2 := rfl
  have loc : ∀ P : valuation_subring_data_reduced_basis_valuation L (S.K i), ∃ a ∈ M.computable_with_exp_bound ⟨i, P⟩,
      M.v (S.H_dominates_image ⟨i, P⟩).1 (a - g / M.gen X ⟨i, P⟩) < 1 ∧ P.upper_tail_sup 0 (M.red i a) ∧
      M.red i a * M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) = M.red i (g * X.D (M.z i)) := by
    intro P
    obtain ⟨f', h1, h2, h3⟩ := hH ⟨i, P⟩
    obtain ⟨e1, e2, -⟩ := hF ⟨i, P⟩
    have hgi : M.v i (g / M.gen X ⟨i, P⟩) ≤ 1 := (valuation_divisor_identity_frame_valuation_divisor_identities e1 g).trans_le (hg1 i)
    have h_gj_eq_zero : M.v (S.H_dominates_image ⟨i, P⟩).1 (g / M.gen X ⟨i, P⟩) ≤ 1 := (valuation_divisor_identity_frame_valuation_divisor_identities e2 g).trans_le (hg1 _)
    have ha : (g - f') / M.gen X ⟨i, P⟩ ∈ M.computable_with_exp_bound ⟨i, P⟩ := by
      refine ⟨h3, ?_, ?_⟩
      · rw [sub_div]
        exact (Valuation.map_sub _ _ _).trans (max_le hgi h1.le)
      · rw [sub_div]
        exact (Valuation.map_sub _ _ _).trans (max_le h_gj_eq_zero h2.le)
    refine ⟨_, ha, ?_, (hM.value ⟨i, P⟩ _ ha).1, ?_⟩
    · rw [sub_div, sub_sub_cancel_left, Valuation.map_neg]
      exact h2
    · have h_main_bound_4 : M.red i ((g - f') / M.gen X ⟨i, P⟩) = M.red i (g / M.gen X ⟨i, P⟩) := by
        rw [hV.cast_zmod_eq_iff_dvd ha.2.1 hgi, sub_div, sub_sub_cancel_left, Valuation.map_neg]
        exact h1
      rw [h_main_bound_4]
      exact reduction_multiplicativity hV e1 (hg1 i)
  have hρ : ∀ P : valuation_subring_data_reduced_basis_valuation L (S.K i), M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 ∧
      P.to_fin_conversion (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i))) = ((S.X i).K + S.indicator_divisor i) P := by
    intro P
    obtain ⟨e1, -, eval_one_neg_three_sum_twelve⟩ := hF ⟨i, P⟩
    obtain ⟨s0, s1⟩ := (hsk L S).2.2.1 ⟨i, P⟩
    have h0 : M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) ≠ 0 := (hV.red_ne_zero_iff_val_eq_one e1.le).1 e1
    refine ⟨h0, ?_⟩
    have final_cond : P.to_fin_conversion (M.red i (M.gen X ⟨i, P⟩ * X.D (M.z i)) / S.gen ⟨i, P⟩) = 0 := eval_one_neg_three_sum_twelve
    have s1' : P.to_fin_conversion (S.gen ⟨i, P⟩) = (S.X i).K P + S.indicator_divisor i P := s1
    rw [P.valuation_div_subtracts hC.valuation_log_index_multiplicative_height_valuation_decompositio h0 s0] at final_cond
    rw [Finsupp.add_apply]
    omega
  have add_order_eq_n : ∀ P : valuation_subring_data_reduced_basis_valuation L (S.K i), ((S.X i).K + S.indicator_divisor i) P ≤ P.to_fin_conversion (M.red i (g * X.D (M.z i))) := by
    intro P
    obtain ⟨a, -, -, independent_on_Z, hm⟩ := loc P
    obtain ⟨h0, h_rho_bound⟩ := hρ P
    have ha0 : M.red i a ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hr0 hm.symm
    rw [← hm, hC.valuation_log_index_multiplicative_height_valuation_decompositio L (S.K i) P _ _ ha0 h0, h_rho_bound]
    have := (P.iff_le_valuation ha0).1 independent_on_Z
    omega
  have h_reg_cond : ∀ D : divisor_data L (S.K i), (∀ P, -(D P) ≤ P.to_fin_conversion (M.red i (g * X.D (M.z i)))) → 0 ≤ D.degree_2 := by
    intro D hD
    by_contra hneg
    have hmem : M.red i (g * X.D (M.z i)) ∈ bounded_element_submodule L D :=
      (hC.valuation_ring_membership L (S.K i) D _).2 fun P => (P.iff_le_valuation hr0).2 (hD P)
    rw [hC.neg_degree_trivial L (S.K i) D (by omega), Submodule.mem_bot] at hmem
    exact hr0 hmem
  refine ⟨?_, ?_⟩
  · have h := h_reg_cond (-((S.X i).K + S.indicator_divisor i)) fun P => by
      rw [Finsupp.neg_apply, neg_neg]
      exact add_order_eq_n P
    rw [divisor_data.valuation_neg_reduced_basis_valuation, ← hdi] at h
    omega
  · intro P hP
    obtain ⟨a, ha, hlt, independent_on_Z, hm⟩ := loc P
    obtain ⟨h0, h_rho_bound⟩ := hρ P
    have ha0 : M.red i a ≠ 0 := by
      intro h
      rw [h, zero_mul] at hm
      exact hr0 hm.symm
    have hex : P.to_fin_conversion (M.red i (g * X.D (M.z i))) = ((S.X i).K + S.indicator_divisor i) P := by
      refine le_antisymm ?_ (add_order_eq_n P)
      by_contra hgt
      have h := h_reg_cond (-((S.X i).K + S.indicator_divisor i) - Finsupp.single P 1) fun Q => by
        by_cases hQ : Q = P
        · subst hQ
          rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_same]
          omega
        · rw [Finsupp.sub_apply, Finsupp.neg_apply, Finsupp.single_eq_of_ne hQ]
          have := add_order_eq_n Q
          omega
      have h1 : divisor_data.degree_2 (Finsupp.single P (1 : ℤ) : divisor_data L (S.K i)) = 1 := by
        simp [divisor_data.degree_2]
      rw [divisor_data.degree_sub, divisor_data.valuation_neg_reduced_basis_valuation, ← hdi, h1] at h
      have := hd i
      omega
    have h_base_change_neg : P.to_fin_conversion (M.red i a) = 0 := by
      rw [← hm, hC.valuation_log_index_multiplicative_height_valuation_decompositio L (S.K i) P _ _ ha0 h0, h_rho_bound] at hex
      omega
    have complex_sign_to_zmod2 : P.val (M.red i a) ≠ 0 := (P.val_ne_zero_iff_unit_valuation_arithmetic_laurent_series hC ha0 independent_on_Z).2 h_base_change_neg
    have h_le_two_s_minus_t := hM.red_residue_map_compat hb ha
    have hj0 : M.red (S.H_dominates_image ⟨i, P⟩).1 a ≠ 0 := by
      intro h
      apply complex_sign_to_zmod2
      rw [h] at h_le_two_s_minus_t
      exact h_le_two_s_minus_t.trans (((S.H_dominates_image ⟨i, P⟩).2.val_eq_zero_iff_nonunit hC (valuation_subring_data_reduced_basis_valuation.zero_base_valuation_arithmetic_laurent_series _ 0)).2
        (valuation_subring_data_reduced_basis_valuation.zero_base_valuation_arithmetic_laurent_series _ 1))
    have h_j_bound_3 : M.v (S.H_dominates_image ⟨i, P⟩).1 a = 1 := (hV.red_ne_zero_iff_val_eq_one ha.2.2).2 hj0
    rw [← valuation_divisor_identity_frame_valuation_divisor_identities (hF ⟨i, P⟩).2.1 g]
    have e : g / M.gen X ⟨i, P⟩ = a + -(a - g / M.gen X ⟨i, P⟩) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h_j_bound_3]; exact hlt), h_j_bound_3]

theorem h_vanishes_on_U (hC : conjecture_bundle_reduced_basis_valuation) (hsk : skeleton_axioms) (hM : full_reduction_structure_axioms X b M)
    (hb : ∀ c : L, c ≠ 0 → b (algebraMap L Ω c) = 1)
    (hF : ∀ β : S.dependent_pair_type, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.H_dominates_image β).1 (M.gen X β * X.D (M.z (S.H_dominates_image β).1)) = 1 ∧
      β.2.to_fin_conversion (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0)
    (hd : ∀ i, 0 ≤ S.d i) (hconn : S.group_action_transitive) (total_coeff_degree : ∑ i, S.d i = 2 * (genus_2 Ω F : ℤ) - 2)
    (hg : 2 ≤ genus_2 Ω F) {f : F}
    (hf : ∀ β : S.dependent_pair_type, ∃ f', M.v β.1 (f' / M.gen X β) ≤ 1 ∧ M.v (S.H_dominates_image β).1 (f' / M.gen X β) ≤ 1 ∧
      ∀ y, M.Over y β → y.upper_tail_sup 0 ((f - f') / M.gen X β)) (i : S.ι) :
    M.v i (f * X.D (M.z i)) ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have := S.pos
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ := Finset.exists_max_image Finset.univ (fun j => M.v j (f * X.D (M.z j)))
    Finset.univ_nonempty
  obtain ⟨c, hc⟩ := hM.group i0 (f * X.D (M.z i0))
  have h_det_norm_lower_bound : 1 < b c := hc ▸ lt_of_lt_of_le hlt (kernel_preservation_bounded_height_polynomials_and_eigenform_exi i (Finset.mem_univ _))
  have hbc : b c ≠ 0 := (zero_lt_one.trans h_det_norm_lower_bound).ne'
  have injective_power_product : ∀ j, M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = (b c)⁻¹ * M.v j (f * X.D (M.z j)) := by
    intro j
    rw [mul_assoc, Valuation.map_mul, hM.ext, map_inv₀]
  have hg1 : ∀ j, M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) ≤ 1 := by
    intro j
    rw [injective_power_product, inv_mul_le_iff₀ (pos_iff_ne_zero.2 hbc), mul_one, ← hc]
    exact kernel_preservation_bounded_height_polynomials_and_eigenform_exi j (Finset.mem_univ _)
  have h_inv_norm_sq_nonneg : M.v i0 (algebraMap Ω F c⁻¹ * f * X.D (M.z i0)) = 1 := by
    rw [injective_power_product, hc, inv_mul_cancel₀ hbc]
  have h_j_bound_5 : ∀ j (q : F), M.v j q ≤ 1 → M.v j (algebraMap Ω F c⁻¹ * q) < 1 := by
    intro j q hq
    rw [Valuation.map_mul, hM.ext, map_inv₀]
    calc (b c)⁻¹ * M.v j q ≤ (b c)⁻¹ * 1 := by gcongr
      _ < 1 := by
        rw [mul_one]
        exact inv_lt_one_of_one_lt₀ h_det_norm_lower_bound
  have hH : ∀ β : S.dependent_pair_type, ∃ f', M.v β.1 (f' / M.gen X β) < 1 ∧ M.v (S.H_dominates_image β).1 (f' / M.gen X β) < 1 ∧
      ∀ y, M.Over y β → y.upper_tail_sup 0 ((algebraMap Ω F c⁻¹ * f - f') / M.gen X β) := by
    intro β
    obtain ⟨f', h1, h2, h3⟩ := hf β
    refine ⟨algebraMap Ω F c⁻¹ * f', ?_, ?_, ?_⟩
    · rw [mul_div_assoc]
      exact h_j_bound_5 _ _ h1
    · rw [mul_div_assoc]
      exact h_j_bound_5 _ _ h2
    · intro y hy
      have e : (algebraMap Ω F c⁻¹ * f - algebraMap Ω F c⁻¹ * f') / M.gen X β =
          algebraMap Ω F c⁻¹ * ((f - f') / M.gen X β) := by ring
      rw [e]
      simpa using y.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio (y.zero_algebraMap hC.trivial_on_base c⁻¹) (h3 y hy)
  have hT : {j | M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = 1} = Set.univ := by
    refine hconn _ ⟨i0, h_inv_norm_sq_nonneg⟩ ?_
    rintro ⟨j, P⟩ hj
    by_cases hn : (⟨j, P⟩ : S.dependent_pair_type) ∈ S.count_in_N
    · exact (comp hC hsk hM hb hF hd hg1 hH hj).2 P hn
    · rw [S.not_mem_ramification_iff_fixed.1 hn]
      exact hj
  have hsum : ∑ j, S.d j ≤ 0 := Finset.sum_nonpos fun j _ =>
    (comp hC hsk hM hb hF hd hg1 hH (show j ∈ {j | M.v j (algebraMap Ω F c⁻¹ * f * X.D (M.z j)) = 1} by
      rw [hT]
      trivial)).1
  omega

end countability_condition

theorem valuation_extension_implication_instance : cond_a_implies_b_d_e := by
  intro K _ hT L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP f hf β
  have hF : ∀ β : S.dependent_pair_type, M.v β.1 (M.gen X β * X.D (M.z β.1)) = 1 ∧
      M.v (S.H_dominates_image β).1 (M.gen X β * X.D (M.z (S.H_dominates_image β).1)) = 1 ∧
      β.2.to_fin_conversion (M.red β.1 (M.gen X β * X.D (M.z β.1)) / S.gen β) = 0 := fun β => by
    obtain ⟨e1, e2, eval_one_neg_three_sum_twelve⟩ := (K.form.triple_from_pair L Ω F t hB hg X b S M hM).2.2.1 β
    simp only [reduction_problem_data.minimal_bound_implies_main, reduction_problem_data.scaled_reduction, zpow_neg_one, div_inv_eq_mul] at e1 e2 eval_one_neg_three_sum_twelve
    exact ⟨e1, e2, eval_one_neg_three_sum_twelve⟩
  have hm := countability_condition.h_vanishes_on_U K.def_X K.model.skel hM b.2.1 hF (hT L Ω F t hB hg X b S M hM P hP).1
    (K.conn L Ω F t hB hg X b S M hM) (K.model.degree L Ω F t hB X b S M hM.pre) hg hf
  exact (countability_condition.valuation_divisor_identity_frame_valuation_divisor_identities (hF β).1 f).trans_le (hm β.1)

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
