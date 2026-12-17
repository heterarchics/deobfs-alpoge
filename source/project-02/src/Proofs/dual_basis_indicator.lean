import Proofs.ultrametric_valuation_frame
import Proofs.valuation_extension_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

namespace prop_implication_chain_6_holds

variable {L : Type} [Field L] {S : galois_frame_structure L}

def scaled_y0 (β : S.dependent_pair_type) (i : S.ι) : divisor_data L (S.K i) :=
  divisor_data.witt_vector_curry fun P => if (⟨i, P⟩ : S.dependent_pair_type) = β then 1 else 0

theorem push_single_eval (β : S.dependent_pair_type) (i : S.ι) (P : valuation_subring_data_reduced_basis_valuation L (S.K i)) :
    scaled_y0 β i P = if (⟨i, P⟩ : S.dependent_pair_type) = β then 1 else 0 := by
  unfold scaled_y0
  rw [divisor_data.finite_support_sum_eval]
  refine Set.Subsingleton.finite ?_
  intro P hP Q hQ
  have hP' : (⟨i, P⟩ : S.dependent_pair_type) = β := by
    by_contra h
    exact hP (if_neg h)
  have hQ' : (⟨i, Q⟩ : S.dependent_pair_type) = β := by
    by_contra h
    exact hQ (if_neg h)
  exact eq_of_heq (Sigma.mk.inj (hP'.trans hQ'.symm)).2

theorem indicator_self_eq_one (β : S.dependent_pair_type) : scaled_y0 β β.1 β.2 = 1 := by
  rw [push_single_eval]
  exact if_pos rfl

theorem indicator_nonneg_dual_basis_indicator_properties (β : S.dependent_pair_type) (i : S.ι) : 0 ≤ scaled_y0 β i := by
  intro P
  rw [push_single_eval]
  split_ifs <;> simp

theorem indicator_le_one_dual_basis_indicator_properties (β : S.dependent_pair_type) (i : S.ι) : (scaled_y0 β i).degree_2 ≤ 1 := by
  obtain ⟨j, Q⟩ := β
  by_cases h : i = j
  · subst h
    have e : scaled_y0 ⟨i, Q⟩ i = Finsupp.single Q 1 := by
      ext P
      rw [push_single_eval, Finsupp.single_apply]
      by_cases hP : P = Q
      · subst hP
        simp
      · have h1 : ¬((⟨i, P⟩ : S.dependent_pair_type) = ⟨i, Q⟩) :=
          fun h' => hP (eq_of_heq (Sigma.mk.inj h').2)
        have h2 : ¬(Q = P) := fun h' => hP h'.symm
        rw [if_neg h1, if_neg h2]
    rw [e, divisor_data.degree_2, Finsupp.sum_single_index rfl]
  · have e : scaled_y0 ⟨j, Q⟩ i = 0 := by
      ext P
      have h1 : ¬((⟨i, P⟩ : S.dependent_pair_type) = ⟨j, Q⟩) := fun h' => h (congrArg Sigma.fst h')
      rw [push_single_eval, if_neg h1]
      rfl
    rw [e, divisor_data.degree_2, Finsupp.sum_zero_index]
    norm_num

theorem weight_nonneg_dual_basis_indicator_properties (i : S.ι) (P : valuation_subring_data_reduced_basis_valuation L (S.K i)) : 0 ≤ S.indicator_divisor i P := by
  unfold galois_frame_structure.indicator_divisor
  by_cases h : (Function.support fun P : valuation_subring_data_reduced_basis_valuation L (S.K i) =>
      (if (⟨i, P⟩ : S.dependent_pair_type) ∈ S.count_in_N then (1 : ℤ) else 0)).Finite
  · rw [divisor_data.finite_support_sum_eval _ h]
    split_ifs <;> simp
  · unfold divisor_data.witt_vector_curry
    rw [dif_neg h]
    simp

theorem weight_on_support_eq_one {β : S.dependent_pair_type} (hβ : β ∈ S.count_in_N) : S.indicator_divisor β.1 β.2 = 1 := by
  unfold galois_frame_structure.indicator_divisor
  rw [divisor_data.finite_support_sum_eval]
  · exact if_pos hβ
  · refine (Set.Finite.preimage sigma_mk_injective.injOn S.count_in_N.finite_toSet).subset ?_
    intro Q hQ
    by_contra h
    exact hQ (if_neg h)

end prop_implication_chain_6_holds

theorem prop_implication_chain_6_holds : admissibility_implies_evaluation_surjectivity := by
  intro k hR hO left_kernel_of_one_minus_eps L Ω F _ _ _ _ _ _ t hB X b S M hM G hG β
  have hC : conjecture_bundle_reduced_basis_valuation := k.def_X
  have hMod : full_reduction_structure_axioms X b.1 M := k.int_valuation hB X hM
  have hV := hM.tocompatible_valuation_axioms
  have h_aeval_in_p := hG.ne β
  have h_order_monotone := hG.ne (S.H_dominates_image β)
  have ratio_in_main : G β / G (S.H_dominates_image β) ∈ M.computable_with_exp_bound (S.H_dominates_image β) := by
    have h := hG.H_dominates_image (S.H_dominates_image β)
    rwa [S.involution_is_identity] at h
  have hA : ∀ c ∈ M.computable_with_exp_bound β, ∀ γ : S.dependent_pair_type,
      (if γ = β ∨ γ = S.H_dominates_image β then c * G β else 0) / G γ ∈ M.computable_with_exp_bound γ ∧
      (if S.H_dominates_image γ = β ∨ S.H_dominates_image γ = S.H_dominates_image β then c * G β else 0) =
        (if γ = β ∨ γ = S.H_dominates_image β then c * G β else 0) := by
    intro c hc γ
    have hsym : (S.H_dominates_image γ = β ∨ S.H_dominates_image γ = S.H_dominates_image β) ↔ (γ = β ∨ γ = S.H_dominates_image β) := by
      constructor
      · rintro (h | h)
        · right
          rw [← h, S.involution_is_identity]
        · left
          exact S.conjugation_injective h
      · rintro (h | h)
        · right
          rw [h]
        · left
          rw [h, S.involution_is_identity]
    by_cases h : γ = β ∨ γ = S.H_dominates_image β
    · rw [if_pos h, if_pos (hsym.mpr h)]
      refine ⟨?_, rfl⟩
      rcases h with rfl | rfl
      · rw [mul_div_assoc, div_self h_aeval_in_p, mul_one]
        exact hc
      · rw [mul_div_assoc]
        exact (M.ring hC (S.H_dominates_image β)).mul_mem
          (show c ∈ M.computable_with_exp_bound (S.H_dominates_image β) by rw [M.module_map_invariance]; exact hc) ratio_in_main
    · rw [if_neg h, if_neg (mt hsym.mp h), zero_div]
      exact ⟨(M.ring hC γ).zero_mem, rfl⟩
  constructor
  · intro hd
    obtain ⟨φ, hφ, phi_ne_zero⟩ := left_kernel_of_one_minus_eps L Ω F t hB X b S M hM G (prop_implication_chain_6_holds.scaled_y0 β)
      (fun γ => if γ = β ∨ γ = S.H_dominates_image β then 1 * G β else 0) hG
      (fun i => ⟨prop_implication_chain_6_holds.indicator_nonneg_dual_basis_indicator_properties β i, by
        have h1 := prop_implication_chain_6_holds.indicator_le_one_dual_basis_indicator_properties β i
        have h2 := hd i
        omega⟩)
      (hA 1 ((M.ring hC β).one_mem))
    refine ⟨φ, hφ, ?_⟩
    have h1 := phi_ne_zero β
    simp only [true_or, if_true, one_mul] at h1
    rw [sub_div, div_self h_aeval_in_p] at h1
    have hi : (1 : ℤ) ≤ prop_implication_chain_6_holds.scaled_y0 β β.1 β.2 + S.indicator_divisor β.1 β.2 := by
      have := prop_implication_chain_6_holds.weight_nonneg_dual_basis_indicator_properties β.1 β.2
      rw [prop_implication_chain_6_holds.indicator_self_eq_one]
      omega
    show β.2.val (M.red β.1 (φ / G β)) = 1
    apply β.2.val_one_eq hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx
    rw [map_one, ← hV.red_one_eq_one β.1, ← hV.red_sub (hφ β).2.1 (by simp)]
    exact β.2.val_mono_valuation_algebraic_properties_3 hi h1
  · intro hd
    have embed_extended_into_augmented := hM.par β
    obtain ⟨φ, hφ, phi_ne_zero⟩ := left_kernel_of_one_minus_eps L Ω F t hB X b S M hM G
      (fun i => prop_implication_chain_6_holds.scaled_y0 β i + prop_implication_chain_6_holds.scaled_y0 (S.H_dominates_image β) i)
      (fun γ => if γ = β ∨ γ = S.H_dominates_image β then M.par β * G β else 0) hG
      (fun i => ⟨add_nonneg (prop_implication_chain_6_holds.indicator_nonneg_dual_basis_indicator_properties β i) (prop_implication_chain_6_holds.indicator_nonneg_dual_basis_indicator_properties _ i), by
        have h1 := prop_implication_chain_6_holds.indicator_le_one_dual_basis_indicator_properties β i
        have h2 := prop_implication_chain_6_holds.indicator_le_one_dual_basis_indicator_properties (S.H_dominates_image β) i
        have h3 := hd i
        show S.d i + (prop_implication_chain_6_holds.scaled_y0 β i + prop_implication_chain_6_holds.scaled_y0 (S.H_dominates_image β) i).degree_2 < gauss_valuation_exponent M G i
        rw [divisor_data.add_is_additive]
        omega⟩)
      (hA _ embed_extended_into_augmented.1)
    refine ⟨φ, hφ, ?_, ?_⟩
    · have h1 := phi_ne_zero β
      simp only [true_or, if_true, Finsupp.coe_add, Pi.add_apply] at h1
      have hi : (2 : ℤ) ≤
          prop_implication_chain_6_holds.scaled_y0 β β.1 β.2 + prop_implication_chain_6_holds.scaled_y0 (S.H_dominates_image β) β.1 β.2 + S.indicator_divisor β.1 β.2 := by
        have e1 := prop_implication_chain_6_holds.indicator_self_eq_one β
        have e2 := prop_implication_chain_6_holds.indicator_nonneg_dual_basis_indicator_properties (S.H_dominates_image β) β.1 β.2
        have eval_one_neg_three_sum_twelve := prop_implication_chain_6_holds.weight_nonneg_dual_basis_indicator_properties β.1 β.2
        by_cases hn : β ∈ S.count_in_N
        · have eval_one_plus_three_sum_twelve := prop_implication_chain_6_holds.weight_on_support_eq_one hn
          simp only [Finsupp.coe_zero, Pi.zero_apply] at e2
          omega
        · have ho : S.H_dominates_image β = β := S.not_mem_ramification_iff_fixed.mp hn
          rw [ho, e1]
          omega
      rw [sub_div, mul_div_assoc, div_self h_aeval_in_p, mul_one,
        hV.red_sub (hφ β).2.1 embed_extended_into_augmented.1.2.1] at h1
      have norm_inv_two_real_le_one := β.2.val_mono_valuation_algebraic_properties_3 hi h1
      have hp1 : β.2.upper_tail_sup 1 (M.red β.1 (M.par β)) := Or.inr embed_extended_into_augmented.2.1.ge
      have hs1 : β.2.upper_tail_sup 1 (M.red β.1 (φ / G β)) := by
        have h := hC.multiplicative_to_additive_valuation _ _ β.2 1 _ _ (β.2.val_mono_valuation_algebraic_properties_3 (by norm_num) norm_inv_two_real_le_one) hp1
        rwa [sub_add_cancel] at h
      have hp0 : M.red β.1 (M.par β) ≠ 0 := by
        intro h
        have h' := embed_extended_into_augmented.2.1
        rw [h, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at h'
        norm_num at h'
      by_contra kernel_nonzero
      have pfaffian_as_determinant_of_submatrix : β.2.upper_tail_sup 2 (M.red β.1 (φ / G β)) := by
        rcases hs1 with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      have h := β.2.val_sub_valuation_algebraic_properties_3 hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation pfaffian_as_determinant_of_submatrix norm_inv_two_real_le_one
      rw [sub_sub_cancel] at h
      rcases h with h | h
      · exact hp0 h
      · have h' := embed_extended_into_augmented.2.1
        omega
    · intro hn
      obtain ⟨c, hc0, hcb, preservation⟩ := embed_extended_into_augmented.2.2 hn
      have hpo := hM.par (S.H_dominates_image β)
      have hvo : M.v (S.H_dominates_image β).1 (M.par (S.H_dominates_image β)) = 1 := by
        have hle := hpo.1.2.1
        rcases hle.lt_or_eq with h | h
        · exfalso
          have h0 := (hV.extend_valuation_zero _ _ hle).mpr h
          have h' := hpo.2.1
          rw [h0, valuation_subring_data_reduced_basis_valuation.valuation_alt_zero_maps_to_zero] at h'
          norm_num at h'
        · exact h
      have hvp : M.v (S.H_dominates_image β).1 (M.par β) < 1 := by
        have h := congrArg (M.v (S.H_dominates_image β).1) preservation
        rw [Valuation.map_mul, hvo, mul_one, hV.ext] at h
        rw [h]
        exact hcb
      have h2 := phi_ne_zero (S.H_dominates_image β)
      simp only [or_true, if_true, Finsupp.coe_add, Pi.add_apply] at h2
      have hi : (2 : ℤ) ≤ prop_implication_chain_6_holds.scaled_y0 β (S.H_dominates_image β).1 (S.H_dominates_image β).2 +
          prop_implication_chain_6_holds.scaled_y0 (S.H_dominates_image β) (S.H_dominates_image β).1 (S.H_dominates_image β).2 + S.indicator_divisor (S.H_dominates_image β).1 (S.H_dominates_image β).2 := by
        have e1 := prop_implication_chain_6_holds.indicator_self_eq_one (S.H_dominates_image β)
        have e2 := prop_implication_chain_6_holds.indicator_nonneg_dual_basis_indicator_properties β (S.H_dominates_image β).1 (S.H_dominates_image β).2
        have eval_one_plus_three_sum_twelve := prop_implication_chain_6_holds.weight_on_support_eq_one (S.action_membership_equiv.mpr hn)
        simp only [Finsupp.coe_zero, Pi.zero_apply] at e2
        omega
      have hq : M.v (S.H_dominates_image β).1 ((φ - M.par β * G β) / G (S.H_dominates_image β)) ≤ 1 := by
        rw [sub_div, mul_div_assoc]
        exact hV.v_sub_le_one (hφ (S.H_dominates_image β)).2.1 (hV.val_mul_le_one embed_extended_into_augmented.1.2.2 ratio_in_main.2.1)
      have hu : M.v (S.H_dominates_image β).1 (G (S.H_dominates_image β) / G β) ≤ 1 := (hG.H_dominates_image β).2.2
      have h_u_good : G (S.H_dominates_image β) / G β ∈ M.computable_with_exp_bound (S.H_dominates_image β) := by
        rw [M.module_map_invariance]
        exact hG.H_dominates_image β
      have heq : φ / G β =
          M.par β + (φ - M.par β * G β) / G (S.H_dominates_image β) * (G (S.H_dominates_image β) / G β) := by
        field_simp
        ring
      rw [heq, hV.cast_zmod_add _ _ _ embed_extended_into_augmented.1.2.2 (hV.val_mul_le_one hq hu), hV.cast_zmod_mul _ _ _ hq hu,
        (hV.extend_valuation_zero _ _ hvp.le).mpr hvp, zero_add]
      have h := (S.H_dominates_image β).2.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ((S.H_dominates_image β).2.val_mono_valuation_algebraic_properties_3 hi h2)
        (hMod.value (S.H_dominates_image β) _ h_u_good).1
      rwa [add_zero] at h

end bounded_height_framework.scheme_height_bounds.main_theorems_and_valuation_conditions
