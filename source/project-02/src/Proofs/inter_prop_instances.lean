import Proofs.inter_field_isomorphism

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Inter

open Module reduced_basis_valuation IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem inter_instance_prop_i : inter_prop_i := by
  intro k l hF hM hP hG hL hE left_kernel_of_one_minus_eps hU hS h_norm_bound_3 L Ω K _ _ _ _ _ t x ht hx B hB C₀ ι _ s₀ hs₀ a ha D hD
  have hC := k.def_X
  obtain ⟨n, m, φ₀, hn, hm, hφ₀, hV⟩ := hU L Ω K t x ht hx D hD
  obtain ⟨-, j_cusp_form_discriminant_decay, h_main_implication⟩ := left_kernel_of_one_minus_eps Ω K x hx
  obtain ⟨C, j, -, hT, hj, -⟩ := h_main_implication C₀ C₀ (insert φ₀ (D.support.biUnion fun T => T.1))
  obtain ⟨φ, rfl⟩ := hT φ₀ (Finset.mem_insert_self _ _)
  have hφ := (map_ne_zero _).1 hφ₀
  choose s' a1 _ a3 a_le_t_minus_invR_times_J_with_Q using fun T : D.support => C.lift T.1 fun a h =>
    hT a (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨T.1, T.2, h⟩))
  obtain ⟨d, -, -, d2⟩ := hE L Ω _ t ht _ j C₀.y (j_cusp_form_discriminant_decay C₀).1
  have ha' : ∀ Q, a ≤ weighted_sum_sieve_parameters_and_approximation L (j ∘ s₀) t Q := fun Q => by
    obtain ⟨P, hP⟩ := (d2 ι s₀ hs₀).1 Q
    exact hP ▸ ha P
  have hs : j ∘ s₀ ≠ 0 := ring_hom_preserves_nonzero_valuation_implication_chains (j : C₀.F →+* C.F) hs₀
  rw [show algebraMap C₀.F K ∘ s₀ = algebraMap C.F K ∘ (j ∘ s₀) from funext fun i => (hj _).symm]
  generalize j ∘ s₀ = s at hs ha'
  obtain ⟨Φ₀, c₀⟩ := exists_finset_satisfying hs
  choose Φ' c' using fun T => exists_finset_satisfying (a3 T)
  have c1 := c₀.mono (Finset.subset_union_left (s₂ := Finset.univ.biUnion Φ'))
  have c2 := fun T => (c' T).mono ((Finset.subset_biUnion_of_mem Φ' (Finset.mem_univ T)).trans
    (Finset.subset_union_right (s₁ := Φ₀)))
  obtain ⟨σ, hσ, hz⟩ := exists_good_tuple hP hG ht c1 (property_closed_under_division Ω φ + ∑ T : D.support, m T • neg_low_s Ω (s' T)).support
  obtain ⟨e1, e2⟩ := hM L Ω _ t ht ι s hs D.support _ s' (fun T => m T) φ σ _ _ (fun _ => 1) c1 c2 hσ hφ rfl
    (fun y => or_iff_not_imp_left.2 fun h => hz y (Finsupp.mem_support_iff.2 h))
    (fun b => ⟨one_ne_zero, fun V h e he => by
      obtain ⟨V', hV'⟩ := hL _ K (algebraMap C.F K) V
      have := hV V' ((l.under L Ω t ht K V').1.2 ⟨b, fun c hc => by
        rw [IsScalarTower.algebraMap_apply Ω C.F K, hV']
        exact h c hc⟩) (fun T => (e T).1) fun T => ⟨(e T).2, a1 T _ ▸ (map_ne_zero _).2 (he T).1, fun u hu => by
          have := (hV' _).2 ((he T).2 ⟨u, hu⟩)
          rwa [map_div₀, a1, a1] at this⟩
      rw [← hV']
      simpa [a1] using this⟩) (by simpa [valuation_one_eq_zero_reduced_basis_valuation] using (has_integral_value.zero_2 (k.local_existence_main ht)).1)
  simp only [map_one, valuation_one_eq_zero_reduced_basis_valuation, (has_integral_value.zero_2 (k.local_existence_main ht)).2, zero_mul, add_zero] at e2
  have eval_one_neg_three_sum_twelve : ((property_closed_under_division Ω φ + ∑ T : D.support, m T • neg_low_s Ω (s' T)).degree_2 : ℝ) = ∑ T : D.support, m T * (neg_low_s Ω (s' T)).degree_2 := by
    rw [divisor_data.add_is_additive, hC.valuation_sep Ω _ φ hφ, zero_add]
    induction (Finset.univ : Finset D.support) using Finset.induction_on with
    | empty => simp [divisor_data.degree_2]
    | insert j A hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, divisor_data.add_is_additive, divisor_data.divisor_smul_coeff, Int.cast_add, ih,
        Int.cast_add]
  generalize property_closed_under_division Ω φ + ∑ T : D.support, m T • neg_low_s Ω (s' T) = E at e1 e2 eval_one_neg_three_sum_twelve
  have eval_one_plus_three_sum_twelve : a * E.degree_2 ≤ E.sum fun y i => i * weighted_sum_sieve_parameters_and_approximation L s t y := by
    rw [divisor_data.degree_2, Finsupp.sum, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => (mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_left (ha' y) (Int.cast_nonneg (e1 y)))
  have lin : ∀ N, n * B N D = ∑ T : D.support, m T * B N (Finsupp.single T.1 1) := fun N => by
    rw [Finset.sum_coe_sort D.support fun T => m T * B N (Finsupp.single T 1)]
    conv_lhs => rw [← Finsupp.sum_single D, Finsupp.sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← mul_one (D T), ← smul_eq_mul (D T), ← Finsupp.smul_single, map_smul, Rat.smul_def, ← mul_assoc]
    congr 1
    exact_mod_cast (hm T).symm
  have r1 : finrank Ω⟮C.y⟯ C.F * (n * B (ef K t) D) = E.degree_2 := by
    rw [lin, eval_one_neg_three_sum_twelve, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun T _ => by
      rw [mul_left_comm, ← a_le_t_minus_invR_times_J_with_Q, h_norm_bound_3 L Ω K t x ht hx B hB C _ _ (a3 T), Int.cast_mul]
  have r2 : finrank Ω⟮C.y⟯ C.F * (n * B (mk_word (algebraMap C.F K ∘ s)) D) = ∑ T : D.support, m T * color_count L t (s' T) s σ := by
    rw [lin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun T _ => by
      rw [mul_left_comm, ← a_le_t_minus_invR_times_J_with_Q, hS L Ω K t x ht hx B hB, hB.color_count C c1 (c2 T) hσ]
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 (j_cusp_form_discriminant_decay C).2)) (Nat.cast_pos.2 hn)
  rw [r2, mul_left_comm (n : ℝ), mul_left_comm, r1]
  exact eval_one_plus_three_sum_twelve.trans e2

theorem inter_instance_prop_j : inter_prop_j := by
  intro k hF hN hP hG hV left_kernel_of_one_minus_eps hS h_norm_bound_3 hK L Ω K _ _ _ _ _ t x ht hx B hB
  obtain ⟨⟨C₁⟩, j_cusp_form_discriminant_decay, h_main_implication⟩ := left_kernel_of_one_minus_eps Ω K x hx
  refine ⟨hS L Ω K t x ht hx B hB, fun T D hD => ?_, fun F _ _ _ _ _ y hy ι _ s hs => ?_⟩
  · obtain ⟨C, -, -, hT, -⟩ := h_main_implication C₁ C₁ T.1
    obtain ⟨s, -, -, a2, a3⟩ := C.lift T hT
    simpa [a3] using hK L Ω K t x ht hx B hB C _ s a2 0 (fun P => ((hF L Ω _ t ht _ s a2).1 P).2.2.2.2.2) D hD
  refine ⟨h_norm_bound_3 L Ω K t x ht hx B hB ⟨F, y, hy⟩ ι s hs, fun κ _ s' hs' => ?_, hK L Ω K t x ht hx B hB ⟨F, y, hy⟩ ι s hs,
    fun hd => ?_⟩
  · obtain ⟨Φ, c1, c2⟩ := common_finset_for_two_nonzero_functions hs hs'
    obtain ⟨Z, derivation_pair_in_closure, total_scale⟩ := hG L Ω F t ht ι s hs Φ ∅ c1
    refine ⟨Z, derivation_pair_in_closure, fun l hl σ e => ?_⟩
    have hσ : good_function_structure_probabilistic_independence_bounds L t Φ s σ := e ▸ (total_scale l hl).1
    exact ⟨hσ.1, (integral_of_sigma_evaluation k hN ht hs hσ.1 hσ.2.1).1, hB.color_count ⟨F, y, hy⟩ c1 c2 hσ⟩
  · obtain ⟨Φ, c1⟩ := exists_finset_satisfying hs
    obtain ⟨σ, hσ, -⟩ := exists_good_tuple hP hG ht c1 ∅
    obtain ⟨c, hc⟩ := hV L Ω F t ht ι s hs Φ σ c1 hσ hd
    exact ⟨c, fun n => ⟨hN L Ω F t ht ι s hs n, (hc n).trans_eq (by rw [← hB.color_count ⟨F, y, hy⟩ c1 c1 hσ])⟩⟩

end bounded_height_framework.scheme_height_bounds.Inter
