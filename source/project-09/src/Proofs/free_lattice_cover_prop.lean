import Proofs.pderiv_height_degree_bounds

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial V.extended_scheme_height_properties V.algebraic_independence_bounding implication_to_2 degree_bounds_and_partial_derivatives

theorem implication_prop_f_holds : degree_bounds_and_partial_derivatives := by
  intro hC hB h_finrank_bound_2 hE
  obtain ⟨E, h_special_derivation, h_trans_3⟩ := h_finrank_bound_2.enumerate
  obtain ⟨t, htc, height_one_spectrum_of_maximal⟩ := hE.list_prefixes_n (β := signed_nat_list)
  have hn : Computable fun q : (ℕ × ℕ) × ℕ => 2 ^ q.2 * q.2 + q.1.2 + 1 :=
    number_field_discriminant_height_bounds.computable_function_closure_3.add (number_field_discriminant_height_bounds.computable_function_closure_3.add (number_field_discriminant_height_bounds.computable_function_closure_3.mul (number_field_discriminant_height_bounds.computable_function_closure_3.pow (Computable.const 2) Computable.snd) Computable.snd)
      (Computable.snd.comp Computable.fst)) (Computable.const 1)
  refine ⟨fun q => t (E (2 ^ q.2 * q.2 + q.1.2 + 1), q.1.1),
    htc.comp ((h_special_derivation.comp hn).pair (Computable.fst.comp Computable.fst)), ?_⟩
  intro s N T x hT hD
  by_cases hnd : T.Nodup
  swap
  · exact Or.inl (non_nodup_list_witness s x hnd)
  have hF : ∀ i, i < N → ∃ F : MvPolynomial (Fin (T.length + 1)) ℤ, F ≠ 0 ∧ main_estimates_and_descent s F ∧
      aeval ((fun o => o.elim (x i) fun l => x (T.get l)) ∘ _root_.finSuccEquiv T.length) F = 0 := by
    intro i hi
    obtain ⟨F, h0, hb, hz⟩ := hD (i :: T) rfl fun j hj => by
      rcases List.mem_cons.1 hj with rfl | hj
      exacts [hi, hT j hj]
    exact ⟨F, h0, hb, by rw [← fin_succ_equiv_cons_decomposition]; exact hz⟩
  choose! F hF0 h_norm_bound_3 h_normalized_ratio using hF
  have hPb : ∀ i < N, bounded_univariate_poly_of_mv s (optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))) :=
    fun i hi => option_equiv_preserves_height hB (rename_preserved hB (h_norm_bound_3 i hi) _)
  have hP0 : ∀ i < N, optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i)) ≠ 0 := by
    intro i hi h
    apply hF0 i hi
    have h1 := (optionEquivLeft ℤ (Fin T.length)).injective (h.trans (map_zero _).symm)
    exact rename_injective _ (Equiv.injective _) (h1.trans (map_zero _).symm)
  have bounded_integral_power_and_root : ∀ i < N, ((optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))).map
      (aeval fun l => x (T.get l)).toRingHom).eval (x i) = 0 := fun i hi => by
    rw [← aeval_option_equiv_decomposition, aeval_rename]
    exact h_normalized_ratio i hi
  by_cases cubic_diophantine_bound_for_helper_fn : ∀ i < N, aeval (fun l => x (T.get l))
      (optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))).leadingCoeff ≠ 0
  swap
  · simp only [not_forall, not_not, exists_prop] at cubic_diophantine_bound_for_helper_fn
    obtain ⟨i, hi, hz⟩ := cubic_diophantine_bound_for_helper_fn
    exact Or.inl ⟨_, Polynomial.leadingCoeff_ne_zero.2 (hP0 i hi),
      poly_degree_monotone_algebraic_independence_bounding hB ((Nat.le_add_left s (s * s)).trans (Nat.le_succ _)) ((hPb i hi).2 _), hz⟩
  refine Or.inr ⟨hnd, ?_⟩
  have hp0 : ∀ i < N, ((optionEquivLeft ℤ (Fin T.length) (rename (_root_.finSuccEquiv T.length) (F i))).map
      (aeval fun l => x (T.get l)).toRingHom) ≠ 0 := fun i hi h => cubic_diophantine_bound_for_helper_fn i hi (by
    have h1 := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (aeval fun l => x (T.get l)).toRingHom (cubic_diophantine_bound_for_helper_fn i hi)
    rw [h, Polynomial.leadingCoeff_zero] at h1
    exact h1.symm)
  have h_entropy_bound : ∀ i, i < N → ∃ c ∈ E (2 ^ s * s + T.length + 1), alg_hom_smoothness c (x i) (indicator_fin2 T x) := by
    intro i hi
    obtain ⟨k, hk, transition_matrix_existence, from_membership⟩ := root_multiplicity_exists (hp0 i hi) (bounded_integral_power_and_root i hi)
    have homomorphism_lift_via_surjection : k ≤ s := by
      have := (Polynomial.natDegree_map_le (f := (aeval fun l => x (T.get l)).toRingHom)).trans (hPb i hi).1
      omega
    have hH : main_estimates_and_descent (2 ^ s * s + T.length + 1) (rename (_root_.finSuccEquiv T.length).symm
        ((pderiv none)^[k] (rename (_root_.finSuccEquiv T.length) (F i)))) :=
      poly_degree_monotone_algebraic_independence_bounding hB ((Nat.mul_le_mul_right s (Nat.pow_le_pow_right (by norm_num) homomorphism_lift_via_surjection)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_succ _)))
        (rename_preserved hB (iterated_pderiv_height_bound_degree_bounds_and_partial_derivatives hB none k (rename_preserved hB (h_norm_bound_3 i hi) _)) _)
    obtain ⟨c, h_ce_upper, h_s_c_ne_zero⟩ := h_trans_3 _ (T.length + 1) (Nat.add_le_add_right (Nat.le_add_left _ _) 1) _ hH
    have h0 : ∀ H : MvPolynomial (Fin (T.length + 1)) ℤ,
        pderiv 0 (rename Fin.val H) = rename Fin.val (pderiv 0 H) := fun H => by
      simpa using pderiv_rename Fin.val_injective (0 : Fin (T.length + 1)) H
    have k_nonneg : ∀ D : MvPolynomial (Option (Fin T.length)) ℤ,
        pderiv 0 (rename (_root_.finSuccEquiv T.length).symm D) =
          rename (_root_.finSuccEquiv T.length).symm (pderiv none D) := fun D => by
      simpa using pderiv_rename (_root_.finSuccEquiv T.length).symm.injective none D
    refine ⟨c, h_ce_upper, ?_, ?_⟩
    · rw [val_eq_aeval_val_X hC, h_s_c_ne_zero, aeval_rename, aeval_rename, cons_list_elim_composition, aeval_option_equiv_decomposition,
        iterated_pderiv_none_eq_iterated_derivative, ← Polynomial.iterate_derivative_map]
      exact transition_matrix_existence
    · rw [val_eq_aeval_val_X hC, val_X_partial_derivative hC, h_s_c_ne_zero, h0, aeval_rename, k_nonneg, aeval_rename, cons_list_elim_composition, aeval_option_equiv_decomposition,
        ← Function.iterate_succ_apply' (pderiv none), iterated_pderiv_none_eq_iterated_derivative,
        ← Polynomial.iterate_derivative_map]
      exact from_membership
  choose! cd h_cd hcd using h_entropy_bound
  refine ⟨List.ofFn fun j : Fin N => cd j, (height_one_spectrum_of_maximal _ _ _).2 ⟨List.length_ofFn, fun b hb => ?_⟩,
    fun i hi => Or.inr ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
    exact h_cd j j.isLt
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
    exact hcd i hi

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
