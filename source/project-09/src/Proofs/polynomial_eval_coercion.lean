import Proofs.adjoin_polynomial_representation

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial V.extended_scheme_height_properties

namespace adjoin_polynomial_representation

theorem list_ofFn_getD_in_range {α : Type} {k : ℕ} (F : Fin k → α) (d : α) {j : ℕ} (h : j < k) :
    (List.ofFn F).getD j d = F ⟨j, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

theorem list_ofFn_getD_out_of_range {α : Type} {k : ℕ} (F : Fin k → α) (d : α) {j : ℕ} (h : k ≤ j) :
    (List.ofFn F).getD j d = d := by
  simp [List.getD_eq_getElem?_getD, not_lt.mpr h]

variable {N : ℕ} {η : ℕ → ℂ} {T : List ℕ}

theorem ofFn_getD_eq_list : (fun l => (List.ofFn (eta_T_in_field N η T)).getD l 0) = eta_T_extended N η T := by
  funext l
  rcases lt_or_ge l T.length with h | h
  · rw [list_ofFn_getD_in_range _ _ h, embed_list_eval_fin_coe N η T h]
  · rw [list_ofFn_getD_out_of_range _ _ h, eta_T_extended, list_lookup_out_of_range _ _ h]

theorem aeval_commutes_with_complex_coercion {σ : Type} (v : σ → adjoin_initial_segment N η) (P : MvPolynomial σ ℤ) :
    ((aeval v P : adjoin_initial_segment N η) : ℂ) = aeval (fun k => (v k : ℂ)) P :=
  ring_hom_comm_aeval (adjoin_initial_segment N η).val.toRingHom v P

end adjoin_polynomial_representation

open adjoin_polynomial_representation in
theorem implication_chain_prop_holds_computable_polynomial_axioms_and_schanuel : adjoin_polynomial_representation := by
  intro orbit_separation h_intro_var2 approx_eigen_valuation N T Q η type_nonempty hT hgen hQ h_ratio_well_def
  have hB := is_transcendence_basis_adjoin_polynomial_representation orbit_separation hT hgen hQ
  obtain ⟨⟨δ, hδ⟩, h_delta_bound_6⟩ := h_intro_var2 (adjoin_initial_segment N η) T.length (eta_T_in_field N η T) hB
  obtain ⟨M, m, x, f, hx0, hxb, hη, hind, h_deformation⟩ := approx_eigen_valuation (adjoin_initial_segment N η) T.length N δ
    (fun i : Fin N => embed_generator N η i) (List.length_pos_iff.mpr type_nonempty) (adjoin_range_is_top_adjoin_polynomial_representation N η) h_ratio_well_def
  have log_height_bound_2 : IsTranscendenceBasis ℚ fun i : Fin T.length => f i.succ / f 0 :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite hB.cardinalMk_eq_trdeg.ge
  have h_adjoin_subfamily_bound := (h_intro_var2 (adjoin_initial_segment N η) T.length _ log_height_bound_2).2
  obtain ⟨D, hD, hP⟩ := loc_finite_support orbit_separation hT hQ x
  choose P hP using hP
  obtain ⟨Dc, hdc_2⟩ := injective_encoding_into_fintype orbit_separation D
  choose exponential_nilpotent hPc using fun j => injective_encoding_into_fintype orbit_separation (P j)
  choose mu_transform h_special_derivation using fun j => h_delta_bound_6 (x j)
  simp only [ofFn_getD_eq_list] at h_special_derivation
  choose sign_order_encard_bounds h_transform_set using fun l => h_adjoin_subfamily_bound (eta_T_in_field N η T l)
  have htop : IntermediateField.adjoin ℚ (Set.range x) = ⊤ := by
    rw [eq_top_iff, ← adjoin_range_is_top_adjoin_polynomial_representation N η, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rcases hη i with h | ⟨j, h⟩
    · rw [h]
      exact zero_mem _
    · rw [h]
      exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  choose A B hAB using fun i => exists_r_mu_bound x (htop ▸ IntermediateField.mem_top (x := f i))
  choose local_chart_independence_structure h_chart_def using fun i => injective_encoding_into_fintype orbit_separation (rename Fin.val (A i))
  choose centralizer_extension hBc using fun i => injective_encoding_into_fintype orbit_separation (rename Fin.val (B i))
  choose e U hU using fun i b => span_element_as_rational_combination_of_evaluations (fun j => x j / x b) _ (h_deformation i b)
  choose Uc hUc using fun i b I => injective_encoding_into_fintype orbit_separation (rename Fin.val (U i b I))
  obtain ⟨c, hc⟩ : ∃ c : certificate_type, c = (Dc, List.ofFn exponential_nilpotent, List.ofFn mu_transform, m, List.ofFn (fun i => (local_chart_independence_structure i, centralizer_extension i)),
      List.ofFn sign_order_encard_bounds, List.ofFn fun i => List.ofFn fun b => (e i b, Finset.univ.toList.map fun I =>
        (Uc i b I, List.ofFn fun k => List.ofFn fun a => (I k a : ℕ)))) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have hc1 : c.1 = Dc := by rw [hc]
  have norm_inv_two_complex_le_one : c.2.1 = List.ofFn exponential_nilpotent := by rw [hc]
  have hc3 : c.2.2.1 = List.ofFn mu_transform := by rw [hc]
  have h_c_sq_bound : c.2.2.2.1 = m := by rw [hc]
  have h_applied_2 : c.2.2.2.2.1 = List.ofFn (fun i => (local_chart_independence_structure i, centralizer_extension i)) := by rw [hc]
  have h_c6_eq : c.2.2.2.2.2.1 = List.ofFn sign_order_encard_bounds := by rw [hc]
  have h_cost_monotone : c.2.2.2.2.2.2 = List.ofFn fun i => List.ofFn fun b => (e i b, Finset.univ.toList.map fun I =>
      (Uc i b I, List.ofFn fun k => List.ofFn fun a => (I k a : ℕ))) := by rw [hc]
  have approx_z_exists : (fun k => (eta_T_extended N η T k : ℂ)) = indicator_fin2 T η := funext (embed_list_eval_coe N η T hT)
  have h_eval_sum_in_a : c.1.val (indicator_fin2 T η) = (aeval (eta_T_extended N η T) D : ℂ) := by
    rw [hc1, hdc_2, aeval_commutes_with_complex_coercion, approx_z_exists]
  have convolution_eq : cons_nat (1 / c.1.val (indicator_fin2 T η)) (indicator_fin2 (List.range N) η) =
      fun k => ((cons_nat (aeval (eta_T_extended N η T) D)⁻¹ (embed_generator N η) k : adjoin_initial_segment N η) : ℂ) := by
    funext k
    cases k with
    | zero => simp [h_eval_sum_in_a]
    | succ k => exact (congrFun (embed_generator_eq_eval_list N η) k).symm
  have hypothesis_name : ∀ j : Fin (M + 1), c.mv_polynomial_var_image N T η j = x j := by
    intro j
    rw [certificate_type.mv_polynomial_var_image, convolution_eq, norm_inv_two_complex_le_one, list_ofFn_getD_in_range _ _ j.2, hPc, ← aeval_commutes_with_complex_coercion, hP]
  have h_forall_j_2 : ∀ j : Fin (M + 1),
      cons_nat (c.mv_polynomial_var_image N T η j) (indicator_fin2 T η) = fun k => ((cons_nat (x j) (eta_T_extended N η T) k : adjoin_initial_segment N η) : ℂ) := by
    intro j
    funext k
    cases k with
    | zero => exact hypothesis_name j
    | succ k => exact (embed_list_eval_coe N η T hT k).symm
  have eventually_near_zero_2 : ∀ (l : Fin T.length) (j : Fin (M + 1)), c.ratio_mod_p N T η l j = (δ l (x j) : ℂ) := by
    intro l j
    have h0 : aeval (cons_nat (x j) (eta_T_extended N η T)) ((mu_transform j).val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 := by
      rw [← (orbit_separation (mu_transform j) []).2.2.2.2.2.1]
      exact (h_special_derivation j).1
    have h1 : aeval (cons_nat (x j) (eta_T_extended N η T)) (pderiv 0 ((mu_transform j).val (X : ℕ → MvPolynomial ℕ ℤ))) ≠ 0 := by
      rw [← val_X_pderiv orbit_separation]
      exact (h_special_derivation j).2
    have homogeneous_poly_deriv_at_zero := derivation_polynomial_identity_adjoin_polynomial_representation (δ l) (eta_T_extended N η T) T.length l l.2
      (fun k hk => by rw [eta_T_extended, list_lookup_out_of_range _ _ hk])
      (fun k hk => by rw [embed_list_eval_fin_coe N η T hk, hδ]; simp [Fin.ext_iff]) _ (x j) h0
    have complex_sign_to_zmod2 : δ l (x j) = -aeval (cons_nat (x j) (eta_T_extended N η T)) (pderiv ((l : ℕ) + 1) ((mu_transform j).val (X : ℕ → MvPolynomial ℕ ℤ))) /
        aeval (cons_nat (x j) (eta_T_extended N η T)) (pderiv 0 ((mu_transform j).val (X : ℕ → MvPolynomial ℕ ℤ))) := by
      field_simp
      linear_combination homogeneous_poly_deriv_at_zero
    rw [certificate_type.ratio_mod_p, hc3, list_ofFn_getD_in_range _ _ j.2, h_forall_j_2 j, ← coe_complex_commutes_with_polynomial_eval, ← coe_complex_commutes_with_polynomial_eval, val_X_pderiv orbit_separation,
      val_X_pderiv orbit_separation, complex_sign_to_zmod2]
    push_cast
    ring
  have h_det_formula : ∀ (b : Fin (M + 1)) (I : Fin T.length → Fin (M + 1)),
      c.reindexed_matrix_det N T η b (List.ofFn fun a => (I a : ℕ)) = ((matrix_determinant_algebraic_height_bounds_5 ⇑δ fun a => x (I a) / x b : adjoin_initial_segment N η) : ℂ) := by
    intro b I
    rw [certificate_type.reindexed_matrix_det, matrix_determinant_algebraic_height_bounds_5]
    refine Eq.trans ?_ (RingHom.map_det (adjoin_initial_segment N η).val.toRingHom _).symm
    congr 1
    ext a l
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [list_ofFn_getD_in_range _ _ a.2, eventually_near_zero_2 l (I a), eventually_near_zero_2 l b, hypothesis_name (I a), hypothesis_name b, Derivation.leibniz_div]
    have hb : (x b : ℂ) ≠ 0 := by exact_mod_cast hxb b
    simp only [smul_eq_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val]
    push_cast
    field_simp
  have group_convolution_form : ∀ i : Fin (T.length + 1), c.submodule_x N T η i = f i := by
    intro i
    rw [certificate_type.submodule_x, h_applied_2, list_ofFn_getD_in_range _ _ i.2]
    dsimp only
    rw [h_chart_def, hBc, aeval_rename, aeval_rename,
      show c.mv_polynomial_var_image N T η ∘ Fin.val = fun j : Fin (M + 1) => (x j : ℂ) from funext hypothesis_name,
      ← aeval_commutes_with_complex_coercion, ← aeval_commutes_with_complex_coercion, hAB i]
    norm_cast
  unfold certificate_type.good_hypotheses
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_eval_sum_in_a]
    exact_mod_cast hD
  · have := hypothesis_name 0
    simp only [Fin.val_zero] at this
    rw [this, hx0]
    rfl
  · rw [norm_inv_two_complex_le_one, hc3, List.length_ofFn, List.length_ofFn]
  · intro j hj
    rw [norm_inv_two_complex_le_one, List.length_ofFn] at hj
    refine ⟨?_, ?_⟩
    · rw [hypothesis_name ⟨j, hj⟩]
      exact_mod_cast hxb ⟨j, hj⟩
    · unfold alg_hom_smoothness
      rw [hc3, list_ofFn_getD_in_range _ _ hj, h_forall_j_2 ⟨j, hj⟩, ← coe_complex_commutes_with_polynomial_eval, ← coe_complex_commutes_with_polynomial_eval]
      exact ⟨by exact_mod_cast (h_special_derivation _).1, by exact_mod_cast (h_special_derivation _).2⟩
  · intro i hi
    rcases hη ⟨i, hi⟩ with h | ⟨j, h⟩
    · left
      rw [← embed_generator_coe N η hi, h]
      rfl
    · right
      refine ⟨j, by rw [norm_inv_two_complex_le_one, List.length_ofFn]; exact j.2, ?_⟩
      rw [hypothesis_name j, ← embed_generator_coe N η hi, h]
  · intro l hl
    unfold alg_hom_smoothness
    have key : cons_nat (indicator_fin2 T η l) (indicator_fin2 (List.range T.length) fun i => c.submodule_x N T η (i + 1) / c.submodule_x N T η 0) =
        fun k => ((cons_nat (eta_T_in_field N η T ⟨l, hl⟩) (fun k => (List.ofFn fun i : Fin T.length => f i.succ / f 0).getD k 0) k :
          adjoin_initial_segment N η) : ℂ) := by
      funext k
      cases k with
      | zero =>
        rw [cons_zero_returns_head, cons_zero_returns_head, ← embed_list_eval_fin_coe N η T hl, embed_list_eval_coe N η T hT]
      | succ k =>
        rw [cons_succ_returns_tail, cons_succ_returns_tail]
        rcases lt_or_ge k T.length with hk | hk
        · have h0 : c.submodule_x N T η 0 = f 0 := group_convolution_form 0
          rw [range_eq_ite _ _ hk, list_ofFn_getD_in_range _ _ hk, group_convolution_form ⟨k + 1, by omega⟩, h0]
          push_cast
          rfl
        · rw [list_lookup_out_of_range _ _ (by simpa using hk), list_ofFn_getD_out_of_range _ _ (by simpa using hk)]
          rfl
    rw [h_c6_eq, list_ofFn_getD_in_range _ _ hl, key, ← coe_complex_commutes_with_polynomial_eval, ← coe_complex_commutes_with_polynomial_eval]
    exact ⟨by exact_mod_cast (h_transform_set _).1, by exact_mod_cast (h_transform_set _).2⟩
  · intro i hi b hb
    rw [norm_inv_two_complex_le_one, List.length_ofFn] at hb
    dsimp only
    rw [h_cost_monotone, list_ofFn_getD_in_range _ _ hi, list_ofFn_getD_in_range _ _ hb]
    dsimp only
    rw [h_c_sq_bound, List.map_map, Finset.sum_map_toList, group_convolution_form ⟨i, hi⟩]
    have hU' := congrArg (fun z : adjoin_initial_segment N η => (z : ℂ)) (hU ⟨i, hi⟩ ⟨b, hb⟩)
    push_cast at hU'
    rw [hU']
    refine Finset.sum_congr rfl fun I _ => ?_
    have h_ratio_in_oval : (fun j => c.mv_polynomial_var_image N T η j / c.mv_polynomial_var_image N T η b) ∘ Fin.val =
        fun j : Fin (M + 1) => ((x j / x ⟨b, hb⟩ : adjoin_initial_segment N η) : ℂ) := by
      funext j
      simp only [Function.comp_apply]
      rw [hypothesis_name j, hypothesis_name ⟨b, hb⟩]
      push_cast
      rfl
    simp only [Function.comp_apply]
    rw [hUc, aeval_rename, h_ratio_in_oval, ← aeval_commutes_with_complex_coercion, list_range_map_prod_eq_fin_prod]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [list_ofFn_getD_in_range _ _ k.2, h_det_formula ⟨b, hb⟩]

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
