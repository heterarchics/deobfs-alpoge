module

public import Proofs.poly_list_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.extended_scheme_height_properties

open MvPolynomial Encodable bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.extended_scheme_height_properties.poly_valuation_coefficient_bounds

private lemma elim_2 (hL : eval_ring_homomorphism_properties) {a n E : ℕ} {K : Type} [Field K] [CharZero K]
    (x' : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, x' i = y i) (C : config_clause_construction)
    (hC : C.degree_threshold_bound a (a + n) = true) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ q ∈ C.clauses_list, signed_nat_list.val x' q = 0)
    (htop : (gen fun i : Fin (a + n + 1) => x' i) = ⊤) (hE : encode C ≤ E) :
    ∃ A : tale_chart_data y n, A.s ≤ E ∧ (∀ i, ∃ t ∈ C.eval_term, A.x i = x' t) ∧
      (∀ i, bounded_height_number_field_structure E (A.ρ i)) ∧ bounded_height_number_field_structure (tower_bound_poly_valuation_coefficient_bounds E) A.inv := by
  classical
  obtain ⟨U, V, R, approximable_set_matroid_filtration_valuation, T⟩ := C
  have h_approx_cond_2 := hC
  simp only [config_clause_construction.degree_threshold_bound, config_clause_construction.eval_term, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.elem_eq_mem] at h_approx_cond_2
  obtain ⟨⟨⟨⟨⟨⟨⟨hU, hR⟩, h_span_ideal⟩, hT⟩, h_subspace_bound⟩, h_galois_scaling⟩, h_final_component_2⟩, h_threshold_le_t⟩ := h_approx_cond_2
  have h_u_nonempty : U.length = n := by omega
  have hnd : (U ++ V).Nodup := List.nodup_iff_count_eq_one.2 fun t ht => (h_subspace_bound t ht).2
  let ind : Fin n ⊕ Fin V.length → ℕ := Sum.elim (fun p => (p : ℕ)) (fun q => n + q)
  let e : Fin a ⊕ Fin n ⊕ Fin V.length → ℕ :=
    Sum.elim (fun i => (i : ℕ)) (fun t => (U ++ V).getD (ind t) 0)
  have hind : ∀ t, ind t < (U ++ V).length := by
    rintro (p | q)
    · simp only [ind, Sum.elim_inl, List.length_append]; have := p.isLt; omega
    · simp only [ind, Sum.elim_inr, List.length_append]; have := q.isLt; omega
  have hgen : ∀ t, e (.inr t) ∈ U ++ V := fun t => by
    simp only [e, Sum.elim_inr]
    rw [List.getD_eq_getElem _ _ (hind t)]
    exact List.getElem_mem _
  have he : Function.Injective e := by
    rintro (i | t) (i' | t') h
    · simp only [e, Sum.elim_inl] at h
      exact congrArg _ (Fin.ext h)
    · exfalso
      have h1 := (h_subspace_bound _ (hgen t')).1
      rw [← h] at h1
      simp only [e, Sum.elim_inl] at h1
      have := i.isLt
      omega
    · exfalso
      have h1 := (h_subspace_bound _ (hgen t)).1
      rw [h] at h1
      simp only [e, Sum.elim_inl] at h1
      have := i'.isLt
      omega
    · simp only [e, Sum.elim_inr] at h
      rw [List.getD_eq_getElem _ _ (hind t), List.getD_eq_getElem _ _ (hind t')] at h
      have h2 := (hnd.getElem_inj_iff).1 h
      congr 1
      rcases t with p | q <;> rcases t' with p' | q' <;>
        simp only [ind, Sum.elim_inl, Sum.elim_inr] at h2
      · exact congrArg _ (Fin.ext h2)
      · have := p.isLt; omega
      · have := p'.isLt; omega
      · exact congrArg _ (Fin.ext (by omega))
  have place_log_norm_eq : ∀ j, j < a ∨ j ∈ U ++ V → ∃ t, e t = j := by
    rintro j (hj | hj)
    · exact ⟨.inl ⟨j, hj⟩, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
      rcases lt_or_ge k n with main_result_q_submodule_and_formal_series | main_result_q_submodule_and_formal_series
      · exact ⟨.inr (.inl ⟨k, main_result_q_submodule_and_formal_series⟩), by simp [e, ind, List.getElem?_eq_getElem hk]⟩
      · have hk' : k - n < V.length := by
          simp only [List.length_append] at hk; omega
        exact ⟨.inr (.inr ⟨k - n, hk'⟩), by
          simp [e, ind, show n + (k - n) = k by omega, List.getElem?_eq_getElem hk]⟩
  have h_entropy_bound : ∀ p : signed_nat_list, p.bounded_by_signed_list_polynomial_verification a (U ++ V) = true → ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i :=
    fun p hp m hm i hi => place_log_norm_eq i (indices_bounded_iff.1 hp m hm i hi)
  let xC : Fin n ⊕ Fin V.length → K := fun t => x' (e (.inr t))
  have hz : Sum.elim y xC = fun t => x' (e t) := by
    funext t
    rcases t with i | t
    · simp [e, hy]
    · rfl
  have h_norm_bound_15 : encode V ≤ E :=
    (encode_fst_le_encode_pair (V, R, approximable_set_matroid_filtration_valuation, T)).trans ((encode_snd_le_encode_pair (U, V, R, approximable_set_matroid_filtration_valuation, T)).trans hE)
  have hRE : encode R ≤ E := (encode_fst_le_encode_pair (R, approximable_set_matroid_filtration_valuation, T)).trans ((encode_snd_le_encode_pair (V, R, approximable_set_matroid_filtration_valuation, T)).trans
    ((encode_snd_le_encode_pair (U, V, R, approximable_set_matroid_filtration_valuation, T)).trans hE))
  have encode_le_bound : encode approximable_set_matroid_filtration_valuation ≤ E := (encode_fst_le_encode_pair (approximable_set_matroid_filtration_valuation, T)).trans ((encode_snd_le_encode_pair (R, approximable_set_matroid_filtration_valuation, T)).trans
    ((encode_snd_le_encode_pair (V, R, approximable_set_matroid_filtration_valuation, T)).trans ((encode_snd_le_encode_pair (U, V, R, approximable_set_matroid_filtration_valuation, T)).trans hE)))
  have h_aux_result_3 : ∀ r : Fin V.length, R.getD r [] ∈ R := fun r => by
    rw [List.getD_eq_getElem _ _ (by have := r.isLt; omega)]
    exact List.getElem_mem _
  have hM : ∀ c l : ℕ, ((approximable_set_matroid_filtration_valuation.getD c []).getD l []).bounded_by_signed_list_polynomial_verification a (U ++ V) = true ∧
      encode ((approximable_set_matroid_filtration_valuation.getD c []).getD l []) ≤ E := by
    intro c l
    rcases list_get_d_mem_or_default approximable_set_matroid_filtration_valuation [] c with hc | hc
    · rcases list_get_d_mem_or_default (approximable_set_matroid_filtration_valuation.getD c []) [] l with hl | hl
      · exact ⟨h_final_component_2 _ hc _ hl, (encode_mem_le_encode_list hl).trans ((encode_mem_le_encode_list hc).trans encode_le_bound)⟩
      · rw [hl]; exact ⟨rfl, by simp⟩
    · rw [hc, List.getD_nil]; exact ⟨rfl, by simp⟩
  let ρ : Fin V.length → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin V.length) ℤ := fun r =>
    signed_nat_list.val (rename_index_map e) (R.getD r [])
  let matrix_analyticity_and_symmetric_bounds : Matrix (Fin V.length) (Fin V.length) (MvPolynomial (Fin a ⊕ Fin n ⊕ Fin V.length) ℤ) :=
    Matrix.of fun l c => signed_nat_list.val (rename_index_map e) ((approximable_set_matroid_filtration_valuation.getD c []).getD l [])
  have homogeneous_poly_deriv_at_zero : ∀ (k : Fin a ⊕ Fin n ⊕ Fin V.length) (p : signed_nat_list), p.bounded_by_signed_list_polynomial_verification a (U ++ V) = true →
      aeval (fun t => x' (e t)) (pderiv k (signed_nat_list.val (rename_index_map e) p)) =
        signed_nat_list.val x' (p.expand_by_count (e k)) := by
    intro k p hp
    rw [show (fun t => x' (e t)) = x' ∘ e from rfl, ← aeval_rename, ← pderiv_rename he,
      rename_poly_val_eq e p (h_entropy_bound p hp), val_X_pderiv hL]
  have hVl : ∀ l : Fin V.length, (U ++ V).getD (n + l) 0 = V.getD l 0 := fun l => by
    simp [List.getD_eq_getElem?_getD, h_u_nonempty]
  have theta_transform_law : (Matrix.of fun r l : Fin V.length =>
        signed_nat_list.val x' ((R.getD r []).expand_by_count ((U ++ V).getD (n + l) 0))) *
      (Matrix.of fun l c : Fin V.length => signed_nat_list.val x' ((approximable_set_matroid_filtration_valuation.getD c []).getD l [])) = 1 := by
    ext r c
    have hr : (r : ℕ) < R.length := by have := r.isLt; omega
    have hc : (c : ℕ) < approximable_set_matroid_filtration_valuation.length := by have := c.isLt; omega
    have hm : (signed_nat_list.mul_polynomials_signed_list_polynomial_verification (V.map fun l => R[r].expand_by_count l) approximable_set_matroid_filtration_valuation[c]).sub_2
        (if (r : ℕ) = c then [(false, [])] else []) ∈ config_clause_construction.clauses_list (U, V, R, approximable_set_matroid_filtration_valuation, T) := by
      simp only [config_clause_construction.clauses_list, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inr ⟨(R[r], r), zipIdx_element_at_index hr, (approximable_set_matroid_filtration_valuation[c], c), zipIdx_element_at_index hc, rfl⟩)
    have h := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ hm
    rw [poly_val_sub hL, sub_eq_zero, poly_val_dot_product hL, List.length_map, ← Fin.sum_univ_eq_sum_range] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h' : signed_nat_list.val x' (if (r : ℕ) = c then [(false, [])] else []) = if r = c then 1 else 0 := by
      by_cases hrc : r = c
      · subst hrc; simp [signed_nat_list.val]
      · have r_c_one_le_a : (r : ℕ) ≠ c := fun h => hrc (Fin.ext h)
        simp [hrc, r_c_one_le_a, val_empty_list_zero]
    rw [← h', ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl : (l : ℕ) < V.length := l.isLt
    simp only [Matrix.of_apply]
    have hl' : (l : ℕ) < (V.map fun l => R[r].expand_by_count l).length := by simp
    simp only [hVl, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hr,
      List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hl', List.getElem_map]
    rfl
  refine ⟨(⟨V.length, xC, ρ, matrix_analyticity_and_symmetric_bounds.det, ?_, ?_, ?_, ?_⟩ : tale_chart_data y n),
    (length_le_encode V).trans h_norm_bound_15, fun i => ⟨_, hgen i, rfl⟩,
    fun r => eval_poly_bounded_by e ((encode_mem_le_encode_list (h_aux_result_3 r)).trans hRE), ?_⟩
  · intro t h0
    have := consecutive_terms_product_one (U, V, R, approximable_set_matroid_filtration_valuation, T) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat (hgen t)
    simp only [xC] at h0
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  · intro r
    rw [hz]
    exact (aeval_rename_eq_eval_poly_valuation_coefficient_bounds e _ (h_entropy_bound _ (h_galois_scaling _ (h_aux_result_3 r))) x').trans
      (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ (by
        simp only [config_clause_construction.clauses_list, List.mem_append]
        exact Or.inl (Or.inl (Or.inr (h_aux_result_3 r)))))
  · rw [hz, map_mul, AlgHom.map_det, AlgHom.map_det]
    have h1 : (aeval fun t => x' (e t)).mapMatrix matrix_analyticity_and_symmetric_bounds =
        Matrix.of fun l c : Fin V.length => signed_nat_list.val x' ((approximable_set_matroid_filtration_valuation.getD c []).getD l []) := by
      ext l c
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, matrix_analyticity_and_symmetric_bounds]
      exact aeval_rename_eq_eval_poly_valuation_coefficient_bounds e _ (h_entropy_bound _ (hM c l).1) x'
    have h2 : (aeval fun t => x' (e t)).mapMatrix
        (Matrix.of fun i j : Fin V.length => pderiv (Sum.inr (Sum.inr j)) (ρ i)) =
        Matrix.of fun r l : Fin V.length =>
          signed_nat_list.val x' ((R.getD r []).expand_by_count ((U ++ V).getD (n + l) 0)) := by
      ext r l
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ρ]
      exact homogeneous_poly_deriv_at_zero _ _ (h_galois_scaling _ (h_aux_result_3 r))
    rw [h1, h2, mul_comm, ← Matrix.det_mul, theta_transform_law, Matrix.det_one]
  · rw [hz, eq_top_iff, ← htop]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨t, rfl⟩
    have ht : (t : ℕ) < T.length := by have := t.isLt; omega
    obtain ⟨⟨h1, h2⟩, h3⟩ := h_threshold_le_t _ (List.getElem_mem ht)
    have hm : [(false, [T[(t : ℕ)].2.1, (t : ℕ)]), (true, [T[(t : ℕ)].1]),
        (false, [T[(t : ℕ)].2.2])] ∈
        config_clause_construction.clauses_list (U, V, R, approximable_set_matroid_filtration_valuation, T) := by
      simp only [config_clause_construction.clauses_list, List.mem_append, List.mem_map]
      exact Or.inr ⟨(T[(t : ℕ)], (t : ℕ)), zipIdx_element_at_index ht, rfl⟩
    have h : x' T[(t : ℕ)].2.1 * x' t + (-x' T[(t : ℕ)].1 + x' T[(t : ℕ)].2.2) = 0 := by
      simpa [signed_nat_list.val] using nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ hm
    have hmem : ∀ j ∈ U ++ V, x' j ∈ IntermediateField.adjoin ℚ (Set.range fun t => x' (e t)) :=
      fun j hj => by
        obtain ⟨τ, hτ⟩ := place_log_norm_eq j (Or.inr hj)
        exact IntermediateField.subset_adjoin _ _ ⟨τ, congrArg x' hτ⟩
    have kernel_nonzero : x' T[(t : ℕ)].2.1 ≠ 0 := fun h0 => by
      have := consecutive_terms_product_one (U, V, R, approximable_set_matroid_filtration_valuation, T) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h2
      rw [h0, zero_mul] at this
      exact zero_ne_one this
    have hxt : x' t = (x' T[(t : ℕ)].1 - x' T[(t : ℕ)].2.2) / x' T[(t : ℕ)].2.1 := by
      rw [eq_div_iff kernel_nonzero]
      linear_combination h
    change x' t ∈ _
    rw [hxt]
    exact div_mem (sub_mem (hmem _ h1) (hmem _ h3)) (hmem _ h2)
  · obtain ⟨hd, hl⟩ := det_total_degree_and_norm_bound matrix_analyticity_and_symmetric_bounds (D := E) (B := E)
      (fun l c => (eval_poly_degree_bound e (hM c l).2).1)
      (fun l c => (eval_poly_degree_bound e (hM c l).2).2)
    obtain ⟨h1, h2⟩ := factorial_power_le_tower_bound ((length_le_encode V).trans h_norm_bound_15)
    exact ⟨hd.trans h1, hl.trans h2⟩

private lemma existence_of_finite_family (hL : eval_ring_homomorphism_properties) {a n : ℕ} (P : problem_type) (hP : P.check a (a + n) = true)
    {K : Type} [Field K] [CharZero K] (x : ℕ → K)
    (hx : AlgebraicIndependent ℚ fun i : Fin (a + n) => x i) (hW : signed_nat_list.val x P.1 = 0)
    (htop : (gen fun i : Fin (a + n + 1) => x i) = ⊤) :
    ∃ J ≤ tower_bound_poly_valuation_coefficient_bounds (encode P), ∃ A : Fin J → tale_chart_data (fun i : Fin a => x i) n,
      integral_covering_property A ∧ ∀ j, (A j).s ≤ tower_bound_poly_valuation_coefficient_bounds (encode P) ∧
        (∀ i, bounded_rational_expression (tower_bound_poly_valuation_coefficient_bounds (encode P)) (fun i : Fin (a + n + 1) => x i) ((A j).x i)) ∧
        (∀ i, bounded_height_number_field_structure (tower_bound_poly_valuation_coefficient_bounds (encode P)) ((A j).ρ i)) ∧
        bounded_height_number_field_structure (tower_bound_poly_valuation_coefficient_bounds (encode P)) (A j).inv := by
  classical
  have h_approx_cond_2 := hP
  simp only [problem_type.check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true] at h_approx_cond_2
  obtain ⟨⟨⟨⟨⟨⟨h_unique, hD⟩, h_charpoly_eval⟩, hlen⟩, h_exists_10⟩, h_last_component_10⟩, hQ⟩ := h_approx_cond_2
  set N := a + n with hN
  set E := encode P with hE
  let x' : ℕ → K := fun j => if j ≤ N then x j else
    ((P.2.1[j - (N + 1)]?).map fun d => signed_nat_list.val x d.2 / signed_nat_list.val x d.1).getD 0
  have h_sum_decompose : ∀ j ≤ N, x' j = x j := fun j hj => ite_eq_left hj
  have h_d_nonempty : ∀ d ∈ P.2.1, signed_nat_list.val x d.1 ≠ 0 := fun d hd =>
    valuation_nonzero_on_invertible_pair hL hx (indices_bounded_empty_list (is_monomial_iff.1 (hD d hd).1).1) (is_monomial_iff.1 (hD d hd).1).2
  have jacobian_eq : ∀ p : signed_nat_list, (∀ m ∈ p, ∀ i ∈ m.2, i < N + 1) → signed_nat_list.val x' p = signed_nat_list.val x p :=
    fun p hp => poly_val_congr fun m hm i hi => h_sum_decompose i (by have := hp m hm i hi; omega)
  have ideal_restriction_norm_bound : ∀ p : signed_nat_list, (∀ m ∈ p, ∀ i ∈ m.2, i < N) → ∀ m ∈ p, ∀ i ∈ m.2, i < N + 1 :=
    fun p hp m hm i hi => by have := hp m hm i hi; omega
  have heq : ∀ q ∈ P.equations N, signed_nat_list.val x' q = 0 := by
    intro q hq
    simp only [problem_type.equations, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨⟨d, i⟩, hdi, rfl⟩
    · rw [jacobian_eq _ (indices_bounded_empty_list h_unique)]
      exact hW
    · have h1 := List.mem_zipIdx_iff_getElem?.1 hdi
      have hdm : d ∈ P.2.1 := List.mem_of_getElem? h1
      have hxi : x' (N + 1 + i) = signed_nat_list.val x d.2 / signed_nat_list.val x d.1 := by
        simp only [x']
        rw [ite_eq_right (by omega), show N + 1 + i - (N + 1) = i by omega, h1]
        rfl
      have boolean_component_weight : signed_nat_list.val x' [(false, [N + 1 + i])] = x' (N + 1 + i) := by simp [signed_nat_list.val]
      rw [poly_val_sub hL, valuation_preserves_multiplication_algebraic_independence_derivations_2 hL, boolean_component_weight, hxi, jacobian_eq _ (indices_bounded_empty_list (hD d hdm).2),
        jacobian_eq _ (ideal_restriction_norm_bound _ (indices_bounded_empty_list (is_monomial_iff.1 (hD d hdm).1).1)), mul_div_assoc',
        mul_div_cancel_left₀ _ (h_d_nonempty d hdm), sub_self]
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : ∀ q ∈ P.clauses_list, signed_nat_list.val x' q = 0 := by
    intro q hq
    obtain ⟨r, hr⟩ := zip_surjective_on_right h_last_component_10 hq
    obtain ⟨hs, hz⟩ := hQ _ hr
    have h1 := poly_val_zero_of_is_zero hL x' hz
    rw [poly_val_sub hL, valuation_preserves_multiplication_algebraic_independence_derivations_2 hL, poly_val_dot_product_zero hL x' _ _ heq, sub_zero] at h1
    have kernel_nonzero : signed_nat_list.val x' r.1 ≠ 0 := by
      rw [jacobian_eq _ (ideal_restriction_norm_bound _ (indices_bounded_empty_list (is_monomial_iff.1 hs).1))]
      exact valuation_nonzero_on_invertible_pair hL hx (indices_bounded_empty_list (is_monomial_iff.1 hs).1) (is_monomial_iff.1 hs).2
    exact (mul_eq_zero.1 h1).resolve_left kernel_nonzero
  have h_poly_zero : ∀ C ∈ P.2.2.1, ∀ q ∈ C.clauses_list, signed_nat_list.val x' q = 0 := fun C hC q hq =>
    nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat q (by
      simp only [problem_type.clauses_list, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨C, hC, hq⟩)
  have h_in_ideal_prod : (gen fun i : Fin (N + 1) => x' i) = ⊤ := by
    have h : (fun i : Fin (N + 1) => x' i) = fun i : Fin (N + 1) => x i :=
      funext fun i => h_sum_decompose i (by have := i.isLt; omega)
    rw [h]
    exact htop
  have h_encode_le : encode P.2.2.1 ≤ E :=
    (encode_fst_le_encode_pair _).trans ((encode_snd_le_encode_pair _).trans (encode_snd_le_encode_pair P))
  have h_encode_le_2 : ∀ C ∈ P.2.2.1, encode C ≤ E := fun C hC => (encode_mem_le_encode_list hC).trans h_encode_le
  have hgt : ∀ C ∈ P.2.2.1, ∀ t ∈ C.eval_term, N < t := fun C hC t ht => by
    have h := h_charpoly_eval C hC
    simp only [config_clause_construction.degree_threshold_bound, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    exact (h.1.1.1.2 t ht).1
  have hquot : ∀ t, N < t → bounded_rational_expression E (fun i : Fin (N + 1) => x i) (x' t) := by
    intro t ht
    have hxt : x' t =
        ((P.2.1[t - (N + 1)]?).map fun d => signed_nat_list.val x d.2 / signed_nat_list.val x d.1).getD 0 :=
      ite_eq_right (by omega)
    rcases hd : P.2.1[t - (N + 1)]? with _ | d
    · rw [hxt, hd]
      exact ⟨0, 1, ⟨by simp, by simp⟩, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    · rw [hxt, hd]
      have hdm : d ∈ P.2.1 := List.mem_of_getElem? hd
      have d_le_e : encode d ≤ E :=
        (encode_mem_le_encode_list hdm).trans ((encode_fst_le_encode_pair _).trans (encode_snd_le_encode_pair P))
      have hr : ∀ p : signed_nat_list, (∀ m ∈ p, ∀ i ∈ m.2, i < N + 1) →
          ∀ m ∈ p, ∀ i ∈ m.2, ∃ s : Fin (N + 1), (s : ℕ) = i :=
        fun p hp m hm i hi => ⟨⟨i, hp m hm i hi⟩, rfl⟩
      have h1 := ideal_restriction_norm_bound _ (indices_bounded_empty_list (is_monomial_iff.1 (hD d hdm).1).1)
      have h2 := indices_bounded_empty_list (hD d hdm).2
      refine ⟨signed_nat_list.val (rename_index_map Fin.val) d.2, signed_nat_list.val (rename_index_map Fin.val) d.1,
        eval_poly_bounded_by _ ((encode_snd_le_encode_pair d).trans d_le_e),
        eval_poly_bounded_by _ ((encode_fst_le_encode_pair d).trans d_le_e), ?_, ?_⟩
      · rw [aeval_rename_eq_eval_poly_valuation_coefficient_bounds _ _ (hr _ h1) x]
        exact h_d_nonempty d hdm
      · rw [aeval_rename_eq_eval_poly_valuation_coefficient_bounds _ _ (hr _ h1) x, aeval_rename_eq_eval_poly_valuation_coefficient_bounds _ _ (hr _ h2) x]
        simp only [Option.map_some, Option.getD_some]
        rw [mul_div_assoc', mul_div_cancel_left₀ _ (h_d_nonempty d hdm)]
  have hch : ∀ j : Fin P.2.2.1.length, ∃ A : tale_chart_data (fun i : Fin a => x i) n, A.s ≤ E ∧
      (∀ i, ∃ t ∈ (P.2.2.1[j]).eval_term, A.x i = x' t) ∧ (∀ i, bounded_height_number_field_structure E (A.ρ i)) ∧
      bounded_height_number_field_structure (tower_bound_poly_valuation_coefficient_bounds E) A.inv := fun j =>
    elim_2 hL x' _ (fun i => h_sum_decompose i (by have := i.isLt; omega)) _
      (h_charpoly_eval _ (List.getElem_mem _)) (h_poly_zero _ (List.getElem_mem _)) h_in_ideal_prod
      (h_encode_le_2 _ (List.getElem_mem _))
  choose A hAs hAx h_choice_5 inv_mul_cancel_2 using hch
  refine ⟨P.2.2.1.length, (length_le_encode _).trans (h_encode_le.trans (le_tower_bound E)), A, ?_,
    fun j => ⟨(hAs j).trans (le_tower_bound E), fun i => ?_,
      fun i => poly_degree_monotone_algebraic_independence_bounding (le_tower_bound E) (h_choice_5 j i), inv_mul_cancel_2 j⟩⟩
  · intro O hO
    by_contra hno
    have h_valuation_le : ∀ j, ∃ i, (A j).x i ∉ O := fun j => by
      by_contra h
      exact hno ⟨j, fun i => by by_contra h'; exact h ⟨i, h'⟩⟩
    have ht_result : ∀ l ∈ P.2.2.1.map (fun C => C.eval_term.map (· + 1)),
        ∃ t ∈ l, ∃ u, t = u + 1 ∧ x' u * x' (u + 1) = 1 ∧ x' u ∉ O := by
      intro l hl
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hl
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
      obtain ⟨i, hi⟩ := h_valuation_le ⟨j, hj⟩
      obtain ⟨t, ht, hxt⟩ := hAx ⟨j, hj⟩ i
      exact ⟨t + 1, List.mem_map.2 ⟨t, ht, rfl⟩, t, rfl,
        consecutive_terms_product_one _ (h_poly_zero _ (List.getElem_mem _)) ht, hxt ▸ hi⟩
    obtain ⟨ch, hch, h_finrank_bound⟩ := sections_choice_lemma _ _ ht_result
    obtain ⟨color_branch_selection, h_s_c_ne_zero⟩ := zip_surjective_on_right hlen hch
    obtain ⟨⟨eval2_homogeneous_scaling_compatible_embedding_lifting, hus⟩, h_nat_degree_bound⟩ := h_exists_10 _ h_s_c_ne_zero
    have h_in_list : color_branch_selection ∈ P.2.2.2.1 := (List.of_mem_zip h_s_c_ne_zero).1
    have complex_sign_to_zmod2 : signed_nat_list.val x' color_branch_selection.1 = signed_nat_list.val x' color_branch_selection.2 := by
      rw [← sub_eq_zero, ← poly_val_sub hL]
      exact nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat _ (by
        simp only [problem_type.clauses_list, List.mem_append, List.mem_map]
        exact Or.inr ⟨color_branch_selection, h_in_list, rfl⟩)
    have h_j_bound_5 : ∀ i < a, x' i ∈ O := fun i hi => by
      rw [h_sum_decompose i (by omega)]
      exact hO _ (IntermediateField.subset_adjoin _ _ ⟨⟨i, hi⟩, rfl⟩)
    have hlt : O.valuation (signed_nat_list.val x' color_branch_selection.2) < 1 := by
      refine valuation_eval_poly_lt_one O x' color_branch_selection.2 fun m hm => ⟨fun i hi => ?_, ?_⟩
      · rcases indices_bounded_iff.1 hus m hm i hi with h | h
        · exact (O.valuation_le_one_iff _).2 (h_j_bound_5 i h)
        · obtain ⟨u, rfl, hu1, hu2⟩ := h_finrank_bound i h
          exact (inverse_not_in_valuation_ring O hu1 hu2).le
      · obtain ⟨i, hi, hai⟩ := h_nat_degree_bound m hm
        refine ⟨i, hi, ?_⟩
        rcases indices_bounded_iff.1 hus m hm i hi with h | h
        · omega
        · obtain ⟨u, rfl, hu1, hu2⟩ := h_finrank_bound i h
          exact inverse_not_in_valuation_ring O hu1 hu2
    have vars_subset_s : ∀ m ∈ color_branch_selection.1, ∀ i ∈ m.2, i < a := indices_bounded_empty_list (is_monomial_iff.1 eval2_homogeneous_scaling_compatible_embedding_lifting).1
    have hS : signed_nat_list.val x' color_branch_selection.1 ∈ gen (fun i : Fin a => x i) := eval_poly_in_subfield _ fun m hm i hi => by
      rw [h_sum_decompose i (by have := vars_subset_s m hm i hi; omega)]
      exact IntermediateField.subset_adjoin _ _ ⟨⟨i, vars_subset_s m hm i hi⟩, rfl⟩
    have kernel_nonzero : signed_nat_list.val x' color_branch_selection.1 ≠ 0 := by
      have hN' : ∀ m ∈ color_branch_selection.1, ∀ i ∈ m.2, i < N := fun m hm i hi => by
        have := vars_subset_s m hm i hi; omega
      rw [jacobian_eq _ (ideal_restriction_norm_bound _ hN')]
      exact valuation_nonzero_on_invertible_pair hL hx hN' (is_monomial_iff.1 eval2_homogeneous_scaling_compatible_embedding_lifting).2
    have hinv : O.valuation (signed_nat_list.val x' color_branch_selection.1)⁻¹ ≤ 1 :=
      (O.valuation_le_one_iff _).2 (hO _ (inv_mem hS))
    have h1 : O.valuation (signed_nat_list.val x' color_branch_selection.1 * (signed_nat_list.val x' color_branch_selection.1)⁻¹) < 1 := by
      rw [map_mul]
      calc O.valuation (signed_nat_list.val x' color_branch_selection.1) * O.valuation (signed_nat_list.val x' color_branch_selection.1)⁻¹
          ≤ O.valuation (signed_nat_list.val x' color_branch_selection.1) * 1 := mul_le_mul_right hinv _
        _ < 1 := by rw [mul_one, complex_sign_to_zmod2]; exact hlt
    rw [mul_inv_cancel₀ kernel_nonzero, map_one] at h1
    exact lt_irrefl _ h1
  · obtain ⟨t, ht, hxt⟩ := hAx j i
    rw [hxt]
    exact vanishes_at_monotone (le_tower_bound E) (hquot t (hgt _ (List.getElem_mem _) t ht))

theorem lift_implies_list_covering_kahler_differential_scheme_theory_3 : lift_implies_list_covering_kahler_differential_scheme_theory_2 := by
  intro hL G G' hG a n w c hc K _ _ x hx hw htop
  simp only [check_candidate, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨H_product_rule, cubic_diophantine_bound_for_helper_fn⟩ := hc
  have h0 := poly_val_zero_of_is_zero hL x H_product_rule
  rw [poly_val_sub hL, hw, zero_sub, neg_eq_zero, poly_val_prod_foldr hL] at h0
  obtain ⟨P, hPc, hP0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
  obtain ⟨J, left_kernel_of_one_minus_eps, A, hA, coeff_tsum_eq⟩ := existence_of_finite_family hL P (cubic_diophantine_bound_for_helper_fn P hPc) x hx hP0 htop
  have hg : tower_bound_poly_valuation_coefficient_bounds (encode P) ≤ G' (encode c) := by
    obtain ⟨⟨_, h_det_norm_lower_bound⟩, hlift⟩ := hG
    have homogeneous_component_id : ∀ b, b ≤ G b := fun b =>
      (show b ≤ b + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans (h_det_norm_lower_bound b))
    have is_match_at : ∀ m, G^[2] (encode c) ≤ G^[m + 2] (encode c) := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        have h5 := Function.iterate_succ_apply' G (m + 2) (encode c)
        rw [show m + 1 + 2 = (m + 2).succ by omega, h5]
        exact ih.trans (homogeneous_component_id _)
    have hP : encode P ≤ encode c := encode_mem_le_encode_list hPc
    refine le_trans ?_ ((is_match_at 97).trans (hlift _))
    change tower_bound_poly_valuation_coefficient_bounds (encode P) ≤ G (G (encode c))
    have h4 : (encode P + 2) ^ (encode P + 2) ≤ (encode c + 2) ^ (encode c + 2) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc tower_bound_poly_valuation_coefficient_bounds (encode P) ≤ ((encode c + 2) ^ (encode c + 2)) ^ 2 := Nat.pow_le_pow_left h4 2
      _ ≤ (G (encode c)) ^ 2 := Nat.pow_le_pow_left (h_det_norm_lower_bound _) 2
      _ ≤ (G (encode c) + 2) ^ (G (encode c) + 2) :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G (encode c)) := h_det_norm_lower_bound _
  intro g
  exact ⟨J, left_kernel_of_one_minus_eps.trans hg, A, hA, fun j => ⟨(coeff_tsum_eq j).1.trans hg, fun i => vanishes_at_monotone hg ((coeff_tsum_eq j).2.1 i),
    fun i => poly_degree_monotone_algebraic_independence_bounding hg ((coeff_tsum_eq j).2.2.1 i), poly_degree_monotone_algebraic_independence_bounding hg (coeff_tsum_eq j).2.2.2⟩⟩

end bounded_height_framework.V.extended_scheme_height_properties
