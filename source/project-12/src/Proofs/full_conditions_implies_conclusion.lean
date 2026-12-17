import Proofs.valuation_dichotomy_order

namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex Classical

theorem hypotheses_imply_conclusion_e : full_conditions_rational_bound_imply_empty_no_divisibility := by
  rintro ⟨hL, -, hO, hP, -, -, -, -, -, hE⟩ hM K F _ _ _ _ _ D u s - B hB C ⟨-, ty⟩ ⟨x0, h0⟩ k hk hd
  have := C.finite
  have sub : ∀ δ q, closure_set D δ u ⊆ permuted_extended_span_set D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, alg_indep_data_algebraic_independence_bounding (C.S x) t := fun x => have ⟨t, h, _⟩ := C.set_deriv_val_cond x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, q_add_mul_structure (C.S x).base_valuation (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (S_valuations_of_two_are_unit _).1 (C.S x).alpha_idempotent_on_projection h.1
  choose q0 hq using hq
  have low := fun x => (base_and_direction_simultaneous hL hE s _ (bs x) (hq x) (C.frob x) (ty x) (C.star_nonempty_dirs s hB x).some).1
  have out := C.lift_to_QD (fun x => ¬ exists_small_pair D (C.S x).base_valuation u) (fun e e' he h ⟨i, hi⟩ => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have z : exists_small_pair D ((C.S e.1).w e.2) u :=
      ⟨i, (lt_valuation_equivalence s.ne (fun g hg => (t g (sub _ _ hg)).2.2) _).2 (lt_preserved_under_direction s.ne _ e'.2 _ hi)⟩
    by_cases o : all_sums_small (C.S e.1).base_valuation u
    · exact (hP K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1 _ z
    · exact ((hO K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1).1 _ z) h0
  obtain ⟨x, m, least⟩ := Set.exists_min_image {x | row_op_closed_property u (C.S x)} C.height (Set.toFinite _) (C.coprime_quadruple_derivative_nonzero s hB)
  obtain ⟨n, ring_int_embedding, hn, mv⟩ := id m
  set S := C.S x
  have pos : ∀ (w : Valuation F Γ) {a : F}, a ≠ 0 → 0 < w a := fun w _ h => zero_lt_iff.2 (by simpa)
  have no : ¬ all_sums_small S.base_valuation u := fun o => mv (-1) <| by
    rw [show u ring_int_embedding / u n - algebraMap K F (-1) = (u ring_int_embedding + u n) / u n by simp; field_simp [s.ne n], map_div₀,
      div_lt_one₀ (pos _ (s.ne n)), hn]
    exact o _ _
  have eq := ((hO K F D u s _ _ _ (bs x) (hq x) (C.frob x) (low x) (out x) no).2 (ty x).1).2 m
  obtain ⟨d0⟩ := C.star_nonempty_dirs s hB x
  set b := u 0 + u 3
  have index_three : b ≠ 0 := s.off 0 3 (by decide)
  have matrix_dim : ∀ i j, i ≠ j → S.base_valuation (u i + u j) = S.base_valuation b := fun i j h =>
    le_antisymm (complex_structure_derivation_valuation_complex.valuation_min_monotone S d0 (eq d0 i j 0 3 h (by decide)).le) (complex_structure_derivation_valuation_complex.valuation_min_monotone S d0 (eq d0 i j 0 3 h (by decide)).ge)
  have extend_by_finite_type : ∀ i, S.base_valuation (u i + u i) < S.base_valuation (u n) := fun i => by
    rw [← two_mul, map_mul]
    exact (mul_lt_of_lt_one_left (pos _ (s.ne i)) (S_valuations_of_two_are_unit S).1).trans_le (valuation_min_char_fin4.1 hn i)
  have nb : S.base_valuation (u n) = S.base_valuation b := by
    refine le_antisymm ?_ (S.base_valuation.map_add_le (valuation_min_char_fin4.1 hn 0) (valuation_min_char_fin4.1 hn 3))
    by_contra c
    refine no fun i j => hn ▸ ?_
    rcases eq_or_ne i j with rfl | h
    exacts [extend_by_finite_type i, matrix_dim i j h ▸ not_le.1 c]
  have valuation_lt_one_preserved_valuation_transcendence_basis_3 : ∀ a, S.base_valuation (a / b) < 1 ↔ S.base_valuation a < S.base_valuation b := fun a => by rw [map_div₀, div_lt_one₀ (pos _ index_three)]
  have le_of_eq_translate : ∀ i, S.base_valuation (u i / b) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (pos _ index_three), ← nb]; exact valuation_min_char_fin4.1 hn i
  have hc : ∀ i, ∃ c : K, S.base_valuation ((u i + u 3) / b - algebraMap K F c) < 1 := fun i => by
    rcases eq_or_ne i 3 with rfl | h
    · exact ⟨0, by rw [map_zero, sub_zero, valuation_lt_one_preserved_valuation_transcendence_basis_3, ← nb]; exact extend_by_finite_type 3⟩
    · exact S.regular _ fun d => by rw [map_div₀, eq d i 3 0 3 h (by decide), div_self (pos _ index_three).ne']
  choose c hc using hc
  have hc' : ∀ i, S.base_valuation (u 3 / b - algebraMap K F (c i) - -(u i / b)) < 1 := fun i => by
    convert hc i using 2; ring
  have implies_E : ∀ a : K, ¬ S.base_valuation (u 3 / b - algebraMap K F a) < 1 := fun a ha => by
    have v : ∀ i, S.base_valuation (u i / b - algebraMap K F (c i - a)) < 1 := fun i => by
      convert S.base_valuation.map_sub_lt (hc' i) ha using 2; rw [map_sub]; ring
    have un : S.base_valuation (u n / b) = 1 := by rw [map_div₀, nb, div_self (pos _ index_three).ne']
    have cn : S.base_valuation (algebraMap K F (c n - a)) = 1 := by
      rw [← un]; exact S.base_valuation.map_eq_of_sub_lt (by rw [un, Valuation.map_sub_swap]; exact v n)
    have c0 : algebraMap K F (c n - a) ≠ 0 := fun z => by simp [z] at cn
    refine mv ((c ring_int_embedding - a) / (c n - a)) ?_
    have e : u ring_int_embedding / u n - algebraMap K F ((c ring_int_embedding - a) / (c n - a)) = ((u ring_int_embedding / b - algebraMap K F (c ring_int_embedding - a)) * (u n / b) -
        (u n / b - algebraMap K F (c n - a)) * (u ring_int_embedding / b)) / (u n / b * algebraMap K F (c n - a)) := by
      rw [map_div₀]; field_simp [s.ne n]; ring
    rw [e, map_div₀, map_mul, un, cn, mul_one, div_one]
    refine S.base_valuation.map_sub_lt ?_ ?_ <;> rw [map_mul] <;> exact (mul_le_of_le_one_right' (le_of_eq_translate _)).trans_lt (v _)
  have c1 : ∀ i, S.base_valuation (algebraMap K F (c i)) ≤ 1 := fun i => by
    have := S.base_valuation.map_sub_le (S.base_valuation.map_add_le (le_of_eq_translate i) (le_of_eq_translate 3)) (hc i).le
    rwa [← add_div, sub_sub_cancel] at this
  have key := hM K F D u s S (C.total_coefficient_gap x) (u 3 / b) 4 c k 1 (C.set_deriv_val_cond x)
    (le_antisymm (le_of_eq_translate 3) (by simpa using implies_E 0)) implies_E hk.1 odd_one (fun i => ⟨c1 i, fun j h => ?_⟩) (by norm_num)
    (fun d hd' => ⟨fun _ => by simp, fun i hi => ?_⟩)
  · have := hk.2.1; norm_num at key this; linarith
  · have one : S.base_valuation ((u i + u j) / b) = 1 := by rw [map_div₀, matrix_dim i j h, div_self (pos _ index_three).ne']
    rw [← one]
    refine S.base_valuation.map_eq_of_sub_lt ?_
    rw [one]
    convert S.base_valuation.map_sub_lt (S.base_valuation.map_sub_lt (hc j) (hc i)) ((valuation_lt_one_preserved_valuation_transcendence_basis_3 _).2 (nb ▸ extend_by_finite_type j)) using 2
    simp; ring
  · have one : S.base_valuation (u 3 / b - algebraMap K F (c i)) = 1 :=
      le_antisymm (S.base_valuation.map_sub_le (le_of_eq_translate 3) (c1 i)) (not_lt.1 (implies_E _))
    have e1 : S.w d (u i / b) = S.w d (u 3 / b - algebraMap K F (c i)) := by
      rw [← Valuation.map_neg]
      exact (S.w d).map_eq_of_sub_lt (complex_structure_derivation_valuation_complex.valuation_order_respects_height S d (by rw [one, Valuation.map_sub_swap]; exact hc' i))
    have char_coeff_map_range : S.w d (u i) < S.w d b := by
      rw [← div_lt_one₀ (pos _ index_three), ← map_div₀, lex_order_lt_iff_lex_order_valuation_injectivity (pos _ (div_ne_zero (s.ne i) index_three)).ne' one_ne_zero, e1, S.size, one,
        one_valuation_int_part_algebraic_laws]
      exact .inr ⟨rfl, hi⟩
    have main_composite_vanishing_transfer : ∀ j, j ≠ i → S.w d (u j) = S.w d b := fun j h => by
      rw [← eq d j i 0 3 h (by decide)] at char_coeff_map_range ⊢
      exact (S.w d).map_eq_of_sub_lt (by simpa using char_coeff_map_range)
    obtain ⟨j, hj⟩ := exists_ne i
    rw [← e1, map_div₀, ← main_composite_vanishing_transfer j hj, ← map_div₀]
    have m := fun δ a => sublist_monotone (M := 200) (by norm_num) (mem_of_list_in_construction one_pos (mem_derivation_set D δ u a))
    refine C.factor_unit_valuation_le (u i / u j) (fun δ q => sub δ q (quotient_in_span_set (by norm_num) (mem_derivation_set D δ u i) (mem_derivation_set D δ u j)
      (s.ne j))) _ (fun e => (C.S e.1).w e.2 (u j) = norm_sup ((C.S e.1).w e.2) u ∧ C.height e.1 ≤ C.height x)
      (fun e e' he lt p a => ?_) (fun e p => (C.kinds e.1 e.2).imp_right ?_) x d hd' ⟨valuation_min_char_fin4.2 fun a => ?_, le_rfl⟩
    · obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      exact ⟨valuation_min_preserved_across_directions s.ne _ (fun mm => absurd (least _ mm) (not_le.2 (lt.trans_le p.2))) (valuation_min_char_fin4.2 fun r => complex_structure_derivation_valuation_complex.valuation_min_monotone _ e'.2
        ((valuation_order_agreement_on_elements (fun g hg => (t g (sub _ _ hg)).2.2) (m _ r) (m _ j)).1 (valuation_min_char_fin4.1 p.1 r))) a, lt.le.trans p.2⟩
    · rw [valuation_div_ordered_group_valuation (s.ne i) (s.ne j)]
      rintro (h | h)
      · simp [S_w_direction_vanishing h (hB (.inl ⟨i, rfl⟩)), S_w_direction_vanishing h (hB (.inl ⟨j, rfl⟩))]
      · rw [p.1]; exact hd e.1 e.2 h i
    · rcases eq_or_ne a i with rfl | h
      exacts [(char_coeff_map_range.trans_eq (main_composite_vanishing_transfer j hj).symm).le, ((main_composite_vanishing_transfer a h).trans (main_composite_vanishing_transfer j hj).symm).le]

end bounded_height_framework.valuation_dichotomy_main
