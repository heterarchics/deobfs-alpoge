import Proofs.valuation_product_bound

namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem sum_of_two_elements_in_enumerated_list (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : u i + u j ∈ test_list D δ u := by
  unfold test_list
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨j, rfl⟩))⟩))

theorem valuation_bound_on_rational_expression [IsAlgClosed K] [CharZero K] (hS : nonzero_symmetric_valuation) {u : Fin 4 → F} (s : sub_equiv_inductive D u) {w : Valuation F Γ}
    {δ q : F → F} (h2 : w 2 < 1) (ap : approximation_sequence 2 w δ) (fr : q_add_mul_structure w δ q) (N : witt_congruence_pair D w u) (un : ∀ i, w (u i) = norm_sup w u)
    (hX : total_rank_sum D w δ u < pair_sup D w u ^ 14) :
    valuation_lt_r w u (normalized_cross_term D δ q u / u 0 - u 3 / u 2 * (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / u 2)) < total_rank_sum D w δ u := by
  have cross_term_matrix := hS K F D u s w δ q h2 ap fr
  have norm_of_two_eq_half : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have primrec_snd_unpair := un 2; have witt_vector_generator_root_height_bounds_3_2 := un 3
  have v0 := s.ne 0; have v1 := s.ne 1; have v2 := s.ne 2; have v3 := s.ne 3
  have P : ∏ i, u i = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have pos : ∀ {a : F}, a ≠ 0 → 0 < w a := fun h => zero_lt_iff.2 (by simpa)
  have lt : ∀ {a b : F}, b ≠ 0 → w a < w b → w (a / b) < 1 := fun h c => by rwa [map_div₀, div_lt_one₀ (pos h)]
  have witt_ratio_eq_one : w (u 3 / u 2) = 1 := by rw [map_div₀, witt_vector_generator_root_height_bounds_3_2.trans primrec_snd_unpair.symm, div_self (pos v2).ne']
  have small : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f < 1 → w k ^ 7 ≤ total_rank_sum D w δ u → valuation_lt_r w u G < total_rank_sum D w δ u :=
    fun e hf hk => by
      rw [valuation_lt_r, e, map_mul, mul_pow]
      exact (mul_le_mul_right hk _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_iff.2 cross_term_matrix.1) (pow_lt_one₀ zero_le' hf (by norm_num)))
  have p_is_nonunit : ∀ G, valuation_lt_r w u G = (w ((∏ i, u i) ^ 2 / u 0) * w G ^ 7) ^ 7 := perm_valuation_formula w u 1
  have h_beta_2 := s.off 0 1 (by decide)
  have h_upper_unipotent_apply : w (u 0) = w (u 1) := J_integral_formula (by rw [add_comm]; exact N.2.1)
  have gamma1_le_two_pow_I1 : w (u 1 / u 0) = 1 := by rw [map_div₀, h_upper_unipotent_apply, div_self (pos v1).ne']
  have open_ball : (u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / u 3 := by
    rw [valuation_quotient_rule_pairing_valuation_bounds h_beta_2 v3, valuation_quotient_rule_pairing_valuation_bounds v1 v3, valuation_quotient_rule_pairing_valuation_bounds v0 v1, map_add]; field_simp; ring
  have g23_has_valuation_one : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by field_simp; linear_combination s.all_four_holds
  have on : derivative_ratio_valuation_dichotomy_main D (-(u 1 / u 3)) = derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by simp [derivative_ratio_valuation_dichotomy_main, neg_div_neg_eq]
  have e : normalized_cross_term D δ q u / u 0 - u 3 / u 2 * (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / u 2) =
      ((u 0 + u 1) / u 3) ^ 2 * submodule_x D δ q (-(u 1 / u 3)) ((u 0 + u 1) / u 3) * (u 3 ^ 2 / (u 0 * u 2 ^ 2)) := by
    simp only [normalized_cross_term, neg_div, g23_has_valuation_one, on]
    rw [show ∀ b x y : F, b * x * (y - x) = x * (b * y - b * x) from fun _ _ _ => by ring, open_ball]
    generalize submodule_x D δ q _ _ = f; generalize derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) = x; generalize derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) = y
    field_simp; ring
  have Z := cross_term_matrix.2.2 N.1
  have key : ∀ y : F, valuation_lt_r w u (y ^ 2 * (u 3 ^ 2 / (u 0 * u 2 ^ 2))) < total_rank_sum D w δ u → w (u 1 * sum_ratio_term D δ u) ≤ w y →
      w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≤ w y → w (u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / u 3) ≤ w y →
      valuation_lt_r w u (normalized_cross_term D δ q u / u 0 - u 3 / u 2 * (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / u 2)) < total_rank_sum D w δ u := fun y h a b c => by
    have := valuation_bound_squared_product (D := D) ap fr norm_of_two_eq_half (div_ne_zero v1 v3) (div_ne_zero h_beta_2 v3) (c := (u 0 + u 1) / u 3)
      (by convert a using 2; unfold sum_ratio_term; generalize delta_symbol_half D δ _ _ = j; field_simp) b (open_ball ▸ w.map_add_le b c)
    refine lt_of_le_of_lt ?_ h
    rw [e, p_is_nonunit, p_is_nonunit, map_mul, map_mul w (y ^ 2), map_pow w y]; gcongr
  have h_contradiction : w (u 0 / u 2) = 1 := by rw [map_div₀, (un 0).trans primrec_snd_unpair.symm, div_self (pos v2).ne']
  have one : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f = 1 → w k ^ 7 < total_rank_sum D w δ u →
      valuation_lt_r w u G < total_rank_sum D w δ u := fun e hf hk => by rwa [valuation_lt_r, e, map_mul, hf, one_mul]
  have distance_p1X_2L : ∀ {a e : Γ} (i j : ℕ), a < e → e ^ (i + 1) * a ^ (j + 1) ≤ total_rank_sum D w δ u →
      a ^ (i + 1) * a ^ (j + 1) < total_rank_sum D w δ u := fun {a e} i j h c => by
    rcases eq_or_ne a 0 with rfl | n
    · simpa [zero_lt_iff] using cross_term_matrix.1
    · exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h zero_le' (by omega)) (pow_pos (zero_lt_iff.2 n) _)).trans_le c
  have product_le_c_m_sq_both_le_m := key (u 1 * sum_ratio_term D δ u) (one (f := (u 0 / u 2) ^ 6 * ((u 1 / u 0) ^ 14 * (u 3 / u 2) ^ 8))
    (k := ((∏ i, u i) * sum_ratio_term D δ u ^ 7 * u 3 ^ 3) ^ 2) (by generalize sum_ratio_term D δ u = j; field_simp)
    (by simp only [map_mul, map_pow, gamma1_le_two_pow_I1, witt_ratio_eq_one, h_contradiction, one_pow, mul_one])
    (by have j : w ((∏ i, u i) * sum_ratio_term D δ u ^ 7 * u 3 ^ 3) = case_bound D w δ u := by
          rw [case_bound, if_pos N, map_mul, map_pow w (u 3), witt_vector_generator_root_height_bounds_3_2]
        have a : case_bound D w δ u ^ 14 ≤ total_rank_sum D w δ u := Z ▸ le_max_of_le_right (le_max_right _ _)
        have b : (min_pair_ratio w u * pair_sup D w u) ^ 6 * case_bound D w δ u ^ 8 ≤ total_rank_sum D w δ u := Z ▸ le_max_of_le_right (le_max_left _ _)
        rw [min_pair_ratio, un 0, un 1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, max_self, min_self, div_self (witt_vector_generator_root_height_bounds_3_2 ▸ (pos v3).ne'), one_mul] at b
        rw [map_pow, j, ← pow_mul, show 2 * 7 = 6 + 8 from rfl, pow_add]
        exact distance_p1X_2L 5 7 (lt_of_pow_lt_pow_left₀ 14 zero_le' (a.trans_lt hX)) b)) le_rfl
  have product_le_c_m_sq_one_le_cm := key ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))
    (small (f := (u 0 + u 1) / u 1 * ((u 0 + u 1) / u 3) ^ 6 * ((u 1 / u 0) ^ 6 * (u 3 / u 2) ^ 12))
    (k := ((u 0 + u 1) / u 3) ^ 7 * pp_element D u 1 3 3 ^ 2 / (u 1 / u 3) ^ 5)
    (by rw [P]; unfold pp_element; generalize derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) = x; generalize u 0 + u 1 = β; field_simp)
    (by simp only [map_mul, map_pow, gamma1_le_two_pow_I1, witt_ratio_eq_one, one_pow, mul_one]
        exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le' (lt v3 N.2.2).le)).trans_lt (lt v1 N.2.1))
    (by rw [Z]
        refine le_max_of_le_left (le_max_of_le_right ?_)
        rw [min_pair_ratio, un 0, un 1, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, max_self, min_self, map_div₀, map_mul, map_pow, map_pow, map_pow,
          map_div₀, map_div₀, witt_vector_generator_root_height_bounds_3_2, un 1, ← valuation_of_pp_element witt_vector_generator_root_height_bounds_3_2]
        have := pp_bounded_by_f (D := D) w u 1 3
        refine pow_le_pow_left₀ zero_le' ?_ 7
        rw [div_eq_mul_inv, div_eq_mul_inv (_ * pair_sup D w u ^ 2)]
        exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le' this 2) _) _))
  have product_le_c_m_sq_one_le_cm_sym := key (u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / u 3) (one (f := (u 0 / u 2) ^ 6 * (u 3 / u 2) ^ 6)
    (k := pp_element D u 0 1 3 * pp_element D u 0 1 3) (by rw [P]; unfold pp_element; generalize derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) = x; field_simp)
    (by simp only [map_mul, map_pow, witt_ratio_eq_one, h_contradiction, one_pow, mul_one])
    (by have a : (pair_sup D w u * cross_pair_norm D w u) ^ 7 ≤ total_rank_sum D w δ u := Z ▸ le_max_of_le_left (le_max_left _ _)
        have b : pp D w u 0 1 ≤ cross_pair_norm D w u := le_max_left _ _
        rw [mul_pow] at a
        rw [map_mul, ← valuation_of_pp_element witt_vector_generator_root_height_bounds_3_2, mul_pow]
        exact lt_of_le_of_lt (by gcongr) (distance_p1X_2L 6 6 N.1 a)))
  by_contra c
  have c1 := fun a b => c (product_le_c_m_sq_both_le_m a b); have c2 := fun a b => c (product_le_c_m_sq_one_le_cm a le_rfl b); have matrix_divisibility_implies_subspace_preservation := fun a b => c (product_le_c_m_sq_one_le_cm_sym a b le_rfl)
  generalize w (u 1 * sum_ratio_term D δ u) = x at c1 c2 matrix_divisibility_implies_subspace_preservation
  generalize w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) = y at c1 c2 matrix_divisibility_implies_subspace_preservation
  generalize w (u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / u 3) = z at c1 c2 matrix_divisibility_implies_subspace_preservation
  rcases le_total x y with a | a
  · exact (le_total z y).elim (c2 a) fun b => matrix_divisibility_implies_subspace_preservation (a.trans b) b
  · exact (le_total z x).elim (c1 a) fun b => matrix_divisibility_implies_subspace_preservation b (a.trans b)

theorem edge_min_valuation_inequality {u : Fin 4 → F} (s : sub_equiv_inductive D u) {B : Set F} (hB : le_base u ⊆ B)
    (C : search_tree_structure D B fun δ q => permuted_extended_span_set D δ q u) (sub : ∀ δ q, closure_set D δ u ⊆ permuted_extended_span_set D δ q u) (e : Σ x, (C.S x).Dir)
    {i j : Fin 4} (h : i ≠ j) : (∃ e', C.Edge e e') ∨
      min (valuation_int_part ((C.S e.1).w e.2 (u i))) (valuation_int_part ((C.S e.1).w e.2 (u j))) ≤ valuation_int_part ((C.S e.1).w e.2 (u i + u j)) := by
  refine (C.kinds e.1 e.2).imp_right ?_
  rintro (f | ⟨v, triple_from_xy, -, -, -, h3⟩)
  · simp [S_w_direction_vanishing f (hB (.inl ⟨i, rfl⟩)), S_w_direction_vanishing f (hB (.inr ⟨i, j, rfl⟩))]
  · have m := fun a ha => (h3 a (sub _ _ (mem_of_list_in_construction (by norm_num) ha))).1
    rw [m _ (mem_derivation_set D _ u i), m _ (mem_derivation_set D _ u j), m _ (sum_of_two_elements_in_enumerated_list _ u i j)]
    have o : ∀ k, v (u i + u j) ≤ v (u k) → valuation_int_part (v (u k)) ≤ valuation_int_part (v (u i + u j)) := fun k c =>
      (((lex_order_le_iff_lex_order_valuation_injectivity (by simp [s.off i j h]) (by simp [s.ne])).1 c).resolve_left (by simp [triple_from_xy.1])).2
    exact min_le_iff.2 ((le_max_iff.1 (v.map_add _ _)).imp (o i) (o j))

end bounded_height_framework.valuation_dichotomy_main
