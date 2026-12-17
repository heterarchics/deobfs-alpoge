import Proofs.valuation_descent_ratios

namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem valuation_bound_squared_product {w : Valuation F Γ} {δ q : F → F} (ap : approximation_sequence 2 w δ) (fr : q_add_mul_structure w δ q) (norm_of_two_eq_half : (2 : F) ≠ 0) {g h c : F}
    (hg : g ≠ 0) (hh : h ≠ 0) {Y : Γ} (h1 : w (c * delta_symbol_half D δ g h) ≤ Y) (h2 : w (c * derivative_ratio_valuation_dichotomy_main D g) ≤ Y) (h3 : w (c * derivative_ratio_valuation_dichotomy_main D h) ≤ Y) :
    w (c ^ 2 * submodule_x D δ q (-g) h) ≤ Y ^ 2 := by
  have d0 : δ 0 = 0 := by simpa using ap.add 0 0
  have r : w ((δ g + δ (-g)) / (2 * g)) ≤ 1 := by
    have := ap.add g (-g)
    rw [add_neg_cancel, d0, zero_sub, ← neg_add', w.map_neg, w.map_neg, max_self] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [norm_of_two_eq_half, hg])), map_mul]; simpa using this
  have b : ∀ a, a ≠ 0 → w (q a / a ^ 2) ≤ 1 := fun a ha => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [ha])), map_pow]; exact fr.bound a
  have e : c ^ 2 * submodule_x D δ q (-g) h = (c * delta_symbol_half D δ g h - (δ g + δ (-g)) / (2 * g) * (c * derivative_ratio_valuation_dichotomy_main D h)) ^ 2 +
      q (-g) / (-g) ^ 2 * (c * derivative_ratio_valuation_dichotomy_main D h) ^ 2 + q h / h ^ 2 * (c * derivative_ratio_valuation_dichotomy_main D g) ^ 2 + c * derivative_ratio_valuation_dichotomy_main D g * (c * derivative_ratio_valuation_dichotomy_main D h) := by
    simp only [submodule_x, delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, map_neg]; field_simp; ring
  have p : ∀ a, w a ≤ Y → w (a ^ 2) ≤ Y ^ 2 := fun a ha => by rw [map_pow]; exact pow_le_pow_left₀ zero_le' ha 2
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_add_le (p _ (w.map_sub_le h1 ?_)) ?_) ?_) ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' r).trans h3
  · exact (mul_le_of_le_one_left' (b _ (neg_ne_zero.2 hg))).trans (p _ h3)
  · exact (mul_le_of_le_one_left' (b _ hh)).trans (p _ h2)
  · rw [sq]; exact mul_le_mul' h2 h3

theorem seventh_power_product_identity_from_valuation (hD : valuation_sum_and_ratio_property) : seventh_power_product_identity := by
  rintro ⟨-, hS, -, hN, -⟩ K F _ _ _ _ _ D u s w δ q h2 ap fr relative_measure_of_cell_submodule l1 ⟨σ, E, h_prime_order, residue_field_alg_instance, exp_quadratic_approx⟩
  have cross_term_matrix := hS K F D u s w δ q h2 ap fr
  have norm_of_two_eq_half : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  obtain ⟨-, -, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2⟩ := (valuation_dichotomy_valuation_dichotomy_main s (w.map_add_lt relative_measure_of_cell_submodule l1)).resolve_left fun c => relative_measure_of_cell_submodule.ne c.1
  have v0 := s.ne 0; have v1 := s.ne 1; have v2 := s.ne 2; have v3 := s.ne 3
  have P : ∏ i, u i = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have pos : ∀ {a : F}, a ≠ 0 → 0 < w a := fun h => zero_lt_iff.2 (by simpa)
  have lt : ∀ {a b : F}, b ≠ 0 → w a < w b → w (a / b) < 1 := fun h c => by rwa [map_div₀, div_lt_one₀ (pos h)]
  have witt_ratio_eq_one : w (u 3 / u 2) = 1 := by rw [map_div₀, witt_vector_generator_root_height_bounds_3_2.trans primrec_snd_unpair.symm, div_self (pos v2).ne']
  have succ_above_zero_two := lt v2 (primrec_snd_unpair ▸ relative_measure_of_cell_submodule)
  have sigma_tendsto_at_top : ∀ {a b : F}, w a < norm_sup w u → w b = norm_sup w u → w (a + b) = norm_sup w u := fun ha hb =>
    (w.map_add_eq_of_lt_right (hb ▸ ha)).trans hb
  have small : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f < 1 → w k ^ 7 ≤ total_rank_sum D w δ u → valuation_lt_r w u G < total_rank_sum D w δ u :=
    fun e hf hk => by
      rw [valuation_lt_r, e, map_mul, mul_pow]
      exact (mul_le_mul_right hk _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_iff.2 cross_term_matrix.1) (pow_lt_one₀ zero_le' hf (by norm_num)))
  have p_is_nonunit : ∀ G, valuation_lt_r w u G = (w ((∏ i, u i) ^ 2 / u 0) * w G ^ 7) ^ 7 := perm_valuation_formula w u 1
  have R : (pair_sup D w u * cross_pair_norm D w u) ^ 7 ≤ total_rank_sum D w δ u := by
    by_cases z : cross_pair_norm D w u < pair_sup D w u
    · rw [cross_term_matrix.2.2 z]; exact le_max_of_le_left (le_max_left _ _)
    have nz : ¬ exists_small_pair D w u := by
      rintro ⟨i, hi⟩
      have := (hD K F D _ (s.bounded_equiv (Equiv.swap 1 i.succ)) w (by rw [derivation_symmetric_fn_perm_invariant]; exact hi)).1
      rw [perm_invariance_of] at this
      fin_cases i
      · exact z (by rw [good_tuple_drop, cross_pair_norm, pp_permutation_equivariance_valuation_dichotomy_main, pp_permutation_equivariance_valuation_dichotomy_main] at hi; exact hi)
      · exact this.ne (sigma_tendsto_at_top relative_measure_of_cell_submodule primrec_snd_unpair)
      · exact this.ne (sigma_tendsto_at_top relative_measure_of_cell_submodule witt_vector_generator_root_height_bounds_3_2)
    have : cross_pair_norm D w u ≤ pair_sup D w u := max_le (pp_bounded_by_f _ _ _ _) (pp_bounded_by_f _ _ _ _)
    calc _ ≤ (pair_sup D w u * pair_sup D w u) ^ 7 := by gcongr
      _ = pair_sup D w u ^ 14 := by rw [← sq, ← pow_mul]
      _ ≤ total_rank_sum D w δ u := by rw [total_rank_sum, dif_neg nz]; exact pow_le_pow_left₀ zero_le' (le_max_left _ _) _
  have R' : ∀ i j k l, pp D w u k l ≤ cross_pair_norm D w u → w (pp_element D u i j 3 * pp_element D u k l 3) ^ 7 ≤ total_rank_sum D w δ u := fun i j k l h =>
    le_trans (by rw [map_mul, ← valuation_of_pp_element witt_vector_generator_root_height_bounds_3_2, ← valuation_of_pp_element witt_vector_generator_root_height_bounds_3_2]; gcongr; exact pp_bounded_by_f _ _ _ _) R
  suffices h : ∃ E' M, solution_form D w δ q u E' ∧ valuation_lt_r w u (E' - M) < total_rank_sum D w δ u ∧
      w M = w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / u 2) by
    obtain ⟨E', M, i', c, m⟩ := h
    have a := (((hN K F D u s w δ q h2 ap fr).2 E' i').2 σ E h_prime_order residue_field_alg_instance).trans_lt
      (mul_lt_of_lt_one_left (zero_lt_iff.2 cross_term_matrix.1) (pow_lt_one₀ zero_le' h2 (by norm_num)))
    rw [perm_valuation_formula, h_prime_order] at exp_quadratic_approx
    rw [p_is_nonunit] at a c
    rw [← w.map_eq_of_sub_lt (pow_seven_order (a.trans_eq exp_quadratic_approx.symm))] at exp_quadratic_approx
    rw [Valuation.map_sub_swap] at c
    rw [← w.map_eq_of_sub_lt (pow_seven_order (c.trans_eq exp_quadratic_approx.symm)), m, ← p_is_nonunit, valuation_lt_r,
      show (∏ i, u i) ^ 2 * (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / u 2) ^ 7 / u 0 =
        (u 3 / u 2) ^ 5 * (pp_element D u 0 1 3 * pp_element D u 1 3 3) by
          rw [P]; unfold pp_element; generalize derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) = x; generalize derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) = y; field_simp,
      map_mul, map_pow, witt_ratio_eq_one, one_pow, one_mul, map_mul] at exp_quadratic_approx
    rwa [valuation_of_pp_element witt_vector_generator_root_height_bounds_3_2, valuation_of_pp_element witt_vector_generator_root_height_bounds_3_2]
  obtain ⟨one_le_I1, three_le_two_pow_I1⟩ := s.derivation_ratio_identities
  by_cases N : witt_congruence_pair D w u
  · have h_beta_2 := s.off 0 1 (by decide)
    have h_upper_unipotent_apply : w (u 0) = w (u 1) := J_integral_formula (by rw [add_comm]; exact N.2.1)
    have gamma1_le_two_pow_I1 : w (u 1 / u 0) = 1 := by rw [map_div₀, h_upper_unipotent_apply, div_self (pos v1).ne']
    have open_ball : (u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) =
        (u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / u 3 := by
      rw [valuation_quotient_rule_pairing_valuation_bounds h_beta_2 v3, valuation_quotient_rule_pairing_valuation_bounds v1 v3, valuation_quotient_rule_pairing_valuation_bounds v0 v1, map_add]; field_simp; ring
    have g23_has_valuation_one : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by field_simp; linear_combination s.all_four_holds
    have on : derivative_ratio_valuation_dichotomy_main D (-(u 1 / u 3)) = derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by simp [derivative_ratio_valuation_dichotomy_main, neg_div_neg_eq]
    refine ⟨_, u 3 / u 2 * (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / u 2), .inl ⟨N, rfl⟩, ?_, by rw [map_mul, witt_ratio_eq_one, one_mul]⟩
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
    have product_le_c_m_sq_both_le_m := key (u 1 * sum_ratio_term D δ u) (small (f := (u 0 / u 2) ^ 6 * ((u 1 / u 0) ^ 14 * (u 3 / u 2) ^ 8))
      (k := ((∏ i, u i) * sum_ratio_term D δ u ^ 7 * u 3 ^ 3) ^ 2) (by generalize sum_ratio_term D δ u = j; field_simp)
      (by simp only [map_mul, map_pow, gamma1_le_two_pow_I1, witt_ratio_eq_one, one_pow, mul_one]; exact pow_lt_one₀ zero_le' succ_above_zero_two (by norm_num))
      (by rw [Z, map_pow, ← pow_mul, map_mul, map_pow w (u 3), witt_vector_generator_root_height_bounds_3_2]
          refine le_max_of_le_right (le_max_of_le_right ?_)
          rw [case_bound, if_pos N])) le_rfl
    have product_le_c_m_sq_one_le_cm := key ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))
      (small (f := (u 0 + u 1) / u 1 * ((u 0 + u 1) / u 3) ^ 6 * ((u 1 / u 0) ^ 6 * (u 3 / u 2) ^ 12))
      (k := ((u 0 + u 1) / u 3) ^ 7 * pp_element D u 1 3 3 ^ 2 / (u 1 / u 3) ^ 5)
      (by rw [P]; unfold pp_element; generalize derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) = x; generalize u 0 + u 1 = β; field_simp)
      (by simp only [map_mul, map_pow, gamma1_le_two_pow_I1, witt_ratio_eq_one, one_pow, mul_one]
          exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le' (lt v3 N.2.2).le)).trans_lt (lt v1 N.2.1))
      (by rw [Z]
          refine le_max_of_le_left (le_max_of_le_right ?_)
          rw [min_pair_ratio, h_upper_unipotent_apply, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, max_self, max_self, min_eq_left l1.le, map_div₀, map_mul, map_pow, map_pow, map_pow,
            map_div₀, map_div₀, witt_vector_generator_root_height_bounds_3_2, ← valuation_of_pp_element witt_vector_generator_root_height_bounds_3_2]
          have := pp_bounded_by_f (D := D) w u 1 3
          refine pow_le_pow_left₀ zero_le' ?_ 7
          rw [div_eq_mul_inv, div_eq_mul_inv (_ * pair_sup D w u ^ 2)]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le' this 2) _) _))
    have product_le_c_m_sq_one_le_cm_sym := key (u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / u 3) (small (f := (u 0 / u 2) ^ 6 * (u 3 / u 2) ^ 6)
      (k := pp_element D u 0 1 3 * pp_element D u 0 1 3) (by rw [P]; unfold pp_element; generalize derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) = x; field_simp)
      (by simp only [map_mul, map_pow, witt_ratio_eq_one, one_pow, mul_one]; exact pow_lt_one₀ zero_le' succ_above_zero_two (by norm_num))
      (R' 0 1 0 1 (le_max_left _ _)))
    by_contra c
    have c1 := fun a b => c (product_le_c_m_sq_both_le_m a b); have c2 := fun a b => c (product_le_c_m_sq_one_le_cm a le_rfl b); have matrix_divisibility_implies_subspace_preservation := fun a b => c (product_le_c_m_sq_one_le_cm_sym a b le_rfl)
    generalize w (u 1 * sum_ratio_term D δ u) = x at c1 c2 matrix_divisibility_implies_subspace_preservation
    generalize w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) = y at c1 c2 matrix_divisibility_implies_subspace_preservation
    generalize w (u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / u 3) = z at c1 c2 matrix_divisibility_implies_subspace_preservation
    rcases le_total x y with a | a
    · exact (le_total z y).elim (c2 a) fun b => matrix_divisibility_implies_subspace_preservation (a.trans b) b
    · exact (le_total z x).elim (c1 a) fun b => matrix_divisibility_implies_subspace_preservation b (a.trans b)
  · have t0 : good_tuple_drop 0 u = u := by ext i; simp [good_tuple_drop]
    have choice_alpha_exponential_bound : solution_form D w δ q (u ∘ Equiv.swap 0 2) (specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2) := by
      refine .inr ⟨fun i c => ?_,    .inl ⟨by rw [perm_invariance_of]; exact primrec_snd_unpair, rfl⟩⟩
      fin_cases i
      · exact absurd (show w (u 2    + u 1) < w (u 1) from c.2.1) (by rw [add_comm, sigma_tendsto_at_top l1 primrec_snd_unpair]; exact l1.not_gt)
      · exact absurd (show w (u 2    + u 0) < w (u 0) from c.2.1) (by rw [add_comm, sigma_tendsto_at_top relative_measure_of_cell_submodule primrec_snd_unpair]; exact relative_measure_of_cell_submodule.not_gt)
      · obtain ⟨a, b, c⟩ := c
        have e : w (u 0 + u 1) = w   (u 2 + u 3) := by
          rw [show u 0 + u 1 = -(u   2 + u 3) by linear_combination s.all_four_holds, w.map_neg]
        rw [good_tuple_drop, derivation_symmetric_fn_perm_invariant, derivation_symmetric_fn_perm_invariant, cross_pair_norm, pp_permutation_equivariance_valuation_dichotomy_main, pp_permutation_equivariance_valuation_dichotomy_main, pp_permutation_equivariance_valuation_dichotomy_main, pp_permutation_equivariance_valuation_dichotomy_main, max_comm] at a
        exact N ⟨a, e.trans_lt c,    e.trans_lt b⟩
    have product_le_exponential := ((hN K F D _ (s.bounded_equiv _) w δ q h2 ap fr).2 _ choice_alpha_exponential_bound).1
    rw [cross_term_matrix.2.1, valuation_lt_r, show ∏ i, (u ∘ Equiv.swap 0 2) i = ∏ i, u i from Equiv.prod_comp _ u] at product_le_exponential
    refine ⟨_, _, .inr ⟨fun i c =>   ?_, .inr ⟨relative_measure_of_cell_submodule, primrec_snd_unpair, witt_vector_generator_root_height_bounds_3_2, rfl⟩⟩, ?_, rfl⟩
    · fin_cases i
      · exact N (t0 ▸ c)
      · exact (show w (u 0 + u 2)    < w (u 2) from c.2.1).ne ((sigma_tendsto_at_top relative_measure_of_cell_submodule primrec_snd_unpair).trans primrec_snd_unpair.symm)
      · exact (show w (u 0 + u 3)    < w (u 3) from c.2.1).ne ((sigma_tendsto_at_top relative_measure_of_cell_submodule witt_vector_generator_root_height_bounds_3_2).trans witt_vector_generator_root_height_bounds_3_2.symm)
    refine (subadditivity_bound_valuation_dichotomy_main w u 1 _ (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) / u 2)).trans_lt (max_lt ?_ ?_)
    · refine small (f := (u 0 / u    2) ^ 6) ?_ (by rw [map_pow]; exact pow_lt_one₀ zero_le' succ_above_zero_two (by norm_num)) product_le_exponential
      rw [weight_function_sum_of_ratios, show (u ∘ Equiv.swap 0 2) 0 = u 2 from rfl]
      generalize specific_cross_term D δ q _ = H
      rw [show ∀ x y z : F, u 0 *    H / u 2 ^ 2 + x * (y + z) / u 2 - x * y / u 2 - x * z / u 2 = u 0 * H / u 2 ^ 2 from
        fun _ _ _ => by ring]
      field_simp
    · refine small (f := u 0 / u 2   * (u 1 / u 2) * (u 3 / u 2) ^ 4) ?_ ?_ (R' 1 3 2 3 (le_max_right _ _))
      · rw [P]; unfold pp_element; generalize derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) = x; generalize derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = y; field_simp
      · rw [map_mul, map_pow, witt_ratio_eq_one, one_pow, mul_one, map_mul]
        exact (mul_le_of_le_one_right' (lt v2 (primrec_snd_unpair ▸ l1)).le).trans_lt succ_above_zero_two

end bounded_height_framework.valuation_dichotomy_main
