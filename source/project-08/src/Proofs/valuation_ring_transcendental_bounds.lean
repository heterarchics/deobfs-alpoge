module
public import Proofs.bivariate_valuation_derivation
public import Proofs.sylvester_height_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler.valuation_ring_transcendental_bounds
open valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {G : ℕ → ℕ}

lemma iterate_growth_bound_valuation_ring_transcendental_bounds_2 (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) :
    (1 + g + 2 * g * g) * (2 * g) ≤ G^[6] g := by
  have h1 : (1 + g + 2 * g * g) * (2 * g) ≤ (g + 2) ^ (g + 2) := by
    rcases Nat.lt_or_ge g 2 with hg | hg
    · interval_cases g <;> norm_num
    · calc (1 + g + 2 * g * g) * (2 * g) = 4 * g ^ 3 + 2 * g ^ 2 + 2 * g := by ring
        _ ≤ g ^ 4 + 8 * g ^ 3 + 24 * g ^ 2 + 32 * g + 16 := by
          nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
        _ = (g + 2) ^ 4 := by ring
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : G g ≤ G^[6] g := by
    simpa using (growth_hierarchy_axioms_holds G hG).2.2.2.1 1 6 g g (by norm_num) le_rfl
  exact h1.trans ((hG.2 g).trans h2)

omit [NumberField F] in
lemma derivative_preserves_degree_bound_valuation_ring_transcendental_bounds {P : F[X][X]} {g : ℕ} (hP : bounded_bivariate_polynomial P g) :
    bounded_bivariate_polynomial (derivative P) g := by
  refine ⟨(natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hP.1), fun i => ?_⟩
  rw [coeff_derivative]
  refine natDegree_mul_le.trans ?_
  have : ((i : F[X]) + 1).natDegree = 0 := by
    rw [← Nat.cast_succ]; exact natDegree_natCast _
  rw [this, add_zero]
  exact hP.2 _

lemma encard_bound_for_valuations_not_closed_under_derivation (hV : ultrafilter_limit_field_axioms) (hG : good_function_structure_probabilistic_independence_bounds G) {P : F[X][X]} {t y : K} {g : ℕ}
    (hM : entropy_axioms_full P t y) (hP : bounded_bivariate_polynomial P g) {D : Derivation F K K} (hD : D t = 1) :
    {O : upper_range_set F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)}.encard ≤ G^[6] g := by
  classical
  obtain ⟨hfin, hrank⟩ := entropy_axioms_full.finite_2 hM
  have pred_trace := hM.transcendental
  have hP0 : P ≠ 0 := by
    intro h
    have := hM.natDegree_pos
    simp [h] at this
  have lead_coeff_ne_zero : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have h_deg_bound_2 : P.leadingCoeff.natDegree ≤ g := hP.2 _
  obtain ⟨V, R, r_nonneg, h_sign_order_bounds, is_valuation_ring_2⟩ :=
    bezout_identity_bounded_degree hM hP (derivative_preserves_degree_bound_valuation_ring_transcendental_bounds hP) (derivative_nonzero_at_minimal_poly hM)
  have h_lift_preserves_pair : eval_poly_in_poly t y (V * derivative P) = eval_poly_in_poly t y (C R) := by
    simpa [eval_poly_in_poly, eval₂_mul, eval₂_C] using is_valuation_ring_2
  have hsub : {O : upper_range_set F K | ¬ (t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, D f ∈ O.1)} ⊆
      ({O : upper_range_set F K | t ∉ O.1} ∪ {O | P.leadingCoeff.eval (valuation_apply_x O t) = 0}) ∪
        {O | R.eval (valuation_apply_x O t) = 0} := by
    intro O hO
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hO ⊢
    by_cases t_in_o : t ∈ O.1
    swap
    · exact Or.inl (Or.inl t_in_o)
    by_cases hl : P.leadingCoeff.eval (valuation_apply_x O t) = 0
    · exact Or.inl (Or.inr hl)
    have h_key_input : y ∈ O.1 := root_in_open_set_if_leading_coeff_nonzero hV hM t_in_o hl
    refine Or.inr ?_
    by_contra mul_inv_cancel_3
    apply hO
    refine ⟨t_in_o, h_key_input, derivation_preserves_valuation_ring_valuation_ring_transcendental_bounds hV hM hD t_in_o h_key_input fun hs => mul_inv_cancel_3 ?_⟩
    have e1 := (iterated_eval_in_valuation_ring hV t_in_o h_key_input (V * derivative P)).2
    have e2 := (iterated_eval_in_valuation_ring hV t_in_o h_key_input (C R)).2
    have eval_rename_sum_inr_eq_aeval_map := (iterated_eval_in_valuation_ring hV t_in_o h_key_input (derivative P)).2
    calc R.eval (valuation_apply_x O t) = (C R).evalEval (valuation_apply_x O t) (valuation_apply_x O y) := by rw [evalEval_C]
      _ = valuation_apply_x O (eval_poly_in_poly t y (C R)) := e2.symm
      _ = valuation_apply_x O (eval_poly_in_poly t y (V * derivative P)) := by rw [h_lift_preserves_pair]
      _ = (V * derivative P).evalEval (valuation_apply_x O t) (valuation_apply_x O y) := e1
      _ = V.evalEval (valuation_apply_x O t) (valuation_apply_x O y) *
          (derivative P).evalEval (valuation_apply_x O t) (valuation_apply_x O y) := evalEval_mul _   _ _ _
      _ = 0 := by rw [← eval_rename_sum_inr_eq_aeval_map, hs, mul_zero]
  have hn : finrank F⟮t⟯ K ≤ g := by rw [hrank]; exact hP.1
  have h_factorization_8 : 2 * finrank F⟮t⟯ K + P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) +
      R.natDegree * (2 * finrank F⟮t⟯ K) ≤ G^[6] g := by
    refine le_trans ?_ (iterate_growth_bound_valuation_ring_transcendental_bounds_2 hG g)
    have e : 2 * finrank F⟮t⟯ K + P.leadingCoeff.natDegree * (2 * finrank F⟮t⟯ K) +
        R.natDegree * (2 * finrank F⟮t⟯ K) =
        (1 + P.leadingCoeff.natDegree + R.natDegree) * (2 * finrank F⟮t⟯ K) := by ring
    rw [e]
    exact Nat.mul_le_mul (add_le_add (add_le_add le_rfl h_deg_bound_2) h_sign_order_bounds) (Nat.mul_le_mul_left 2 hn)
  have h1 := encard_poles_of_transcendental_bound hV pred_trace hfin
  have h2 := encard_zeros_of_eval_bound hV pred_trace hfin lead_coeff_ne_zero
  have h3 := encard_zeros_of_eval_bound hV pred_trace hfin r_nonneg
  refine (Set.encard_le_encard hsub).trans ?_
  refine (Set.encard_union_le _ _).trans ?_
  refine (add_le_add (Set.encard_union_le _ _) h3).trans ?_
  refine (add_le_add (add_le_add h1 h2) le_rfl).trans ?_
  rw [← Nat.cast_add, ← Nat.cast_add]
  exact ENat.natCast_le_natCast.mpr h_factorization_8

lemma valuation_map_multiplicative (hV : ultrafilter_limit_field_axioms) {O : upper_range_set F K} {x z : K} (hx : x ∈ O.1)
    (hz : z ∈ O.1) : valuation_apply_x O (x * z) = valuation_apply_x O x * valuation_apply_x O z := by
  obtain ⟨φ, hφ, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨x, hx⟩ ⟨z, hz⟩
  rw [hφ, hφ, hφ] at h
  simpa using h

lemma cubic_lower_bound_iterated_growth (hG : good_function_structure_probabilistic_independence_bounds G) (g : ℕ) : 8 * (g + 1) ^ 3 ≤ G^[6] g := by
  have hmono : G^[2] g ≤ G^[6] g := (growth_hierarchy_axioms_holds G hG).2.2.2.1 2 6 g g (by norm_num) le_rfl
  have h2 : G^[2] g = G (G g) := rfl
  have h_iso := hG.2 (G g)
  have h_thousand_le := hG.2 g
  have homogeneous_component_id : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
  have h4 : g + 4 ≤ G g + 2 := by omega
  have e1 : (g + 4) ^ 4 ≤ (g + 4) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have e2 : (g + 4) ^ (G g + 2) ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_left h4 _
  have eval_rename_sum_inr_eq_aeval_map : 8 * (g + 1) ^ 3 ≤ (g + 4) ^ 4 := by nlinarith [sq_nonneg (g + 1), sq_nonneg (g + 4)]
  omega

lemma encard_bound_for_valuations_with_height_condition (hV : ultrafilter_limit_field_axioms) (hG : good_function_structure_probabilistic_independence_bounds G) {P : F[X][X]} {t y : K} {g : ℕ}
    {H : ℝ} (hM : entropy_axioms_full P t y) (hP : bounded_bivariate_polynomial P g) (h_height_bound_15 : bounded_level_bound P ≤ H) {a : K}
    (ha : homogeneous_eval_membership_relation F t y g H a) (ha0 : a ≠ 0) :
    {O : upper_range_set F K | valuation_apply_x O a = 0 ∨
      G^[6] g * (1 + H + ht (valuation_apply_x O t) + ht (valuation_apply_x O y)) < ht (valuation_apply_x O a)}.encard ≤ G^[6] g := by
  classical
  obtain ⟨A, B, hB0, normalized_cross_term, h_l1_norm_height, h_remaining_5, h_m_bound, hrep⟩ := ha
  have hH : 0 ≤ H := (coeff_height_le_bound P 0 0).1.trans h_height_bound_15
  obtain ⟨hfin, hrank⟩ := entropy_axioms_full.finite_2 hM
  have hng : finrank F⟮t⟯ K ≤ g := hrank ▸ hP.1
  have pred_trace := hM.transcendental
  have hBt : aeval t B ≠ 0 := fun h => pred_trace ⟨B, hB0, h⟩
  have hCB : eval_poly_in_poly t y (C B) = aeval t B := by simp [eval_poly_in_poly]
  have eventually_nhdd : aeval t B * a = eval_poly_in_poly t y A := hrep
  have h_poly_coeff_nonneg : eval_poly_in_poly t y A ≠ 0 := by rw [← eventually_nhdd]; exact mul_ne_zero hBt ha0
  obtain ⟨V, R, r_nonneg, h_has_fderiv, is_valuation_ring_2⟩ := bezout_identity_bounded_degree hM hP normalized_cross_term h_poly_coeff_nonneg
  have cone_element_from_finset : eval_poly_in_poly t y (C R) = aeval t R := by simp [eval_poly_in_poly]
  have hP0 : P ≠ 0 := by
    intro h
    have := hM.natDegree_pos
    simp [h] at this
  have lead_coeff_ne_zero : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP0
  have h_leading_coeff_deg : P.leadingCoeff.natDegree ≤ g := hP.2 _
  have hA : poly_height_bound_heights_valuations_kahler_2 A g H := ⟨normalized_cross_term, h_remaining_5⟩
  have hBs : poly_height_bound_heights_valuations_kahler_2 (C B) g H := coeff_bound_implies_height_bound_valuation_ring_transcendental_bounds h_l1_norm_height h_m_bound hH
  have h_iterate_ge_two := cubic_lower_bound_iterated_growth hG g
  have hsub : {O : upper_range_set F K | valuation_apply_x O a = 0 ∨
      G^[6] g * (1 + H + ht (valuation_apply_x O t) + ht (valuation_apply_x O y)) < ht (valuation_apply_x O a)} ⊆
      ({O | t ∉ O.1} ∪ {O | P.leadingCoeff.eval (valuation_apply_x O t) = 0}) ∪
      ({O | B.eval (valuation_apply_x O t) = 0} ∪ {O | R.eval (valuation_apply_x O t) = 0}) := by
    intro O hO
    by_cases t_in_o : t ∈ O.1
    swap
    · exact Or.inl (Or.inl t_in_o)
    by_cases hlc : P.leadingCoeff.eval (valuation_apply_x O t) = 0
    · exact Or.inl (Or.inr hlc)
    by_cases h_special_eigvec : B.eval (valuation_apply_x O t) = 0
    · exact Or.inr (Or.inl h_special_eigvec)
    by_cases mul_inv_cancel_3 : R.eval (valuation_apply_x O t) = 0
    · exact Or.inr (Or.inr mul_inv_cancel_3)
    exfalso
    have h_key_input := root_in_open_set_if_leading_coeff_nonzero hV hM t_in_o hlc
    obtain ⟨a_in_o, hAv⟩ := iterated_eval_in_valuation_ring hV t_in_o h_key_input A
    obtain ⟨h_subset_4, eval_result_3⟩ := iterated_eval_in_valuation_ring hV t_in_o h_key_input (C B)
    obtain ⟨h_subring_refinement, -⟩ := iterated_eval_in_valuation_ring hV t_in_o h_key_input V
    obtain ⟨-, h_eval_result⟩ := iterated_eval_in_valuation_ring hV t_in_o h_key_input (C R)
    rw [hCB, evalEval_C] at eval_result_3
    rw [hCB] at h_subset_4
    rw [cone_element_from_finset, evalEval_C] at h_eval_result
    have eval_nonzero_5 : A.evalEval (valuation_apply_x O t) (valuation_apply_x O y) ≠ 0 := by
      intro h0
      apply mul_inv_cancel_3
      rw [← h_eval_result, ← is_valuation_ring_2, valuation_map_multiplicative hV h_subring_refinement a_in_o, hAv, h0, mul_zero]
    obtain ⟨h_inverse_exists, h_inverse_nonzero⟩ := inverse_in_valuation_ring_nonzero hV h_subset_4 (by rw [eval_result_3]; exact h_special_eigvec)
    have h_a_eq_theta_plus_one : a = (aeval t B)⁻¹ * eval_poly_in_poly t y A := by
      rw [← eventually_nhdd, ← mul_assoc, inv_mul_cancel₀ hBt, one_mul]
    have hva : valuation_apply_x O a = (B.eval (valuation_apply_x O t))⁻¹ * A.evalEval (valuation_apply_x O t) (valuation_apply_x O y) := by
      rw [h_a_eq_theta_plus_one, valuation_map_multiplicative hV h_inverse_exists a_in_o, h_inverse_nonzero, eval_result_3, hAv]
    rcases hO with h0 | hhi
    · rw [hva] at h0
      exact mul_ne_zero (inv_ne_zero h_special_eigvec) eval_nonzero_5 h0
    · rw [hva] at hhi
      have hx := ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O t)
      have hz := ht_nonneg_heights_valuations_kahler_3 (valuation_apply_x O y)
      have e1 := ht_mul_le_add_integral_point_heights (B.eval (valuation_apply_x O t))⁻¹ (A.evalEval (valuation_apply_x O t) (valuation_apply_x O y))
      rw [height_inv_eq_height_valuation_derivations_3] at e1
      have e2 := eval_eval_height_bound hBs (valuation_apply_x O t) (valuation_apply_x O y)
      rw [evalEval_C] at e2
      have eval_rename_sum_inr_eq_aeval_map := eval_eval_height_bound hA (valuation_apply_x O t) (valuation_apply_x O y)
      have nonvanishing_log_representation : Real.log (g + 1) ≤ g := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < g + 1 by positivity)
        linarith
      set c : ℝ := ((G^[6] g : ℕ) : ℝ) with hc
      have h_cubic_bound_3 : (8 * (g + 1) ^ 3 : ℝ) ≤ c := by rw [hc]; exact_mod_cast h_iterate_ge_two
      have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      have ceiling_quotient_formula : (4 * g : ℝ) ≤ c := by nlinarith
      have degree_formula_local_embedding_approximation : (2 * (g + 1) ^ 2 : ℝ) ≤ c := by nlinarith
      have unit_shift_lemma : (2 * (g + 1) ^ 2 * g : ℝ) ≤ c := by nlinarith
      have double_poly_map := mul_le_mul_of_nonneg_right degree_formula_local_embedding_approximation hH
      have implication_chain_3 := mul_le_mul_of_nonneg_right unit_shift_lemma hx
      have galois_division_valuation := mul_le_mul_of_nonneg_right unit_shift_lemma hz
      nlinarith
  have h1 := encard_poles_of_transcendental_bound hV pred_trace hfin
  have h2 := encard_zeros_of_eval_bound hV pred_trace hfin lead_coeff_ne_zero
  have h3 := encard_zeros_of_eval_bound hV pred_trace hfin hB0
  have h4 := encard_zeros_of_eval_bound hV pred_trace hfin r_nonneg
  refine (Set.encard_le_encard hsub).trans ((Set.encard_union_le _ _).trans
    ((add_le_add ((Set.encard_union_le _ _).trans (add_le_add h1 h2))
      ((Set.encard_union_le _ _).trans (add_le_add h3 h4))).trans ?_))
  norm_cast
  set n := finrank F⟮t⟯ K
  have f2 : P.leadingCoeff.natDegree * (2 * n) ≤ g * (2 * g) := Nat.mul_le_mul h_leading_coeff_deg (by omega)
  have parametric_hypotheses_imply_cardinality_bound : B.natDegree * (2 * n) ≤ g * (2 * g) := Nat.mul_le_mul h_l1_norm_height (by omega)
  have pair_four_eq_and : R.natDegree * (2 * n) ≤ 2 * g * g * (2 * g) := Nat.mul_le_mul h_has_fderiv (by omega)
  have pair_five_eq_ex : 2 * g + g * (2 * g) + (g * (2 * g) + 2 * g * g * (2 * g)) ≤ 8 * (g + 1) ^ 3 := by
    nlinarith [sq_nonneg g]
  omega

end valuation_height_bounds_4.heights_valuations_kahler.valuation_ring_transcendental_bounds
