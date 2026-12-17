module
public import Proofs.adjoin_integral_degree
public import Proofs.valuation_norm_multiplicative

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [transcendental_extension_class_valuation_derivation_degree k L]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k L] in
private theorem aeval_aeval_composition_linear_recurrence_and_polynomial_bounds_3 (x : L) (c : k[X]) (p : k[X][Y]) :
    aevalAeval x (aeval x c) p = aeval x (p.eval c) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add, map_add, hp, hq]
  | monomial n q => simp [← C_mul_X_pow_eq_monomial]

private theorem val_less_than_exp_neg_one {v : ℤᵐ⁰} (h1 : v < 1) (h2 : v ≠ WithZero.exp (-1)) :
    v < WithZero.exp (-1) := by
  rcases eq_or_ne v 0 with rfl | h0
  · exact zero_lt_iff.2 WithZero.exp_ne_zero
  rw [← WithZero.exp_log h0] at h1 h2 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  rw [WithZero.exp_lt_exp]
  have : WithZero.log v ≠ -1 := fun e => h2 (by rw [e])
  omega

private theorem mul_exp_neg_one_lt_exp_neg_one {v : ℤᵐ⁰} (h1 : v < 1) : v * WithZero.exp (-1) < WithZero.exp (-1) := by
  rcases eq_or_ne v 0 with rfl | h0
  · simp
  rw [← WithZero.exp_log h0] at h1 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  rw [← WithZero.exp_add, WithZero.exp_lt_exp]
  omega

theorem transcendental_pair_structure.separated_points_implies_relation {x y : L} {G : k[X][Y]} (h : transcendental_pair_structure x y G)
    (P : place_type_measure_minkowski_constructions k L) {a b : k} (hx : P.valuation_log_val (x - algebraMap k L a) = 1)
    (hy : P.1 (y - algebraMap k L b) < 1)
    (hsep : ∀ Q : place_type_measure_minkowski_constructions k L, Q.1 (x - algebraMap k L a) < 1 → Q.1 (y - algebraMap k L b) < 1 → Q = P) :
    valuation_derivative_bound_linear_recurrence_and_polynomial_bounds x y G P := by
  have hx0 : x - algebraMap k L a ≠ 0 := fun e => by simp [e, place_type_measure_minkowski_constructions.valuation_log_val] at hx
  have hxv : P.1 (x - algebraMap k L a) = WithZero.exp (-1) := by rw [P.v_as_polynomial_in_V hx0, hx]
  have h_lt_one : P.1 (x - algebraMap k L a) < 1 := by
    rw [hxv, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have valuation_ring_hom_prop_2 : P.1 x ≤ 1 := valuation_element_bound P h_lt_one
  refine ⟨valuation_ring_hom_prop_2, (valuation_le_one_on_aevalAeval P valuation_ring_hom_prop_2 (valuation_element_bound P hy) _).eq_of_not_lt fun hlt => ?_⟩
  have hconst : ∀ {z : L} {c : k}, P.1 z < 1 → P.1 (z - algebraMap k L c) < 1 → c = 0 :=
    fun {z c} hz coeff_complex_height_bound => by
      by_contra hc
      have := P.1.map_sub_lt hz coeff_complex_height_bound
      rw [sub_sub_cancel, P.2.2 c hc] at this
      exact lt_irrefl _ this
  obtain ⟨la, hla⟩ : ∃ la : k, P.1 (y - (algebraMap k L b + algebraMap k L la *
      (x - algebraMap k L a))) = WithZero.exp (-1) := by
    by_cases h1 : P.1 (y - algebraMap k L b) = WithZero.exp (-1)
    · exact ⟨0, by simpa using h1⟩
    · refine ⟨1, ?_⟩
      rw [map_one, one_mul, ← sub_sub,
        Valuation.map_sub_eq_of_lt_right _ (hxv ▸ val_less_than_exp_neg_one hy h1), hxv]
  set c : k[X] := C b + C la * (X - C a) with hc
  have hcx : aeval x c = algebraMap k L b + algebraMap k L la * (x - algebraMap k L a) := by
    simp [hc]
  rw [← hcx] at hla
  set u := y - aeval x c with hu
  have add_order_eq_n : P.valuation_log_val u = 1 := by simp [place_type_measure_minkowski_constructions.valuation_log_val, hla]
  have hcb : P.1 (aeval x c - algebraMap k L b) < 1 := by
    rw [hcx, add_sub_cancel_left, map_mul]
    exact (mul_le_of_le_one_left' (valuation_unit_bound_valuation_derivation_degree P la)).trans_lt h_lt_one
  obtain ⟨r, hr⟩ := binomExpansion (G.map (C : k[X] →+* k[X][Y])) (C c) (Y - C c)
  rw [add_sub_cancel, eval_map, eval₂_C_X, derivative_map, eval_map, eval_map, eval₂_hom,
    eval₂_hom] at hr
  have e1 := congrArg (aevalAeval x y) hr
  simp only [map_add, map_mul, map_sub, map_pow, aevalAeval_C, aevalAeval_Y, h.aeval_eq_zero] at e1
  rw [← hu] at e1
  have hg' : P.1 (aeval x ((derivative G).eval c)) < 1 := by
    have := valuation_bivariate_approx P h_lt_one hcb (derivative G)
    have h0 := hconst hlt (valuation_bivariate_approx P h_lt_one hy (derivative G))
    rwa [h0, aeval_aeval_composition_linear_recurrence_and_polynomial_bounds_3, map_zero, sub_zero] at this
  have h_j_bound_2 : P.1 (aeval x (G.eval c)) < WithZero.exp (-1) := by
    have : aeval x (G.eval c) = -(aeval x ((derivative G).eval c) * u + aevalAeval x y r * u ^ 2) := by
      linear_combination -e1
    rw [this, Valuation.map_neg]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, hla]
      exact mul_exp_neg_one_lt_exp_neg_one hg'
    · rw [map_mul, map_pow, hla]
      refine (mul_le_of_le_one_left' (valuation_le_one_on_aevalAeval P valuation_ring_hom_prop_2 (valuation_element_bound P hy) r)).trans_lt ?_
      rw [← WithZero.exp_nsmul, WithZero.exp_lt_exp]; norm_num
  have hK : k⟮x⟯ ≠ ⊥ := fun e =>
    (transcendental_iff_not_in_range.1 h.transcendental) (IntermediateField.mem_bot.1 (adjoin_simple_eq_bot_iff.1 e))
  have : transcendental_extension_class_valuation_derivation_degree k k⟮x⟯ := transcendental_extension_class_valuation_derivation_degree.sub_2 _ hK
  have := h.finite_dimensional_extension_adjoin_eval_coefficients
  let m : field_extension_with_base_equiv k k⟮x⟯ k L := field_extension_with_base_equiv.linear_2 k⟮x⟯.val
  have hxm : m.φ (AdjoinSimple.gen k x - algebraMap k _ a) = x - algebraMap k L a := by
    simp [m, field_extension_with_base_equiv.linear_2]
  have hQ : ∀ Q : place_type_measure_minkowski_constructions k L, m.project_x Q = m.project_x P → Q ≠ P → Q.valuation_log_val u = 0 := fun Q hQP kernel_nonzero => by
    have hQx : Q.1 (x - algebraMap k L a) < 1 := by
      rw [← hxm, valuation_lt_one_iff_pullback_lt_one, hQP, ← valuation_lt_one_iff_pullback_lt_one, hxm]; exact h_lt_one
    have q_in_witt_ideal : Q.1 y ≤ 1 := valuation_y_bound_from_monic_poly Q h.monic h.aeval_eq_zero (valuation_element_bound Q hQx)
    have h_eval_eq_one_2 : Q.1 (y - algebraMap k L b) = 1 :=
      (Q.1.map_sub_le q_in_witt_ideal (valuation_unit_bound_valuation_derivation_degree Q b)).antisymm (not_lt.1 fun hl => kernel_nonzero (hsep Q hQx hl))
    have h_eval_lt_one_2 : Q.1 (aeval x c - algebraMap k L b) < 1 := by
      rw [hcx, add_sub_cancel_left, map_mul]
      exact (mul_le_of_le_one_left' (valuation_unit_bound_valuation_derivation_degree Q la)).trans_lt hQx
    have : Q.1 u = 1 := by
      rw [hu, show y - aeval x c = (y - algebraMap k L b) - (aeval x c - algebraMap k L b) by ring,
        Valuation.map_sub_eq_of_lt_left _ (by rw [h_eval_eq_one_2]; exact h_eval_lt_one_2), h_eval_eq_one_2]
    simp [place_type_measure_minkowski_constructions.valuation_log_val, this]
  have hsum := norm_as_sum_over_fibers m (m.project_x P) u
  rw [Finset.sum_eq_single P (fun Q h_witness_exists_3 kernel_nonzero => hQ Q ((m.mmap_fiber_finite _).mem_toFinset.1 h_witness_exists_3) kernel_nonzero)
    (fun hP => absurd ((m.mmap_fiber_finite _).mem_toFinset.2 rfl) hP), add_order_eq_n] at hsum
  have he : m.e P = 1 := by
    have := m.valuation_of_map_formula P (AdjoinSimple.gen k x - algebraMap k _ a)
    rw [hxm, hx] at this
    exact Int.eq_one_of_mul_eq_one_right (m.e_positive P).le this.symm
  have hnm : P.valuation_log_val (m.φ (m.index_shift_fn u)) = 1 := by rw [m.valuation_of_map_formula, he, hsum, one_mul]
  have hiu : IsIntegral k⟮x⟯ u := Algebra.IsIntegral.isIntegral u
  have hu' : u = y - algebraMap k⟮x⟯ L (aeval (AdjoinSimple.gen k x) c) := by
    rw [hu, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have complex_sign_to_zmod2 : m.φ (m.index_shift_fn u) = ((-1) ^ (minpoly k⟮x⟯ u).natDegree * aeval x (G.eval c)) ^
      finrank k⟮x⟯⟮u⟯ L := by
    have h_deg : algebraMap k⟮x⟯ L ((minpoly k⟮x⟯ u).coeff 0) = aeval x (G.eval c) := by
      rw [hu', minpoly.sub_algebraMap, coeff_zero_eq_eval_zero, eval_comp, h.power_basis_setup_minpoly_eq]
      simp only [eval_add, eval_X, eval_C, zero_add]
      rw [← coe_aeval_eq_eval, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply,
        AdjoinSimple.algebraMap_gen, aeval_aeval_map_compat, aeval_aeval_composition_linear_recurrence_and_polynomial_bounds_3]
    change algebraMap k⟮x⟯ L (Algebra.norm k⟮x⟯ u) = _
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hiu,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen, minpoly_gen,
      adjoin.powerBasis_dim, map_pow, map_mul, map_pow, map_neg, map_one, h_deg]
  have kernel_nonzero : m.φ (m.index_shift_fn u) ≠ 0 := fun e => by simp [e, place_type_measure_minkowski_constructions.valuation_log_val] at hnm
  have h1 := P.v_as_polynomial_in_V kernel_nonzero
  rw [hnm, complex_sign_to_zmod2, map_pow, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul] at h1
  rcases Nat.eq_zero_or_pos (finrank k⟮x⟯⟮u⟯ L) with h0 | h0
  · rw [h0, pow_zero] at h1
    simpa using congrArg WithZero.log h1
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt h0
    have hv1 : P.1 (aeval x (G.eval c)) ≤ 1 := h_j_bound_2.le.trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num)
    rw [hn, zero_add, pow_succ] at h1
    exact lt_irrefl _ (h1 ▸ (mul_le_of_le_one_left' (pow_le_one' hv1 n)).trans_lt h_j_bound_2)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
