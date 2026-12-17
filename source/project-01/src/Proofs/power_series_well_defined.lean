import Proofs.canonical_commutation_relations

set_option autoImplicit false
open scoped InnerProductSpace

namespace derivation_frame_existence.spectral_sl2_analytic

theorem system_power_series : witt_vector_bounded_forms := by
  intro S _ _ h h₁ P P' x x' A A' δ N β hβ
  have K := N.kahler
  have T := N.shift
  have ap : ∀ {X Y : Module.End ℂ S}, X * Y = 0 → ∀ u, X (Y u) = 0 := fun e u => LinearMap.congr_fun e u
  have cm : ∀ {X Y : Module.End ℂ S}, Commute X Y → ∀ u, X (Y u) = Y (X u) := fun e u => LinearMap.congr_fun e.eq u
  have and_of_pred : ∀ {X Y : Module.End ℂ S}, X * Y + Y * X = 0 → ∀ u, Y (X u) = -X (Y u) := fun e u =>
    eq_neg_of_add_eq_zero_right (LinearMap.congr_fun e u)
  have c0 : ∀ {X Y : Module.End ℂ S}, X * X = 0 → Commute X (X * Y + Y * X) := fun {X Y} e => by
    change X * _ = _ * X
    rw [mul_add, add_mul, ← mul_assoc, e, mul_assoc Y, e, zero_mul, mul_zero, zero_add, add_zero, mul_assoc]
  have mv_polynomial_C_valid := h.comm P (K.real_laplacian_complex ▸ c0 K.nilpotency)
  have h_comm_result := h.comm P' (K.real_laplacian_complex ▸ add_comm (P' * P) (P * P') ▸ c0 K.nilpotent_sq)
  have continuous_sum_fderiv_complex_part_sq := h.comm h.D (c0 h.sq)
  have sp : ∀ u, h.H u + (h.D (h.D' (h.G u)) + h.D' (h.D (h.G u))) = u := fun u => LinearMap.congr_fun h.split u
  have lp : ∀ u, P (P' u) + P' (P u) = h.D (h.D' u) + h.D' (h.D u) := fun u => LinearMap.congr_fun K.real_laplacian_complex u
  have height_realization_at_t : ∀ u, P (h.H u) = 0 ∧ P' (h.H u) = 0 := fun u => by
    have e := congrArg (fun v => RCLike.re ⟪h.H u, v⟫_ℂ) (lp (h.H u))
    simp only [ap h.d_h_eq_zero, ap h.h_d_prime_h_eq_zero, map_zero, add_zero, inner_zero_right, inner_add_right, ← K.h_weight_split (h.H u),
      ← K.h_weight_split.symm (h.H u), map_add, inner_self_eq_norm_sq] at e
    exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖P (h.H u)‖, sq_nonneg ‖P' (h.H u)‖])),
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by nlinarith [sq_nonneg ‖P (h.H u)‖, sq_nonneg ‖P' (h.H u)‖]))⟩
  have HP : ∀ u, h.H (P u) = 0 := fun u => (cm mv_polynomial_C_valid.1 u).symm.trans (height_realization_at_t u).1
  have eA : ∀ u, A u = P (x u) - x (P u) := fun u => LinearMap.congr_fun T.linear_expansion_of_A u
  have box_power : h.D β = 0 := hβ ▸ ap h.d_h_eq_zero β
  have box_scalar_multiple : h.D' β = 0 := hβ ▸ ap h.h_d_prime_h_eq_zero β
  have card_le_two_pow_threshold : P β = 0 := hβ ▸ (height_realization_at_t β).1
  have complex_expression_le_bound : P' β = 0 := hβ ▸ (height_realization_at_t β).2
  have st : ∀ u, P u = 0 → A (h.D u) = 0 → h.D (h.D' (h.G (A u))) = A u ∧ P (h.D' (h.G (A u))) = 0 := fun u p a => by
    have e : A u = P (x u) := by rw [eA, p, map_zero, sub_zero]
    have d : h.D (A u) = 0 := by
      rw [eA, and_of_pred K.mv_poly_with_list_vars_type, p, map_zero, neg_zero, map_zero, sub_zero, ← cm T.formal_derivative_coefficientwise, and_of_pred K.mv_poly_with_list_vars_type, neg_eq_zero, ← e] at a
      exact a
    have s := sp (A u)
    rw [cm continuous_sum_fderiv_complex_part_sq.2, d, map_zero, map_zero, add_zero, (congrArg h.H e).trans (HP _), zero_add] at s
    refine ⟨s, ?_⟩
    rw [and_of_pred K.anticommutation_eq, cm mv_polynomial_C_valid.2, e, ap K.nilpotency, map_zero, map_zero, neg_zero]
  have t1 : ∀ k, h.term A (k + 1) β = -h.D' (h.G (A (h.term A k β))) := fun k => by
    rw [cone_polynomial_data.term, pow_succ']
    rfl
  have term_inv : ∀ k, P (h.term A k β) = 0 ∧ A (h.D (h.term A k β)) = 0 := fun k => by
    induction k with
    | zero => exact ⟨card_le_two_pow_threshold, (congrArg A box_power).trans (map_zero A)⟩
    | succ k ih =>
      obtain ⟨a, b⟩ := st _ ih.1 ih.2
      rw [t1, map_neg, map_neg, map_neg, a, b, ap T.h_a_sq_zero, neg_zero]
      exact ⟨rfl, rfl⟩
  have r1 : ∀ k, h.D (h.term A (k + 1) β) = -A (h.term A k β) := fun k => by rw [t1, map_neg, (st _ (term_inv k).1 (term_inv k).2).1]
  have r2 : ∀ k, h.D' (h.term A (k + 1) β) = 0 := fun k => by rw [t1, map_neg, ap h.sq', neg_zero]
  have real_inequality_convexity : ∀ k, h.H (h.term A (k + 1) β) = 0 := fun k => by rw [t1, map_neg, ap h.h_d_prime_zero, neg_zero]
  refine ⟨fun k => ⟨r1 k, ?_, real_inequality_convexity k, ?_⟩, ?_⟩
  · cases k with
    | zero => exact box_scalar_multiple
    | succ k => exact r2 k
  · induction k with
    | zero =>
      change inv_fun_decode h.D h.D' β ≤ _
      simp [inv_fun_decode, box_power, box_scalar_multiple]
    | succ k ih =>
      have g := h.distance_p1X_2L (h.term A (k + 1) β)
      have b := N.bound (h.term A k β)
      have m := mul_le_mul_of_nonneg_left ih N.nonneg
      rw [r1, r2, real_inequality_convexity, sub_zero, norm_neg, norm_zero] at g
      rw [inv_fun_decode, r1, r2, norm_neg, norm_zero, pow_succ']
      linarith
  obtain ⟨y, hy⟩ : ∃ y, y = x β - h.H (x β) := ⟨_, rfl⟩
  have parameter_y_at_least_one : h.H y = 0 := by
    have := congrArg h.H (sp (x β))
    rw [map_add, map_add, ap h.HD, ap h.h_d_prime_zero, add_zero, add_zero] at this
    rw [hy, map_sub, this, sub_self]
  have y2 : P' y = 0 := by rw [hy, map_sub, cm T.ten_var_poly, complex_expression_le_bound, map_zero, (height_realization_at_t _).2, sub_zero]
  have h_zero_set_cover : A β = P y := by rw [hy, map_sub, eA, card_le_two_pow_threshold, map_zero, (height_realization_at_t _).1]
  have def_delta_weighted_term := sp y
  rw [parameter_y_at_least_one, zero_add, ← lp, cm h_comm_result.2, y2, map_zero, map_zero, zero_add] at def_delta_weighted_term
  have s := (st β card_le_two_pow_threshold ((congrArg A box_power).trans (map_zero A))).1
  have n : ⟪h.D' (h.G (A β)), h.D' (h.G (A β))⟫_ℂ = ⟪y, y⟫_ℂ := by
    rw [h.adj.symm, s, h_zero_set_cover, ← cm mv_polynomial_C_valid.2, ← K.h_weight_split.symm, def_delta_weighted_term]
  have n' := congrArg RCLike.re n
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at n'
  have o := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ) y (h.H (x β)) (by
    rw [← h.weight_split_5, parameter_y_at_least_one, inner_zero_left])
  rw [show y + h.H (x β) = x β by rw [hy, sub_add_cancel]] at o
  have t : h.term A 1 β = -h.D' (h.G (A β)) := t1 0
  rw [t, norm_neg, n']
  linarith

end derivation_frame_existence.spectral_sl2_analytic
