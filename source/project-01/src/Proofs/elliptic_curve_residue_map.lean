import Mathlib
import Proofs.weierstrass_localization
import Proofs.elliptic_curve_torsion_frame
import Proofs.formally_etale_derivations
import Proofs.elliptic_curve_derivations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.L.derivation_elliptic_curve_properties

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem ring_hom_preserves_inverse_derivation_elliptic_curve_properties {E B : Type} [Field E] [CommRing B] (α : B →+* E) (u : B) (hu : IsUnit u) :
    α (Ring.inverse u) = (α u)⁻¹ := by
  have h := congrArg α (Ring.mul_inverse_cancel u hu)
  rw [map_mul, map_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem point_some_eq_of_eq {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    {h : W.Nonsingular a b} {h' : W.Nonsingular c d} (e1 : a = c) (e2 : b = d) :
    Point.some a b h = Point.some c d h' := by
  subst e1; subst e2; rfl

theorem point_some_transport_nonsingular {E : Type} [Field E] {W : WeierstrassCurve.Affine E} {a b c d : E}
    (h' : W.Nonsingular c d) (e1 : a = c) (e2 : b = d) :
    ∃ hi : W.Nonsingular a b, Point.some a b hi = Point.some c d h' := by
  subst e1; subst e2; exact ⟨h', rfl⟩

theorem valuation_mul_eq_one_iff_derivation_elliptic_curve_properties {L : Type} [Field L] (O : ValuationSubring L) (a b : L)
    (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) (h : O.valuation (a * b) = 1) :
    O.valuation a = 1 ∧ O.valuation b = 1 := by
  rw [map_mul] at h
  have h1 : O.valuation a * O.valuation b ≤ O.valuation a * 1 := mul_le_mul' (le_refl _) hb
  have h2 : O.valuation a * O.valuation b ≤ 1 * O.valuation b := mul_le_mul' ha (le_refl _)
  rw [h, mul_one] at h1
  rw [h, one_mul] at h2
  exact ⟨le_antisymm ha h1, le_antisymm hb h2⟩

section section_name_37

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 parameter_y_at_least_one : L) (hx : x1 ∈ O) (hy : parameter_y_at_least_one ∈ O)

def residue_field_ring_hom_composition : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy →+* L := (algebraMap O L).comp (lift_to_O O x1 parameter_y_at_least_one hx hy)

theorem reduction_commutes_with_algebra_map_on_polynomials (p : MvPolynomial (Fin 2) O) :
    lift_to_O O x1 parameter_y_at_least_one hx hy (algebraMap _ (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) p) = definable_eval_complex O x1 parameter_y_at_least_one hx hy p := by
  unfold lift_to_O; exact IsLocalization.lift_eq _ _

theorem residue_map_sends_x1_to_x1 : residue_field_ring_hom_composition O x1 parameter_y_at_least_one hx hy (x_coord O x1 parameter_y_at_least_one hx hy) = x1 := by
  simp [residue_field_ring_hom_composition, x_coord, reduction_commutes_with_algebra_map_on_polynomials, definable_eval_complex]

theorem residue_map_sends_y1_to_y1 : residue_field_ring_hom_composition O x1 parameter_y_at_least_one hx hy (y_coord O x1 parameter_y_at_least_one hx hy) = parameter_y_at_least_one := by
  simp [residue_field_ring_hom_composition, y_coord, reduction_commutes_with_algebra_map_on_polynomials, definable_eval_complex]

theorem unit_of_reduction_is_unit (a : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (h : IsUnit (lift_to_O O x1 parameter_y_at_least_one hx hy a)) : IsUnit a := by
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (prime_ideal O x1 parameter_y_at_least_one hx hy).primeCompl a
  have hspec := IsLocalization.mk'_spec (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) p s
  have hs : IsUnit (definable_eval_complex O x1 parameter_y_at_least_one hx hy s) :=
    (IsLocalRing.residue_ne_zero_iff_isUnit _).1 fun h0 => s.2 (RingHom.mem_ker.2 h0)
  have hp : IsUnit (definable_eval_complex O x1 parameter_y_at_least_one hx hy p) := by
    have := congrArg (lift_to_O O x1 parameter_y_at_least_one hx hy) hspec
    rw [map_mul, reduction_commutes_with_algebra_map_on_polynomials, reduction_commutes_with_algebra_map_on_polynomials] at this
    rw [← this]; exact h.mul hs
  have hpc : p ∈ (prime_ideal O x1 parameter_y_at_least_one hx hy).primeCompl := fun hm => by
    have h0 := RingHom.mem_ker.1 (show p ∈ RingHom.ker _ from hm)
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hp h0
  exact (IsLocalization.AtPrime.isUnit_mk'_iff (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (prime_ideal O x1 parameter_y_at_least_one hx hy) p s).2 hpc

theorem valuation_one_implies_unit_derivation_elliptic_curve_properties (a : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (h : O.valuation (residue_field_ring_hom_composition O x1 parameter_y_at_least_one hx hy a) = 1) : IsUnit a :=
  unit_of_reduction_is_unit O x1 parameter_y_at_least_one hx hy a ((ValuationSubring.valuation_eq_one_iff O _).2 h)

theorem curve_equation_from_unit_condition (hw : IsUnit (x_coord O x1 parameter_y_at_least_one hx hy * (x_coord O x1 parameter_y_at_least_one hx hy - 1))) :
    y_coord O x1 parameter_y_at_least_one hx hy ^ 2 = x_coord O x1 parameter_y_at_least_one hx hy ^ 3 - (1 + lambda_slope O x1 parameter_y_at_least_one hx hy) * x_coord O x1 parameter_y_at_least_one hx hy ^ 2 +
      lambda_slope O x1 parameter_y_at_least_one hx hy * x_coord O x1 parameter_y_at_least_one hx hy := by
  have h := Ring.mul_inverse_cancel _ hw
  unfold lambda_slope
  linear_combination (-(y_coord O x1 parameter_y_at_least_one hx hy ^ 2)) * h

theorem derivative_eval_quadratic_formula (u : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) :
    derivative_eval_2 O x1 parameter_y_at_least_one hx hy u = 3 * u ^ 2 - 2 * (1 + lambda_slope O x1 parameter_y_at_least_one hx hy) * u + lambda_slope O x1 parameter_y_at_least_one hx hy := by
  simp [derivative_eval_2, rel_n_e_definable]; ring

theorem nonsingular_point_from_ring_hom {E : Type} [Field E] (α : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy →+* E) (l' : E)
    (hl : α (lambda_slope O x1 parameter_y_at_least_one hx hy) = l') (h_two_y_is_unit : IsUnit (2 * y_coord O x1 parameter_y_at_least_one hx hy))
    (hw : IsUnit (x_coord O x1 parameter_y_at_least_one hx hy * (x_coord O x1 parameter_y_at_least_one hx hy - 1))) :
    (augmented_label l').toAffine.Nonsingular (α (x_coord O x1 parameter_y_at_least_one hx hy)) (α (y_coord O x1 parameter_y_at_least_one hx hy)) := by
  rw [nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · rw [equation_iff]
    have := congrArg α (curve_equation_from_unit_condition O x1 parameter_y_at_least_one hx hy hw)
    simp only [map_add, map_sub, map_mul, map_pow, map_one, hl] at this
    simp only [augmented_label, a_le_t_minus_invR_times_J_t_eq_one]
    linear_combination this
  · have := (h_two_y_is_unit.map α).ne_zero
    rw [map_mul, map_ofNat] at this
    simpa [augmented_label] using this

theorem recursive_nonsingular_scalar_multiple {E : Type} [Field E] [DecidableEq E] (α : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy →+* E) (l' : E)
    (hl : α (lambda_slope O x1 parameter_y_at_least_one hx hy) = l') (h_two_y_is_unit : IsUnit (2 * y_coord O x1 parameter_y_at_least_one hx hy))
    (h1 : (augmented_label l').toAffine.Nonsingular (α (x_coord O x1 parameter_y_at_least_one hx hy)) (α (y_coord O x1 parameter_y_at_least_one hx hy))) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((point_recursion O x1 parameter_y_at_least_one hx hy j).1 - x_coord O x1 parameter_y_at_least_one hx hy)) →
      ∃ hi : (augmented_label l').toAffine.Nonsingular (α (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1)
          (α (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).2),
        Point.some _ _ hi = (n + 2) • Point.some _ _ h1 := by
  have hay : α (y_coord O x1 parameter_y_at_least_one hx hy) ≠ (augmented_label l').toAffine.negY (α (x_coord O x1 parameter_y_at_least_one hx hy)) (α (y_coord O x1 parameter_y_at_least_one hx hy)) := by
    have h0 := (h_two_y_is_unit.map α).ne_zero
    rw [map_mul, map_ofNat] at h0
    simp only [negY, augmented_label]
    intro h; apply h0; linear_combination h
  intro n
  induction n with
  | zero =>
    intro _
    show ∃ hi : (augmented_label l').toAffine.Nonsingular (α (point_recursion O x1 parameter_y_at_least_one hx hy 2).1) (α (point_recursion O x1 parameter_y_at_least_one hx hy 2).2),
        Point.some _ _ hi = 2 • Point.some _ _ h1
    rw [two_nsmul, Point.add_self_of_Y_ne hay]
    have group_action_jet_smoothness := slope_of_Y_ne (W := (augmented_label l').toAffine) rfl hay
    apply point_some_transport_nonsingular
    · show α ((weierstrass_curve_from_parameter (lambda_slope O x1 parameter_y_at_least_one hx hy)).toAffine.addX (x_coord O x1 parameter_y_at_least_one hx hy) (x_coord O x1 parameter_y_at_least_one hx hy)
        (derivative_eval_2 O x1 parameter_y_at_least_one hx hy (x_coord O x1 parameter_y_at_least_one hx hy) * Ring.inverse (2 * y_coord O x1 parameter_y_at_least_one hx hy))) = _
      rw [group_action_jet_smoothness, derivative_eval_quadratic_formula]
      simp only [addX, negY, weierstrass_curve_from_parameter, augmented_label, a_le_t_minus_invR_times_J_t_eq_one, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_ofNat, map_zero, ring_hom_preserves_inverse_derivation_elliptic_curve_properties α _ h_two_y_is_unit, hl]
      ring
    · show α ((weierstrass_curve_from_parameter (lambda_slope O x1 parameter_y_at_least_one hx hy)).toAffine.addY (x_coord O x1 parameter_y_at_least_one hx hy) (x_coord O x1 parameter_y_at_least_one hx hy)
        (y_coord O x1 parameter_y_at_least_one hx hy)
        (derivative_eval_2 O x1 parameter_y_at_least_one hx hy (x_coord O x1 parameter_y_at_least_one hx hy) * Ring.inverse (2 * y_coord O x1 parameter_y_at_least_one hx hy))) = _
      rw [group_action_jet_smoothness, derivative_eval_quadratic_formula]
      simp only [addY, negAddY, addX, negY, weierstrass_curve_from_parameter, augmented_label, a_le_t_minus_invR_times_J_t_eq_one, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_ofNat, map_zero, ring_hom_preserves_inverse_derivation_elliptic_curve_properties α _ h_two_y_is_unit, hl]
      ring
  | succ n ih =>
    intro hu
    obtain ⟨hi, hP⟩ := ih (fun j hj hjn => hu j hj (by omega))
    show ∃ hi : (augmented_label l').toAffine.Nonsingular (α (point_recursion O x1 parameter_y_at_least_one hx hy (n + 3)).1)
        (α (point_recursion O x1 parameter_y_at_least_one hx hy (n + 3)).2), Point.some _ _ hi = (n + 2 + 1) • Point.some _ _ h1
    have hu2 := hu (n + 2) (by omega) (by omega)
    have kernel_nonzero : α (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 ≠ α (x_coord O x1 parameter_y_at_least_one hx hy) := by
      have h0 := (hu2.map α).ne_zero
      rw [map_sub] at h0
      exact sub_ne_zero.1 h0
    rw [succ_nsmul, ← hP, Point.add_of_X_ne kernel_nonzero]
    have group_action_jet_smoothness := slope_of_X_ne (W := (augmented_label l').toAffine) (y₁ := α (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).2)
      (y₂ := α (y_coord O x1 parameter_y_at_least_one hx hy)) kernel_nonzero
    apply point_some_transport_nonsingular
    · show α ((weierstrass_curve_from_parameter (lambda_slope O x1 parameter_y_at_least_one hx hy)).toAffine.addX (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 (x_coord O x1 parameter_y_at_least_one hx hy)
        (((point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).2 - y_coord O x1 parameter_y_at_least_one hx hy) *
          Ring.inverse ((point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 - x_coord O x1 parameter_y_at_least_one hx hy))) = _
      rw [group_action_jet_smoothness]
      simp only [addX, weierstrass_curve_from_parameter, augmented_label, a_le_t_minus_invR_times_J_t_eq_one, map_add, map_sub, map_mul, map_pow, map_neg, map_one,
        map_zero, ring_hom_preserves_inverse_derivation_elliptic_curve_properties α _ hu2, hl]
      ring
    · show α ((weierstrass_curve_from_parameter (lambda_slope O x1 parameter_y_at_least_one hx hy)).toAffine.addY (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 (x_coord O x1 parameter_y_at_least_one hx hy)
        (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).2
        (((point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).2 - y_coord O x1 parameter_y_at_least_one hx hy) *
          Ring.inverse ((point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 - x_coord O x1 parameter_y_at_least_one hx hy))) = _
      rw [group_action_jet_smoothness]
      simp only [addY, negAddY, addX, negY, weierstrass_curve_from_parameter, augmented_label, a_le_t_minus_invR_times_J_t_eq_one, map_add, map_sub, map_mul, map_pow,
        map_neg, map_one, map_zero, ring_hom_preserves_inverse_derivation_elliptic_curve_properties α _ hu2, hl]
      ring

end section_name_37

end

end elliptic_torsion_conjecture.L.derivation_elliptic_curve_properties

namespace elliptic_torsion_conjecture.L.derivation_elliptic_curve_properties

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Main

variable {L : Type} [Field L]

theorem valuation_natural_number_le_one_derivation_elliptic_curve_properties (O : ValuationSubring L) (n : ℕ) : O.valuation (n : L) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff O _).2 (natCast_mem O n)

theorem valuation_two_N_eq_one_implies_factors_one (O : ValuationSubring L) (N : ℕ) (h_valuation_two_n : O.valuation (2 * (N : L)) = 1) :
    O.valuation (2 : L) = 1 ∧ O.valuation (N : L) = 1 :=
  valuation_mul_eq_one_iff_derivation_elliptic_curve_properties O 2 N (by exact_mod_cast valuation_natural_number_le_one_derivation_elliptic_curve_properties O 2) (valuation_natural_number_le_one_derivation_elliptic_curve_properties O N) h_valuation_two_n

theorem neg_point_some_eq_self {l a : L} (h : (augmented_label l).toAffine.Nonsingular a 0) :
    -Point.some a 0 h = Point.some a 0 h := by
  rw [Point.neg_some]; exact point_some_eq_of_eq rfl (by simp [negY, augmented_label])

variable [DecidableEq L]

theorem even_multiple_point_some_is_zero {l a : L} (h : (augmented_label l).toAffine.Nonsingular a 0) (n : ℕ) :
    (2 * n) • Point.some a 0 h = 0 := by
  have h2 : Point.some a 0 h + Point.some a 0 h = 0 := by
    nth_rw 2 [← neg_point_some_eq_self h]; exact add_neg_cancel _
  rw [mul_nsmul, two_nsmul, h2, smul_zero]

variable [CharZero L]

theorem coordinates_in_valuation_subring (hint : elliptic_torsion_conjecture.C.valuation_ring_torsion_bound_torsion_valuation_bounds_2) (integral_operator_analytic x1 parameter_y_at_least_one : L) (h : (augmented_label integral_operator_analytic).toAffine.Nonsingular x1 parameter_y_at_least_one) (N : ℕ)
    (O : ValuationSubring L) (hN : 5 ≤ N) (add_order_eq_n_2 : addOrderOf (Point.some x1 parameter_y_at_least_one h) = N)
    (hU : valuation_conditions_derivation_existence_localization O integral_operator_analytic N) : x1 ∈ O ∧ parameter_y_at_least_one ∈ O := by
  obtain ⟨h_valuation_two_n, -, v_eval_ratio_eq, h_last_component_6⟩ := hU
  have scalar_point_eq_zero : N • Point.some x1 parameter_y_at_least_one h = 0 := add_order_eq_n_2 ▸ addOrderOf_nsmul_eq_zero _
  have hP0 : Point.some x1 parameter_y_at_least_one h ≠ 0 := by simp
  obtain ⟨h1, h2⟩ := hint L O integral_operator_analytic N (by omega) h_valuation_two_n v_eval_ratio_eq h_last_component_6 _ scalar_point_eq_zero hP0
  exact ⟨(O.valuation_le_one_iff x1).1 h1, (O.valuation_le_one_iff parameter_y_at_least_one).1 h2⟩

theorem valuation_and_unit_conditions_for_point (h_y_le_u_sq : elliptic_torsion_conjecture.C.valuation_of_j_function_at_torsion_point_torsion_valuation_bounds_2) (hdiff : elliptic_torsion_conjecture.C.valuation_of_x_difference_at_distinct_torsion_torsion_valuation_bounds_2) (integral_operator_analytic x1 parameter_y_at_least_one : L)
    (h : (augmented_label integral_operator_analytic).toAffine.Nonsingular x1 parameter_y_at_least_one) (N : ℕ) (O : ValuationSubring L) (hN : 5 ≤ N)
    (add_order_eq_n_2 : addOrderOf (Point.some x1 parameter_y_at_least_one h) = N) (hU : valuation_conditions_derivation_existence_localization O integral_operator_analytic N) (hx : x1 ∈ O) (hy : parameter_y_at_least_one ∈ O) :
    O.valuation x1 = 1 ∧ O.valuation (x1 - 1) = 1 ∧ O.valuation parameter_y_at_least_one = 1 ∧
      IsUnit (2 * y_coord O x1 parameter_y_at_least_one hx hy) ∧ IsUnit (x_coord O x1 parameter_y_at_least_one hx hy * (x_coord O x1 parameter_y_at_least_one hx hy - 1)) ∧
      residue_field_ring_hom_composition O x1 parameter_y_at_least_one hx hy (lambda_slope O x1 parameter_y_at_least_one hx hy) = integral_operator_analytic ∧
      ∀ i : ℕ, 2 ≤ i → i ≤ N - 2 → IsUnit ((point_recursion O x1 parameter_y_at_least_one hx hy i).1 - x_coord O x1 parameter_y_at_least_one hx hy) := by
  obtain ⟨P, h_p_def_4⟩ : ∃ P, P = Point.some x1 parameter_y_at_least_one h := ⟨_, rfl⟩
  rw [← h_p_def_4] at add_order_eq_n_2
  obtain ⟨h_valuation_two_n, -, v_eval_ratio_eq, h_last_component_6⟩ := hU
  have h_last_bound_2 : integral_operator_analytic ≠ 0 := by rintro rfl; simp at v_eval_ratio_eq
  have l_ne_one : integral_operator_analytic ≠ 1 := by rintro rfl; simp at h_last_component_6
  have h_pos_n : 0 < N := by omega
  have scalar_point_eq_zero : N • P = 0 := add_order_eq_n_2 ▸ addOrderOf_nsmul_eq_zero _
  have eval_homogeneous_scaling_integral_nullstellensatz : ∀ i, 0 < i → i < N → i • P ≠ 0 := fun i h0 hi =>
    nsmul_ne_zero_of_lt_addOrderOf (by omega) (add_order_eq_n_2 ▸ hi)
  have hP0 : P ≠ 0 := by simpa using eval_homogeneous_scaling_integral_nullstellensatz 1 one_pos (by omega)
  obtain ⟨global_presentation_existence_conjecture_trivial, -⟩ := valuation_two_N_eq_one_implies_factors_one O N h_valuation_two_n
  have hyv : O.valuation parameter_y_at_least_one = 1 := by
    have := h_y_le_u_sq L O integral_operator_analytic N h_pos_n h_valuation_two_n v_eval_ratio_eq h_last_component_6 P scalar_point_eq_zero hP0 (eval_homogeneous_scaling_integral_nullstellensatz 2 (by norm_num) (by omega))
    rw [h_p_def_4] at this; exact this
  have h_valuation_2 : O.valuation (2 * (((2 * N : ℕ)) : L)) = 1 := by
    push_cast; rw [map_mul, global_presentation_existence_conjecture_trivial, h_valuation_two_n, one_mul]
  have h_valuation_eq_one : ∀ (a : L) (ha : (augmented_label integral_operator_analytic).toAffine.Nonsingular a 0), O.valuation (x1 - a) = 1 := by
    intro a ha
    have hQ := even_multiple_point_some_is_zero ha N
    have h_q_plus_one_bound : 2 • Point.some a 0 ha = 0 := by simpa using even_multiple_point_some_is_zero ha 1
    have kernel_nonzero : P ≠ Point.some a 0 ha := fun he => eval_homogeneous_scaling_integral_nullstellensatz 2 (by norm_num) (by omega) (by rw [he]; exact h_q_plus_one_bound)
    have hne' : P ≠ -Point.some a 0 ha := by rw [neg_point_some_eq_self]; exact kernel_nonzero
    have h_log_height_nonneg_2 : Point.some a 0 ha ≠ 0 := by intro h0; cases h0
    have h_two_n_smul : (2 * N) • P = 0 := by rw [mul_nsmul', scalar_point_eq_zero, smul_zero]
    have := hdiff L O integral_operator_analytic (2 * N) (by omega) h_valuation_2 v_eval_ratio_eq h_last_component_6 _ _ h_two_n_smul hQ hP0 h_log_height_nonneg_2 kernel_nonzero hne'
    rw [h_p_def_4] at this; exact this
  have hvx : O.valuation x1 = 1 := by simpa using h_valuation_eq_one 0 (weierstrass_curve_nonsingular h_last_bound_2)
  have he1 : (augmented_label integral_operator_analytic).toAffine.Nonsingular 1 0 := by
    rw [nonsingular_iff']
    refine ⟨by rw [equation_iff]; simp only [augmented_label, a_le_t_minus_invR_times_J_t_eq_one]; ring, Or.inl ?_⟩
    simp only [augmented_label, a_le_t_minus_invR_times_J_t_eq_one]
    intro hc; apply l_ne_one; linear_combination hc
  have h_val_x1_sub : O.valuation (x1 - 1) = 1 := h_valuation_eq_one 1 he1
  have h_two_y_is_unit : IsUnit (2 * y_coord O x1 parameter_y_at_least_one hx hy) := valuation_one_implies_unit_derivation_elliptic_curve_properties O x1 parameter_y_at_least_one hx hy _
    (by rw [map_mul, map_ofNat, residue_map_sends_y1_to_y1, map_mul, global_presentation_existence_conjecture_trivial, hyv, one_mul])
  have hw : IsUnit (x_coord O x1 parameter_y_at_least_one hx hy * (x_coord O x1 parameter_y_at_least_one hx hy - 1)) := valuation_one_implies_unit_derivation_elliptic_curve_properties O x1 parameter_y_at_least_one hx hy _
    (by rw [map_mul, map_sub, map_one, residue_map_sends_x1_to_x1, map_mul, hvx, h_val_x1_sub, one_mul])
  have hl : residue_field_ring_hom_composition O x1 parameter_y_at_least_one hx hy (lambda_slope O x1 parameter_y_at_least_one hx hy) = integral_operator_analytic := by
    have hx0 : x1 ≠ 0 := fun h0 => by rw [h0, map_zero] at hvx; exact zero_ne_one hvx
    have height_bounds_6 : x1 - 1 ≠ 0 := fun h0 => by rw [h0, map_zero] at h_val_x1_sub; exact zero_ne_one h_val_x1_sub
    have he : parameter_y_at_least_one ^ 2 = x1 ^ 3 - (1 + integral_operator_analytic) * x1 ^ 2 + integral_operator_analytic * x1 := by
      have := (equation_iff x1 parameter_y_at_least_one).1 h.1
      simp only [augmented_label, a_le_t_minus_invR_times_J_t_eq_one] at this; linear_combination this
    unfold lambda_slope
    rw [map_sub, map_mul, map_pow, ring_hom_preserves_inverse_derivation_elliptic_curve_properties _ _ hw, map_mul, map_sub, map_one, residue_map_sends_x1_to_x1, residue_map_sends_y1_to_y1, he]
    field_simp
    ring
  have h_coeff_eq_13 := nonsingular_point_from_ring_hom O x1 parameter_y_at_least_one hx hy (residue_field_ring_hom_composition O x1 parameter_y_at_least_one hx hy) integral_operator_analytic hl h_two_y_is_unit hw
  have h_closed_ball_prop : Point.some _ _ h_coeff_eq_13 = P := by rw [h_p_def_4]; exact point_some_eq_of_eq (residue_map_sends_x1_to_x1 ..) (residue_map_sends_y1_to_y1 ..)
  refine ⟨hvx, h_val_x1_sub, hyv, h_two_y_is_unit, hw, hl, ?_⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i IH =>
    intro norm_inv_two_i_complex_le_one epsilon_bound_v2
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    obtain ⟨hi, hPi⟩ := recursive_nonsingular_scalar_multiple O x1 parameter_y_at_least_one hx hy (residue_field_ring_hom_composition O x1 parameter_y_at_least_one hx hy) integral_operator_analytic hl h_two_y_is_unit h_coeff_eq_13 j
      (fun j' hj' h_lt => IH j' (by omega) hj' (by omega))
    rw [h_closed_ball_prop] at hPi
    have hS : witt_index_inr_inr_inr_inl ((j + 2) • P) = residue_field_ring_hom_composition O x1 parameter_y_at_least_one hx hy (point_recursion O x1 parameter_y_at_least_one hx hy (j + 2)).1 := by
      rw [← hPi]; rfl
    have h_contradiction_2 : N • ((j + 2) • P) = 0 := by rw [smul_comm, scalar_point_eq_zero, smul_zero]
    have hS0 := eval_homogeneous_scaling_integral_nullstellensatz (j + 2) (by omega) (by omega)
    have hST : (j + 2) • P ≠ P := fun he => eval_homogeneous_scaling_integral_nullstellensatz (j + 1) (by omega) (by omega)
      (by rw [show j + 2 = (j + 1) + 1 from rfl, succ_nsmul] at he; exact add_eq_right.mp he)
    have neq_neg_p : (j + 2) • P ≠ -P := fun he => eval_homogeneous_scaling_integral_nullstellensatz (j + 3) (by omega) (by omega)
      (by rw [show j + 3 = (j + 2) + 1 from rfl, succ_nsmul, he, neg_add_cancel])
    have ratio_le_sum_cross := hdiff L O integral_operator_analytic N h_pos_n h_valuation_two_n v_eval_ratio_eq h_last_component_6 _ _ h_contradiction_2 scalar_point_eq_zero hS0 hP0 hST neq_neg_p
    rw [hS, h_p_def_4] at ratio_le_sum_cross
    apply valuation_one_implies_unit_derivation_elliptic_curve_properties
    rw [map_sub, residue_map_sends_x1_to_x1]; exact ratio_le_sum_cross

end Main

end

end elliptic_torsion_conjecture.L.derivation_elliptic_curve_properties

namespace elliptic_torsion_conjecture.L

open WeierstrassCurve.Affine

theorem main_result_L (hint : elliptic_torsion_conjecture.C.valuation_ring_torsion_bound_torsion_valuation_bounds_2) (h_y_le_u_sq : elliptic_torsion_conjecture.C.valuation_of_j_function_at_torsion_point_torsion_valuation_bounds_2) (hdiff : elliptic_torsion_conjecture.C.valuation_of_x_difference_at_distinct_torsion_torsion_valuation_bounds_2) : elliptic_torsion_conjecture.L.main_existence_statement_derivation_existence_localization := by
  intro L _ _ _ integral_operator_analytic x1 parameter_y_at_least_one h N O hN add_order_eq_n_2 hU
  obtain ⟨hx, hy⟩ := derivation_elliptic_curve_properties.coordinates_in_valuation_subring hint integral_operator_analytic x1 parameter_y_at_least_one h N O hN add_order_eq_n_2 hU
  obtain ⟨hvx, h_val_x1_sub, -, h_two_y_is_unit, hw, hl, hu⟩ := derivation_elliptic_curve_properties.valuation_and_unit_conditions_for_point h_y_le_u_sq hdiff integral_operator_analytic x1 parameter_y_at_least_one h N O hN add_order_eq_n_2 hU hx hy
  refine ⟨hx, hy, hvx, h_val_x1_sub, h_two_y_is_unit, hu, hw, hl, ?_⟩
  intro E _ _ α i kernel_preservation_bounded_height_polynomials_and_eigenform_exi epsilon_bound_v2
  have h1 := derivation_elliptic_curve_properties.nonsingular_point_from_ring_hom O x1 parameter_y_at_least_one hx hy α _ rfl h_two_y_is_unit hw
  refine ⟨h1, ?_⟩
  rcases i with _ | _ | j
  · omega
  · exact ⟨h1, (one_nsmul _).symm⟩
  · exact derivation_elliptic_curve_properties.recursive_nonsingular_scalar_multiple O x1 parameter_y_at_least_one hx hy α _ rfl h_two_y_is_unit h1 j (fun j' hj' h_lt => hu j' hj' (by omega))

end elliptic_torsion_conjecture.L

namespace elliptic_torsion_conjecture.L.derivation_elliptic_curve_properties

open Polynomial WeierstrassCurve.Affine

noncomputable section

section Deriv

variable {L : Type} [Field L] (O : ValuationSubring L) (x1 parameter_y_at_least_one : L) (hx : x1 ∈ O) (hy : parameter_y_at_least_one ∈ O)

theorem existence_derivation_with_specified_values (hw : IsUnit (x_coord O x1 parameter_y_at_least_one hx hy * (x_coord O x1 parameter_y_at_least_one hx hy - 1))) :
    ∃ d : Derivation ℤ (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy), derivation_vanishes_on_base_derivation_existence_localization (O := O) d ∧
      d (x_coord O x1 parameter_y_at_least_one hx hy) = 2 * y_coord O x1 parameter_y_at_least_one hx hy ∧
      d (y_coord O x1 parameter_y_at_least_one hx hy) = derivative_eval_2 O x1 parameter_y_at_least_one hx hy (x_coord O x1 parameter_y_at_least_one hx hy) := by
  let W : MvPolynomial (Fin 2) O := MvPolynomial.X 0 * (MvPolynomial.X 0 - 1)
  let norm_quotient_bound : Derivation O (MvPolynomial (Fin 2) O) (MvPolynomial (Fin 2) O) :=
    MvPolynomial.mkDerivation O ![2 * MvPolynomial.X 1 * W,
      W * (3 * MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 0) +
        (1 - 2 * MvPolynomial.X 0) * (MvPolynomial.X 0 * W - MvPolynomial.X 1 ^ 2)]
  obtain ⟨D', hD', -⟩ := elliptic_torsion_conjecture.G.derivation_extension_localization_result ℤ (MvPolynomial (Fin 2) O) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy)
    (prime_ideal O x1 parameter_y_at_least_one hx hy).primeCompl (norm_quotient_bound.restrictScalars ℤ)
  have hR : ∀ p, (norm_quotient_bound.restrictScalars ℤ) p = norm_quotient_bound p := fun _ => rfl
  have h_log_height_nonneg_4 : algebraMap (MvPolynomial (Fin 2) O) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (MvPolynomial.X 0) = x_coord O x1 parameter_y_at_least_one hx hy := rfl
  have hX1 : algebraMap (MvPolynomial (Fin 2) O) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (MvPolynomial.X 1) = y_coord O x1 parameter_y_at_least_one hx hy := rfl
  have h := Ring.mul_inverse_cancel _ hw
  refine ⟨Ring.inverse (x_coord O x1 parameter_y_at_least_one hx hy * (x_coord O x1 parameter_y_at_least_one hx hy - 1)) • D', ?_, ?_, ?_⟩
  · intro c
    have : IsScalarTower O (MvPolynomial (Fin 2) O) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) :=
      inferInstanceAs (IsScalarTower O _ (Localization.AtPrime (prime_ideal O x1 parameter_y_at_least_one hx hy)))
    rw [Derivation.smul_apply, IsScalarTower.algebraMap_apply O (MvPolynomial (Fin 2) O) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy), hD',
      hR, Derivation.map_algebraMap, map_zero, smul_zero]
  · rw [Derivation.smul_apply, ← h_log_height_nonneg_4, hD', hR]
    simp only [norm_quotient_bound, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_zero, map_mul, map_sub, map_ofNat,
      map_one, h_log_height_nonneg_4, hX1, smul_eq_mul]
    linear_combination (2 * y_coord O x1 parameter_y_at_least_one hx hy) * h
  · rw [Derivation.smul_apply, ← hX1, hD', hR]
    simp only [norm_quotient_bound, W, MvPolynomial.mkDerivation_X, Matrix.cons_val_one, Matrix.cons_val_zero,
      map_mul, map_sub, map_ofNat, map_one, map_pow, map_add, h_log_height_nonneg_4, hX1, smul_eq_mul]
    rw [derivative_eval_quadratic_formula]
    unfold lambda_slope
    linear_combination (x_coord O x1 parameter_y_at_least_one hx hy ^ 2 - x_coord O x1 parameter_y_at_least_one hx hy) * h

theorem derivation_kills_discriminant (d : Derivation ℤ (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy)) (hw : IsUnit (x_coord O x1 parameter_y_at_least_one hx hy * (x_coord O x1 parameter_y_at_least_one hx hy - 1)))
    (hdx : d (x_coord O x1 parameter_y_at_least_one hx hy) = 2 * y_coord O x1 parameter_y_at_least_one hx hy)
    (hdy : d (y_coord O x1 parameter_y_at_least_one hx hy) = derivative_eval_2 O x1 parameter_y_at_least_one hx hy (x_coord O x1 parameter_y_at_least_one hx hy)) :
    d (lambda_slope O x1 parameter_y_at_least_one hx hy) = 0 := by
  have h := Ring.mul_inverse_cancel _ hw
  have diagonal_neg_x : d (x_coord O x1 parameter_y_at_least_one hx hy * (x_coord O x1 parameter_y_at_least_one hx hy - 1)) =
      (2 * x_coord O x1 parameter_y_at_least_one hx hy - 1) * (2 * y_coord O x1 parameter_y_at_least_one hx hy) := by
    rw [Derivation.leibniz, map_sub, Derivation.map_one_eq_zero, hdx]; simp only [smul_eq_mul]; ring
  have hdu := derivation_inverse_product_rule d _ _ h
  rw [diagonal_neg_x] at hdu
  rw [derivative_eval_quadratic_formula] at hdy
  unfold lambda_slope at hdy ⊢
  rw [map_sub, Derivation.leibniz, hdu, pow_two, Derivation.leibniz, hdx, hdy]
  simp only [smul_eq_mul]
  linear_combination (-2 * y_coord O x1 parameter_y_at_least_one hx hy) * h

theorem derivation_recurrence_on_sequence (d : Derivation ℤ (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) (localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy)) (h_two_y_is_unit : IsUnit (2 * y_coord O x1 parameter_y_at_least_one hx hy))
    (hw : IsUnit (x_coord O x1 parameter_y_at_least_one hx hy * (x_coord O x1 parameter_y_at_least_one hx hy - 1)))
    (hdx : d (x_coord O x1 parameter_y_at_least_one hx hy) = 2 * y_coord O x1 parameter_y_at_least_one hx hy)
    (hdy : d (y_coord O x1 parameter_y_at_least_one hx hy) = 3 * x_coord O x1 parameter_y_at_least_one hx hy ^ 2 - 2 * (1 + lambda_slope O x1 parameter_y_at_least_one hx hy) * x_coord O x1 parameter_y_at_least_one hx hy +
      lambda_slope O x1 parameter_y_at_least_one hx hy)
    (hdl : d (lambda_slope O x1 parameter_y_at_least_one hx hy) = 0) :
    ∀ n : ℕ, (∀ j, 2 ≤ j → j ≤ n + 1 → IsUnit ((point_recursion O x1 parameter_y_at_least_one hx hy j).1 - x_coord O x1 parameter_y_at_least_one hx hy)) →
      d (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 = 2 * ((n + 2 : ℕ) : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) * (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).2 ∧
      d (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).2 = ((n + 2 : ℕ) : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) *
        (3 * (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 ^ 2 - 2 * (1 + lambda_slope O x1 parameter_y_at_least_one hx hy) * (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 +
          lambda_slope O x1 parameter_y_at_least_one hx hy) ∧
      (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).2 ^ 2 = (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 ^ 3 -
        (1 + lambda_slope O x1 parameter_y_at_least_one hx hy) * (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 ^ 2 +
          lambda_slope O x1 parameter_y_at_least_one hx hy * (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 := by
  intro n
  induction n with
  | zero =>
    intro _
    have hx2 : (point_recursion O x1 parameter_y_at_least_one hx hy 2).1 =
        (derivative_eval_2 O x1 parameter_y_at_least_one hx hy (x_coord O x1 parameter_y_at_least_one hx hy) * Ring.inverse (2 * y_coord O x1 parameter_y_at_least_one hx hy)) ^ 2 +
          (1 + lambda_slope O x1 parameter_y_at_least_one hx hy) - x_coord O x1 parameter_y_at_least_one hx hy - x_coord O x1 parameter_y_at_least_one hx hy := by
      show (weierstrass_curve_from_parameter (lambda_slope O x1 parameter_y_at_least_one hx hy)).toAffine.addX (x_coord O x1 parameter_y_at_least_one hx hy) (x_coord O x1 parameter_y_at_least_one hx hy)
        (derivative_eval_2 O x1 parameter_y_at_least_one hx hy (x_coord O x1 parameter_y_at_least_one hx hy) * Ring.inverse (2 * y_coord O x1 parameter_y_at_least_one hx hy)) = _
      simp only [addX, weierstrass_curve_from_parameter]; ring
    have hy2 : (point_recursion O x1 parameter_y_at_least_one hx hy 2).2 =
        -((derivative_eval_2 O x1 parameter_y_at_least_one hx hy (x_coord O x1 parameter_y_at_least_one hx hy) * Ring.inverse (2 * y_coord O x1 parameter_y_at_least_one hx hy)) *
          ((point_recursion O x1 parameter_y_at_least_one hx hy 2).1 - x_coord O x1 parameter_y_at_least_one hx hy) + y_coord O x1 parameter_y_at_least_one hx hy) := by
      rw [show (point_recursion O x1 parameter_y_at_least_one hx hy 2).2 = (weierstrass_curve_from_parameter (lambda_slope O x1 parameter_y_at_least_one hx hy)).toAffine.addY (x_coord O x1 parameter_y_at_least_one hx hy)
          (x_coord O x1 parameter_y_at_least_one hx hy) (y_coord O x1 parameter_y_at_least_one hx hy)
          (derivative_eval_2 O x1 parameter_y_at_least_one hx hy (x_coord O x1 parameter_y_at_least_one hx hy) * Ring.inverse (2 * y_coord O x1 parameter_y_at_least_one hx hy)) from rfl,
        show (point_recursion O x1 parameter_y_at_least_one hx hy 2).1 = (weierstrass_curve_from_parameter (lambda_slope O x1 parameter_y_at_least_one hx hy)).toAffine.addX (x_coord O x1 parameter_y_at_least_one hx hy)
          (x_coord O x1 parameter_y_at_least_one hx hy)
          (derivative_eval_2 O x1 parameter_y_at_least_one hx hy (x_coord O x1 parameter_y_at_least_one hx hy) * Ring.inverse (2 * y_coord O x1 parameter_y_at_least_one hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, weierstrass_curve_from_parameter]; ring
    have key := derivation_elliptic_curve_tangent d (x_coord O x1 parameter_y_at_least_one hx hy) (y_coord O x1 parameter_y_at_least_one hx hy) (lambda_slope O x1 parameter_y_at_least_one hx hy)
      (Ring.inverse (2 * y_coord O x1 parameter_y_at_least_one hx hy)) _ _ _ (curve_equation_from_unit_condition O x1 parameter_y_at_least_one hx hy hw)
      (Ring.mul_inverse_cancel _ h_two_y_is_unit) hdx hdy hdl (by rw [derivative_eval_quadratic_formula]) hx2 hy2
    show d (point_recursion O x1 parameter_y_at_least_one hx hy 2).1 = 2 * ((2 : ℕ) : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) * (point_recursion O x1 parameter_y_at_least_one hx hy 2).2 ∧ _
    push_cast
    exact key
  | succ n ih =>
    intro hu
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj hjn => hu j hj (by omega))
    have ht := Ring.mul_inverse_cancel _ (hu (n + 2) (by omega) (by omega))
    have hx3 : (point_recursion O x1 parameter_y_at_least_one hx hy (n + 3)).1 =
        (((point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).2 - y_coord O x1 parameter_y_at_least_one hx hy) *
          Ring.inverse ((point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 - x_coord O x1 parameter_y_at_least_one hx hy)) ^ 2 +
          (1 + lambda_slope O x1 parameter_y_at_least_one hx hy) - (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 - x_coord O x1 parameter_y_at_least_one hx hy := by
      show (weierstrass_curve_from_parameter (lambda_slope O x1 parameter_y_at_least_one hx hy)).toAffine.addX (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 (x_coord O x1 parameter_y_at_least_one hx hy)
        (((point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).2 - y_coord O x1 parameter_y_at_least_one hx hy) *
          Ring.inverse ((point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 - x_coord O x1 parameter_y_at_least_one hx hy)) = _
      simp only [addX, weierstrass_curve_from_parameter]; ring
    have h_recursion_snd : (point_recursion O x1 parameter_y_at_least_one hx hy (n + 3)).2 =
        -((((point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).2 - y_coord O x1 parameter_y_at_least_one hx hy) *
          Ring.inverse ((point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 - x_coord O x1 parameter_y_at_least_one hx hy)) *
          ((point_recursion O x1 parameter_y_at_least_one hx hy (n + 3)).1 - (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1) + (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).2) := by
      rw [show (point_recursion O x1 parameter_y_at_least_one hx hy (n + 3)).2 = (weierstrass_curve_from_parameter (lambda_slope O x1 parameter_y_at_least_one hx hy)).toAffine.addY
          (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 (x_coord O x1 parameter_y_at_least_one hx hy) (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).2
          (((point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).2 - y_coord O x1 parameter_y_at_least_one hx hy) *
            Ring.inverse ((point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 - x_coord O x1 parameter_y_at_least_one hx hy)) from rfl,
        show (point_recursion O x1 parameter_y_at_least_one hx hy (n + 3)).1 = (weierstrass_curve_from_parameter (lambda_slope O x1 parameter_y_at_least_one hx hy)).toAffine.addX
          (point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 (x_coord O x1 parameter_y_at_least_one hx hy)
          (((point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).2 - y_coord O x1 parameter_y_at_least_one hx hy) *
            Ring.inverse ((point_recursion O x1 parameter_y_at_least_one hx hy (n + 2)).1 - x_coord O x1 parameter_y_at_least_one hx hy)) from rfl]
      simp only [addY, negAddY, negY, addX, weierstrass_curve_from_parameter]; ring
    have key := derivation_elliptic_curve_double d (x_coord O x1 parameter_y_at_least_one hx hy) (y_coord O x1 parameter_y_at_least_one hx hy) (lambda_slope O x1 parameter_y_at_least_one hx hy) _ _ _
      ((n + 2 : ℕ) : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) _ _ _ (curve_equation_from_unit_condition O x1 parameter_y_at_least_one hx hy hw) h3 ht hdx hdy hdl h1 h2 rfl hx3 h_recursion_snd
    have hk : ((n + 1 + 2 : ℕ) : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) = ((n + 2 : ℕ) : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) + 1 := by push_cast; ring
    rw [hk]
    exact key

end Deriv

end

end elliptic_torsion_conjecture.L.derivation_elliptic_curve_properties

namespace elliptic_torsion_conjecture.L

open WeierstrassCurve.Affine

theorem main_result_L_alt (h_y_le_u_sq : elliptic_torsion_conjecture.C.valuation_of_j_function_at_torsion_point_torsion_valuation_bounds_2) (hdiff : elliptic_torsion_conjecture.C.valuation_of_x_difference_at_distinct_torsion_torsion_valuation_bounds_2) : elliptic_torsion_conjecture.L.derivation_existence_statement := by
  intro L _ _ _ integral_operator_analytic x1 parameter_y_at_least_one h N O hN add_order_eq_n_2 hU hx hy
  obtain ⟨hvx, h_val_x1_sub, hyv, h_two_y_is_unit, hw, hl, hu⟩ :=
    derivation_elliptic_curve_properties.valuation_and_unit_conditions_for_point h_y_le_u_sq hdiff integral_operator_analytic x1 parameter_y_at_least_one h N O hN add_order_eq_n_2 hU hx hy
  obtain ⟨d, h_extension_5, hdx, hdy⟩ := derivation_elliptic_curve_properties.existence_derivation_with_specified_values O x1 parameter_y_at_least_one hx hy hw
  have hdl := derivation_elliptic_curve_properties.derivation_kills_discriminant O x1 parameter_y_at_least_one hx hy d hw hdx hdy
  have h_renamed := hdy
  rw [derivation_elliptic_curve_properties.derivative_eval_quadratic_formula] at h_renamed
  have h_cone_admissibility := derivation_elliptic_curve_properties.derivation_recurrence_on_sequence O x1 parameter_y_at_least_one hx hy d h_two_y_is_unit hw hdx h_renamed hdl
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have h_coeff_eq_13 := derivation_elliptic_curve_properties.nonsingular_point_from_ring_hom O x1 parameter_y_at_least_one hx hy (derivation_elliptic_curve_properties.residue_field_ring_hom_composition O x1 parameter_y_at_least_one hx hy) integral_operator_analytic hl h_two_y_is_unit hw
  have h_closed_ball_prop : Point.some _ _ h_coeff_eq_13 = Point.some x1 parameter_y_at_least_one h :=
    derivation_elliptic_curve_properties.point_some_eq_of_eq (derivation_elliptic_curve_properties.residue_map_sends_x1_to_x1 ..) (derivation_elliptic_curve_properties.residue_map_sends_y1_to_y1 ..)
  obtain ⟨hi, hPi⟩ := derivation_elliptic_curve_properties.recursive_nonsingular_scalar_multiple O x1 parameter_y_at_least_one hx hy (derivation_elliptic_curve_properties.residue_field_ring_hom_composition O x1 parameter_y_at_least_one hx hy) integral_operator_analytic hl h_two_y_is_unit h_coeff_eq_13 m
    (fun j hj hjm => hu j hj (by omega))
  have scalar_point_eq_zero : (m + 3) • Point.some x1 parameter_y_at_least_one h = 0 := add_order_eq_n_2 ▸ addOrderOf_nsmul_eq_zero _
  have hneg : (m + 2) • Point.some x1 parameter_y_at_least_one h = -Point.some x1 parameter_y_at_least_one h := by
    apply eq_neg_of_add_eq_zero_left
    rw [← succ_nsmul]; exact scalar_point_eq_zero
  rw [h_closed_ball_prop, hneg, Point.neg_some] at hPi
  obtain ⟨hX, hY⟩ := Point.some.inj hPi
  simp only [negY, augmented_label, zero_mul, sub_zero] at hY
  have hh : x_minus_base O x1 parameter_y_at_least_one hx hy (m + 3) = (point_recursion O x1 parameter_y_at_least_one hx hy (m + 2)).1 - x_coord O x1 parameter_y_at_least_one hx hy := rfl
  have h_is_unit_diff : derivation_elliptic_curve_properties.residue_field_ring_hom_composition O x1 parameter_y_at_least_one hx hy (d (x_minus_base O x1 parameter_y_at_least_one hx hy (m + 3))) = -2 * ((m + 3 : ℕ) : L) * parameter_y_at_least_one := by
    rw [hh, map_sub, (h_cone_admissibility m (fun j hj hjm => hu j hj (by omega))).1, hdx]
    simp only [map_sub, map_mul, map_ofNat, map_natCast, derivation_elliptic_curve_properties.residue_map_sends_y1_to_y1, hY]
    push_cast; ring
  refine ⟨d, h_extension_5, hdx, hdy, hdl, ?_, ?_, ?_, ?_⟩
  · intro i kernel_preservation_bounded_height_polynomials_and_eigenform_exi epsilon_bound_v2
    rcases i with _ | _ | j
    · omega
    · show d (x_coord O x1 parameter_y_at_least_one hx hy) = 2 * ((1 : ℕ) : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) * y_coord O x1 parameter_y_at_least_one hx hy ∧
        d (y_coord O x1 parameter_y_at_least_one hx hy) = ((1 : ℕ) : localization_at_prime_derivation_existence_localization O x1 parameter_y_at_least_one hx hy) * derivative_eval_2 O x1 parameter_y_at_least_one hx hy (x_coord O x1 parameter_y_at_least_one hx hy)
      rw [hdx, hdy]; push_cast; ring_nf; exact ⟨trivial, trivial⟩
    · obtain ⟨e1, e2, -⟩ := h_cone_admissibility j (fun j' hj' h_lt => hu j' hj' (by omega))
      rw [derivation_elliptic_curve_properties.derivative_eval_quadratic_formula]
      exact ⟨e1, e2⟩
  · apply Subtype.ext
    have : derivation_elliptic_curve_properties.residue_field_ring_hom_composition O x1 parameter_y_at_least_one hx hy (x_minus_base O x1 parameter_y_at_least_one hx hy (m + 3)) = 0 := by
      rw [hh, map_sub, hX, derivation_elliptic_curve_properties.residue_map_sends_x1_to_x1, sub_self]
    exact this
  · exact h_is_unit_diff
  · rw [ValuationSubring.valuation_eq_one_iff]
    show O.valuation (derivation_elliptic_curve_properties.residue_field_ring_hom_composition O x1 parameter_y_at_least_one hx hy (d (x_minus_base O x1 parameter_y_at_least_one hx hy (m + 3)))) = 1
    obtain ⟨global_presentation_existence_conjecture_trivial, -⟩ := derivation_elliptic_curve_properties.valuation_two_N_eq_one_implies_factors_one O (m + 3) hU.1
    rw [h_is_unit_diff, show -2 * ((m + 3 : ℕ) : L) * parameter_y_at_least_one = -(2 * ((m + 3 : ℕ) : L) * parameter_y_at_least_one) by ring, Valuation.map_neg,
      map_mul, hU.1, hyv, one_mul]

end elliptic_torsion_conjecture.L
