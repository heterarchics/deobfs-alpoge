import Mathlib
import Proofs.normalized_log_height_2
import Proofs.weierstrass_curve_points
import Proofs.elliptic_curve_frame
import Proofs.elliptic_curve_torsion_frame
import Proofs.nonsingular_point_map

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace elliptic_torsion_conjecture.C.frame_invariants

open elliptic_torsion_conjecture elliptic_torsion_conjecture.F Polynomial WeierstrassCurve.Affine

variable {K : Type} [Field K] [CharZero K] {W : WeierstrassCurve K}

local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem frame_e_one_minus_e_zero_nonzero (fr : Frame W) : fr.e 1 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem frame_e2_minus_e0_nonzero_frame_invariants (fr : Frame W) : fr.e 2 - fr.e 0 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem frame_e2_minus_e1_nonzero_frame_invariants (fr : Frame W) : fr.e 2 - fr.e 1 ≠ 0 :=
  sub_ne_zero.2 (fun h => by have := fr.inj h; simp at this)

theorem frame_s_nonzero_frame_invariants (fr : Frame W) : fr.s ≠ 0 := fun h0 => frame_e_one_minus_e_zero_nonzero fr (by rw [← fr.sq, h0]; ring)

theorem frame_equals_s_squared (fr : Frame W) : fr.frame_delta = fr.s ^ 2 := by rw [Frame.frame_delta, fr.sq]

theorem frame_e1_equals_e0_plus_s_squared (fr : Frame W) : fr.e 1 = fr.e 0 + fr.s ^ 2 := by linear_combination -fr.sq

theorem frame_lambda_formula (fr : Frame W) : fr.lam = (fr.e 2 - fr.e 0) / fr.s ^ 2 := by rw [Frame.lam, fr.sq]

theorem frame_lambda_ne_zero_frame_invariants (fr : Frame W) : fr.lam ≠ 0 := div_ne_zero (frame_e2_minus_e0_nonzero_frame_invariants fr) (frame_e_one_minus_e_zero_nonzero fr)

theorem frame_lambda_ne_one_frame_invariants (fr : Frame W) : fr.lam ≠ 1 := by
  intro h
  rw [Frame.lam, div_eq_one_iff_eq (frame_e_one_minus_e_zero_nonzero fr)] at h
  exact frame_e2_minus_e1_nonzero_frame_invariants fr (by linear_combination h)

theorem frame_e_root_of_cubic (fr : Frame W) (i : Fin 3) :
    4 * fr.e i ^ 3 + φ W.b₂ * fr.e i ^ 2 + 2 * φ W.b₄ * fr.e i + φ W.b₆ = 0 := by
  have := fr.root i
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at this
  exact this

theorem frame_invariants_a2_a4_a6 (fr : Frame W) :
    φ W.a₂ = -(fr.e 0 + fr.e 1 + fr.e 2) - φ W.a₁ ^ 2 / 4 ∧
      φ W.a₄ = (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) - φ W.a₁ * φ W.a₃ / 2 ∧
        φ W.a₆ = -(fr.e 0 * fr.e 1 * fr.e 2) - φ W.a₃ ^ 2 / 4 := by
  have poly_f := frame_e_root_of_cubic fr 0
  have r1 := frame_e_root_of_cubic fr 1
  have r2 := frame_e_root_of_cubic fr 2
  have eval_sum_result := frame_e_one_minus_e_zero_nonzero fr
  have h_pow_le_pow_8 := frame_e2_minus_e0_nonzero_frame_invariants fr
  have h21 := frame_e2_minus_e1_nonzero_frame_invariants fr
  have h_quadratic_identity : 4 * (fr.e 1 ^ 2 + fr.e 1 * fr.e 0 + fr.e 0 ^ 2) + φ W.b₂ * (fr.e 1 + fr.e 0) +
      2 * φ W.b₄ = 0 := mul_left_cancel₀ eval_sum_result (by linear_combination r1 - poly_f)
  have quadratic_relation_eq : 4 * (fr.e 2 ^ 2 + fr.e 2 * fr.e 0 + fr.e 0 ^ 2) + φ W.b₂ * (fr.e 2 + fr.e 0) +
      2 * φ W.b₄ = 0 := mul_left_cancel₀ h_pow_le_pow_8 (by linear_combination r2 - poly_f)
  have q : 4 * (fr.e 0 + fr.e 1 + fr.e 2) + φ W.b₂ = 0 :=
    mul_left_cancel₀ h21 (by linear_combination quadratic_relation_eq - h_quadratic_identity)
  have hb2 : φ W.b₂ = φ W.a₁ ^ 2 + 4 * φ W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have h_vanishing_lift : φ W.b₄ = 2 * φ W.a₄ + φ W.a₁ * φ W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have h_last_component_19 : φ W.b₆ = φ W.a₃ ^ 2 + 4 * φ W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  rw [hb2, h_vanishing_lift, h_last_component_19] at poly_f
  rw [hb2, h_vanishing_lift] at h_quadratic_identity
  rw [hb2] at q
  have v2 : φ W.a₂ = -(fr.e 0 + fr.e 1 + fr.e 2) - φ W.a₁ ^ 2 / 4 := by linear_combination q / 4
  have bound_g_by_beta_J : φ W.a₄ = (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2) - φ W.a₁ * φ W.a₃ / 2 := by
    rw [v2] at h_quadratic_identity; linear_combination h_quadratic_identity / 4
  refine ⟨v2, bound_g_by_beta_J, ?_⟩
  rw [v2, bound_g_by_beta_J] at poly_f
  linear_combination poly_f / 4

local notation "alg_closure" => AlgebraicClosure K

theorem toAffine_a1_eq_phi_a1 : (W.toAffine⁄alg_closure).a₁ = φ W.a₁ := rfl
theorem toAffine_a2_eq_phi_a2 : (W.toAffine⁄alg_closure).a₂ = φ W.a₂ := rfl
theorem toAffine_a3_eq_phi_a3 : (W.toAffine⁄alg_closure).a₃ = φ W.a₃ := rfl
theorem toAffine_a4_eq_phi_a4 : (W.toAffine⁄alg_closure).a₄ = φ W.a₄ := rfl
theorem toAffine_a6_eq_phi_a6 : (W.toAffine⁄alg_closure).a₆ = φ W.a₆ := rfl

theorem affine_a1_of_l_eq_zero (l : alg_closure) : (augmented_label l).toAffine.a₁ = 0 := rfl
theorem affine_a2_of_l_eq_neg_one_plus_l (l : alg_closure) : (augmented_label l).toAffine.a₂ = -(1 + l) := rfl
theorem affine_a3_of_l_eq_zero (l : alg_closure) : (augmented_label l).toAffine.a₃ = 0 := rfl
theorem affine_a4_of_l_eq_l (l : alg_closure) : (augmented_label l).toAffine.a₄ = l := rfl
theorem affine_a6_of_l_eq_zero (l : alg_closure) : (augmented_label l).toAffine.a₆ = 0 := rfl

theorem affine_discriminant_of_l (l : alg_closure) : (augmented_label l).toAffine.Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [augmented_label, a_le_t_minus_invR_times_J_t_eq_one, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem affine_discriminant_nonzero (fr : Frame W) : (augmented_label fr.lam).toAffine.Δ ≠ 0 := by
  rw [affine_discriminant_of_l]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (frame_lambda_ne_zero_frame_invariants fr)))
    (pow_ne_zero 2 (sub_ne_zero.2 (frame_lambda_ne_one_frame_invariants fr)))

theorem equation_iff_transformed_equation (fr : Frame W) (x y : alg_closure) :
    (W.toAffine⁄alg_closure).Equation x y ↔ (augmented_label fr.lam).toAffine.Equation (fr.X x) (fr.Y x y) := by
  obtain ⟨h2, h4, reduction_coordinate_height_dichotomy⟩ := frame_invariants_a2_a4_a6 fr
  have hs := frame_s_nonzero_frame_invariants fr
  have I : (y ^ 2 + φ W.a₁ * x * y + φ W.a₃ * y) - (x ^ 3 + φ W.a₂ * x ^ 2 + φ W.a₄ * x + φ W.a₆) =
      fr.s ^ 6 * ((fr.Y x y) ^ 2 - ((fr.X x) ^ 3 + (-(1 + fr.lam)) * (fr.X x) ^ 2 + fr.lam * fr.X x)) := by
    simp only [Frame.X, Frame.Y, frame_equals_s_squared, frame_lambda_formula]
    rw [h2, h4, reduction_coordinate_height_dichotomy, frame_e1_equals_e0_plus_s_squared]
    field_simp
    ring
  rw [equation_iff, equation_iff, toAffine_a1_eq_phi_a1, toAffine_a2_eq_phi_a2, toAffine_a3_eq_phi_a3, toAffine_a4_eq_phi_a4, toAffine_a6_eq_phi_a6, affine_a1_of_l_eq_zero, affine_a2_of_l_eq_neg_one_plus_l, affine_a3_of_l_eq_zero, affine_a4_of_l_eq_l, affine_a6_of_l_eq_zero]
  constructor
  · intro h
    have h0 : fr.s ^ 6 * ((fr.Y x y) ^ 2 - ((fr.X x) ^ 3 + (-(1 + fr.lam)) * (fr.X x) ^ 2 +
        fr.lam * fr.X x)) = 0 := by rw [← I]; linear_combination h
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd h0 (pow_ne_zero 6 hs)
    · linear_combination h0
  · intro h
    linear_combination I + fr.s ^ 6 * h

theorem discriminant_nonzero_elliptic [W.IsElliptic] : (W.toAffine⁄alg_closure).Δ ≠ 0 := by
  rw [show (W.toAffine⁄alg_closure).Δ = φ W.Δ from WeierstrassCurve.map_Δ _ _]
  exact (_root_.map_ne_zero _).2 W.isUnit_Δ.ne_zero

theorem nonsingular_preserved_forward (fr : Frame W) (x y : alg_closure) (h : (W.toAffine⁄alg_closure).Nonsingular x y) :
    (augmented_label fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) :=
  (equation_iff_nonsingular_of_Δ_ne_zero (affine_discriminant_nonzero fr)).1 ((equation_iff_transformed_equation fr x y).1 h.1)

theorem nonsingular_preserved_backward [W.IsElliptic] (fr : Frame W) (x y : alg_closure)
    (h : (augmented_label fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)) : (W.toAffine⁄alg_closure).Nonsingular x y :=
  (equation_iff_nonsingular_of_Δ_ne_zero discriminant_nonzero_elliptic).1 ((equation_iff_transformed_equation fr x y).2 h.1)

theorem negY_commutes_with_frame (fr : Frame W) (x y : alg_closure) :
    fr.Y x ((W.toAffine⁄alg_closure).negY x y) = (augmented_label fr.lam).toAffine.negY (fr.X x) (fr.Y x y) := by
  have hs := frame_s_nonzero_frame_invariants fr
  simp only [negY, Frame.Y, frame_equals_s_squared, toAffine_a1_eq_phi_a1, toAffine_a3_eq_phi_a3, affine_a1_of_l_eq_zero, affine_a3_of_l_eq_zero]
  field_simp
  ring

theorem frame_X_injective (fr : Frame W) : Function.Injective fr.X := by
  intro a b h
  simp only [Frame.X, frame_equals_s_squared] at h
  exact sub_left_injective ((div_left_inj' (pow_ne_zero 2 (frame_s_nonzero_frame_invariants fr))).1 h)

theorem frame_Y_injective_frame_invariants (fr : Frame W) (x : alg_closure) : Function.Injective (fr.Y x) := by
  intro a b h
  simp only [Frame.Y] at h
  have h' := (div_left_inj' (mul_ne_zero (by rw [frame_equals_s_squared]; exact pow_ne_zero 2 (frame_s_nonzero_frame_invariants fr)) (frame_s_nonzero_frame_invariants fr))).1 h
  exact add_right_cancel h'

theorem addX_transforms_by_scaled_shift (fr : Frame W) (x1 C0prime_lower_bound t : alg_closure) :
    fr.X ((W.toAffine⁄alg_closure).addX x1 C0prime_lower_bound t) =
      (augmented_label fr.lam).toAffine.addX (fr.X x1) (fr.X C0prime_lower_bound) ((t + φ W.a₁ / 2) / fr.s) := by
  obtain ⟨h2, -, -⟩ := frame_invariants_a2_a4_a6 fr
  have hs := frame_s_nonzero_frame_invariants fr
  simp only [addX, Frame.X, frame_equals_s_squared, frame_lambda_formula, toAffine_a1_eq_phi_a1, toAffine_a2_eq_phi_a2, affine_a1_of_l_eq_zero, affine_a2_of_l_eq_neg_one_plus_l]
  rw [h2, frame_e1_equals_e0_plus_s_squared]
  field_simp
  ring

theorem addY_transforms_by_scaled_shift (fr : Frame W) (x1 C0prime_lower_bound parameter_y_at_least_one t : alg_closure) :
    fr.Y ((W.toAffine⁄alg_closure).addX x1 C0prime_lower_bound t) ((W.toAffine⁄alg_closure).addY x1 C0prime_lower_bound parameter_y_at_least_one t) =
      (augmented_label fr.lam).toAffine.addY (fr.X x1) (fr.X C0prime_lower_bound) (fr.Y x1 parameter_y_at_least_one) ((t + φ W.a₁ / 2) / fr.s) := by
  obtain ⟨h2, -, -⟩ := frame_invariants_a2_a4_a6 fr
  have hs := frame_s_nonzero_frame_invariants fr
  simp only [addY, negAddY, negY, addX, Frame.X, Frame.Y, frame_equals_s_squared, frame_lambda_formula, toAffine_a1_eq_phi_a1, toAffine_a2_eq_phi_a2, toAffine_a3_eq_phi_a3, affine_a1_of_l_eq_zero,
    affine_a2_of_l_eq_neg_one_plus_l, affine_a3_of_l_eq_zero]
  rw [h2, frame_e1_equals_e0_plus_s_squared]
  field_simp
  ring

theorem slope_transforms_by_scaled_shift (fr : Frame W) (x1 C0prime_lower_bound parameter_y_at_least_one y2 : alg_closure) (h1 : (W.toAffine⁄alg_closure).Equation x1 parameter_y_at_least_one)
    (h2 : (W.toAffine⁄alg_closure).Equation C0prime_lower_bound y2) (hxy : ¬(x1 = C0prime_lower_bound ∧ parameter_y_at_least_one = (W.toAffine⁄alg_closure).negY C0prime_lower_bound y2)) :
    (augmented_label fr.lam).toAffine.slope (fr.X x1) (fr.X C0prime_lower_bound) (fr.Y x1 parameter_y_at_least_one) (fr.Y C0prime_lower_bound y2) =
      ((W.toAffine⁄alg_closure).slope x1 C0prime_lower_bound parameter_y_at_least_one y2 + φ W.a₁ / 2) / fr.s := by
  have hs := frame_s_nonzero_frame_invariants fr
  by_cases hx : x1 = C0prime_lower_bound
  · have hy : parameter_y_at_least_one ≠ (W.toAffine⁄alg_closure).negY C0prime_lower_bound y2 := fun h => hxy ⟨hx, h⟩
    have h_eval_pair : parameter_y_at_least_one = y2 := Y_eq_of_Y_ne h1 h2 hx hy
    subst hx
    subst h_eval_pair
    have hY : fr.Y x1 parameter_y_at_least_one ≠ (augmented_label fr.lam).toAffine.negY (fr.X x1) (fr.Y x1 parameter_y_at_least_one) := by
      rw [← negY_commutes_with_frame]
      exact fun h => hy (frame_Y_injective_frame_invariants fr x1 h)
    rw [slope_of_Y_ne rfl hY, slope_of_Y_ne rfl hy]
    have hL : fr.Y x1 parameter_y_at_least_one - (augmented_label fr.lam).toAffine.negY (fr.X x1) (fr.Y x1 parameter_y_at_least_one) =
        (parameter_y_at_least_one - (W.toAffine⁄alg_closure).negY x1 parameter_y_at_least_one) / fr.s ^ 3 := by
      simp only [negY, Frame.Y, frame_equals_s_squared, toAffine_a1_eq_phi_a1, toAffine_a3_eq_phi_a3, affine_a1_of_l_eq_zero, affine_a3_of_l_eq_zero]
      field_simp
      ring
    have h_etale_chart_2 : parameter_y_at_least_one - (W.toAffine⁄alg_closure).negY x1 parameter_y_at_least_one = 2 * parameter_y_at_least_one + φ W.a₁ * x1 + φ W.a₃ := by
      simp only [negY, toAffine_a1_eq_phi_a1, toAffine_a3_eq_phi_a3]
      ring
    have hD : parameter_y_at_least_one - (W.toAffine⁄alg_closure).negY x1 parameter_y_at_least_one ≠ 0 := sub_ne_zero.2 hy
    rw [hL]
    generalize h_valuation_bound_5 : parameter_y_at_least_one - (W.toAffine⁄alg_closure).negY x1 parameter_y_at_least_one = D at hD h_etale_chart_2 ⊢
    obtain ⟨c2, four_element_fin_vector, -⟩ := frame_invariants_a2_a4_a6 fr
    simp only [Frame.X, Frame.Y, frame_equals_s_squared, frame_lambda_formula, toAffine_a1_eq_phi_a1, toAffine_a2_eq_phi_a2, toAffine_a4_eq_phi_a4, affine_a1_of_l_eq_zero, affine_a2_of_l_eq_neg_one_plus_l, affine_a4_of_l_eq_l]
    rw [c2, four_element_fin_vector, frame_e1_equals_e0_plus_s_squared]
    field_simp
    subst h_etale_chart_2
    ring
  · have hX : fr.X x1 ≠ fr.X C0prime_lower_bound := fun h => hx (frame_X_injective fr h)
    have hd : x1 - C0prime_lower_bound ≠ 0 := sub_ne_zero.2 hx
    rw [slope_of_X_ne hX, slope_of_X_ne hx]
    have h_deriv_continuous_2 : fr.X x1 - fr.X C0prime_lower_bound = (x1 - C0prime_lower_bound) / fr.s ^ 2 := by
      simp only [Frame.X, frame_equals_s_squared]
      field_simp
      ring
    have h_diff_at_7 : fr.Y x1 parameter_y_at_least_one - fr.Y C0prime_lower_bound y2 = ((parameter_y_at_least_one - y2) + φ W.a₁ * (x1 - C0prime_lower_bound) / 2) / fr.s ^ 3 := by
      simp only [Frame.Y, frame_equals_s_squared]
      field_simp
      ring
    rw [h_deriv_continuous_2, h_diff_at_7]
    generalize x1 - C0prime_lower_bound = u at hd ⊢
    generalize parameter_y_at_least_one - y2 = v
    field_simp

open Classical in
theorem defined_via_X_Y (fr : Frame W) : fr.frame_point_map = map_3 fr.X fr.Y (nonsingular_preserved_forward fr) := by
  funext P
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · show (if h' : (augmented_label fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y) then
        (Point.some _ _ h' : (augmented_label fr.lam).toAffine.Point) else 0) = _
    rw [dif_pos (nonsingular_preserved_forward fr x y h)]
    rfl

theorem additive_frame_invariants (fr : Frame W) (P Q : valuation_ring_structure W) : fr.frame_point_map (P + Q) = fr.frame_point_map P + fr.frame_point_map Q := by
  rw [defined_via_X_Y]
  exact map_nonsingular_points_additive fr.X fr.Y (fun t => (t + φ W.a₁ / 2) / fr.s) (nonsingular_preserved_forward fr) (negY_commutes_with_frame fr) (frame_X_injective fr)
    (frame_Y_injective_frame_invariants fr) (slope_transforms_by_scaled_shift fr) (addX_transforms_by_scaled_shift fr) (addY_transforms_by_scaled_shift fr) P Q

theorem bijective_elliptic [W.IsElliptic] (fr : Frame W) : Function.Bijective fr.frame_point_map := by
  rw [defined_via_X_Y]
  refine ⟨map_nonsingular_points_injective fr.X fr.Y (nonsingular_preserved_forward fr) (frame_X_injective fr) (frame_Y_injective_frame_invariants fr), ?_⟩
  rintro (_ | ⟨u, v, h⟩)
  · exact ⟨0, rfl⟩
  · have hs := frame_s_nonzero_frame_invariants fr
    have hX : fr.X (fr.s ^ 2 * u + fr.e 0) = u := by
      simp only [Frame.X, frame_equals_s_squared]
      field_simp
      ring
    have hY : fr.Y (fr.s ^ 2 * u + fr.e 0)
        (fr.s ^ 3 * v - (φ W.a₁ * (fr.s ^ 2 * u + fr.e 0) + φ W.a₃) / 2) = v := by
      simp only [Frame.Y, frame_equals_s_squared]
      field_simp
      ring
    have hns : (augmented_label fr.lam).toAffine.Nonsingular (fr.X (fr.s ^ 2 * u + fr.e 0))
        (fr.Y (fr.s ^ 2 * u + fr.e 0)
          (fr.s ^ 3 * v - (φ W.a₁ * (fr.s ^ 2 * u + fr.e 0) + φ W.a₃) / 2)) := by
      rw [hX, hY]
      exact h
    refine ⟨.some _ _ (nonsingular_preserved_backward fr _ _ hns), ?_⟩
    rw [map_nonsingular_points_some]
    simp only [Point.some.injEq]
    exact ⟨hX, hY⟩

theorem c4_formula_frame_invariants (l : alg_closure) : (augmented_label l).c₄ = 16 * (l ^ 2 - l + 1) := by
  simp only [augmented_label, a_le_t_minus_invR_times_J_t_eq_one, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  ring

theorem discriminant_formula_frame_invariants (l : alg_closure) : (augmented_label l).Δ = 16 * l ^ 2 * (l - 1) ^ 2 := by
  simp only [augmented_label, a_le_t_minus_invR_times_J_t_eq_one, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem j_invariant_identity (a s l : alg_closure) (hs : s ≠ 0) (h_last_bound_2 : l ≠ 0) (l_ne_one : l - 1 ≠ 0) :
    (16 * ((a + (a + s ^ 2) + (a + l * s ^ 2)) ^ 2 -
        3 * (a * (a + s ^ 2) + a * (a + l * s ^ 2) + (a + s ^ 2) * (a + l * s ^ 2)))) ^ 3 /
      (16 * ((a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2))) ^ 2) =
    (16 * (l ^ 2 - l + 1)) ^ 3 / (16 * l ^ 2 * (l - 1) ^ 2) := by
  have e : (a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2)) =
      s ^ 2 * (l * s ^ 2) * ((l - 1) * s ^ 2) := by ring
  have h1 : (16 : alg_closure) * ((a + s ^ 2 - a) * (a + l * s ^ 2 - a) * (a + l * s ^ 2 - (a + s ^ 2))) ^ 2 ≠ 0 := by
    rw [e]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hs)
      (mul_ne_zero h_last_bound_2 (pow_ne_zero 2 hs))) (mul_ne_zero l_ne_one (pow_ne_zero 2 hs))))
  have h2 : (16 : alg_closure) * l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h_last_bound_2)) (pow_ne_zero 2 l_ne_one)
  rw [div_eq_div_iff h1 h2]
  ring

theorem phi_equals_cubed_over_discriminant [W.IsElliptic] (fr : Frame W) :
    φ W.j = (augmented_label fr.lam).c₄ ^ 3 / (augmented_label fr.lam).Δ := by
  obtain ⟨h2, h4, reduction_coordinate_height_dichotomy⟩ := frame_invariants_a2_a4_a6 fr
  have hs := frame_s_nonzero_frame_invariants fr
  have hj : W.j = W.c₄ ^ 3 / W.Δ := by
    have hu : W.Δ ≠ 0 := W.isUnit_Δ.ne_zero
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
    field_simp
  have h_c_sq_bound : φ W.c₄ = 16 * ((fr.e 0 + fr.e 1 + fr.e 2) ^ 2 -
      3 * (fr.e 0 * fr.e 1 + fr.e 0 * fr.e 2 + fr.e 1 * fr.e 2)) := by
    simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, map_add, map_sub,
      map_mul, map_pow, map_ofNat]
    rw [h2, h4]
    ring
  have hD : φ W.Δ = 16 * ((fr.e 1 - fr.e 0) * (fr.e 2 - fr.e 0) * (fr.e 2 - fr.e 1)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat]
    rw [h2, h4, reduction_coordinate_height_dichotomy]
    ring
  have e2_intertwining : fr.e 2 = fr.e 0 + fr.lam * fr.s ^ 2 := by
    rw [frame_lambda_formula]
    field_simp
    ring
  have l_ne_one : fr.lam - 1 ≠ 0 := sub_ne_zero.2 (frame_lambda_ne_one_frame_invariants fr)
  rw [hj, map_div₀, map_pow, h_c_sq_bound, hD, frame_e1_equals_e0_plus_s_squared, e2_intertwining, c4_formula_frame_invariants, discriminant_formula_frame_invariants]
  exact j_invariant_identity (fr.e 0) fr.s fr.lam hs (frame_lambda_ne_zero_frame_invariants fr) l_ne_one

theorem galois_action_on_frame_values (fr : Frame W) (σ : alg_closure ≃ₐ[K] alg_closure) (hσ : ∀ i, σ (fr.e i) = fr.e i) (P : valuation_ring_structure W) :
    X_sub_C_ne_zero_2 (fr.frame_point_map (gal_action_on_points W σ P)) = σ (X_sub_C_ne_zero_2 (fr.frame_point_map P)) ∧
      F.point_y_coordinate (fr.frame_point_map (gal_action_on_points W σ P)) = σ fr.s / fr.s * σ (F.point_y_coordinate (fr.frame_point_map P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · refine ⟨?_, ?_⟩
    · show (0 : alg_closure) = σ 0
      rw [map_zero]
    · show (0 : alg_closure) = σ fr.s / fr.s * σ 0
      rw [map_zero, mul_zero]
  · have hs := frame_s_nonzero_frame_invariants fr
    have bounded_dependence_9 : σ fr.s ≠ 0 := (_root_.map_ne_zero σ).2 hs
    rw [defined_via_X_Y]
    show X_sub_C_ne_zero_2 (map_3 fr.X fr.Y (nonsingular_preserved_forward fr) (Point.some _ _ _)) = σ (X_sub_C_ne_zero_2 (map_3 fr.X fr.Y (nonsingular_preserved_forward fr) (Point.some x y h))) ∧ _
    rw [map_nonsingular_points_some, map_nonsingular_points_some]
    show fr.X (σ x) = σ (fr.X x) ∧ fr.Y (σ x) (σ y) = σ fr.s / fr.s * σ (fr.Y x y)
    refine ⟨?_, ?_⟩
    · simp only [Frame.X, Frame.frame_delta, map_div₀, map_sub, hσ]
    · simp only [Frame.Y, Frame.frame_delta, map_div₀, map_sub, map_add, map_mul, hσ, AlgEquiv.commutes,
        map_ofNat]
      field_simp

end elliptic_torsion_conjecture.C.frame_invariants

namespace elliptic_torsion_conjecture.C

open elliptic_torsion_conjecture elliptic_torsion_conjecture.F elliptic_torsion_conjecture.C.frame_invariants

theorem frame_lambda_not_zero_or_one_torsion_valuation_bounds_3 : elliptic_torsion_conjecture.C.frame_lambda_not_zero_or_one_torsion_valuation_bounds_2 := fun _ _ _ _ _ fr => ⟨frame_lambda_ne_zero_frame_invariants fr, frame_lambda_ne_one_frame_invariants fr⟩

theorem frame_nonsingular_additive_bijective_torsion_valuation_bounds_3 : elliptic_torsion_conjecture.C.frame_nonsingular_additive_bijective_torsion_valuation_bounds_2 := fun _ _ _ _ _ fr => ⟨nonsingular_preserved_forward fr, additive_frame_invariants fr, bijective_elliptic fr⟩

theorem frame_galois_equivariance_torsion_valuation_bounds_3 : elliptic_torsion_conjecture.C.frame_galois_equivariance_torsion_valuation_bounds_2 := fun _ _ _ _ _ fr σ hσ P => galois_action_on_frame_values fr σ hσ P

theorem frame_j_invariant_formula_torsion_valuation_bounds_3 : elliptic_torsion_conjecture.C.frame_j_invariant_formula_torsion_valuation_bounds_2 := fun _ _ _ _ _ fr => phi_equals_cubed_over_discriminant fr

end elliptic_torsion_conjecture.C
