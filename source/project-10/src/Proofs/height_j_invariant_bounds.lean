module
public import Proofs.sieve_weight_bounds

@[expose] public section

namespace valuation_height_bounds_4

open Real WeierstrassCurve

section Abstract

variable {G : Type*} [AddCommGroup G] (H : G → ℝ)

private lemma parallelogram_identity_three_terms
    (hH : ∀ x y, H (x + y) + H (x - y) = 2 * H x + 2 * H y) (x y z : G) :
    H (x + y + z) + H x + H y + H z = H (x + y) + H (y + z) + H (x + z) := by
  have hA := hH (x + y) z
  have hC := hH x (y - z)
  have hD := hH (x + z) y
  have hE := hH y z
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x + z - y by abel] at hC
  rw [show x + z + y = x + y + z by abel] at hD
  linarith

private lemma jensen_quadratic_form_existence
    (hH : ∀ x y, H (x + y) + H (x - y) = 2 * H x + 2 * H y) :
    ∃ F : G →+ G →+ ℝ, (∀ x y, F x y = (H (x + y) - H x - H y) / 2) ∧ ∀ x, F x x = H x := by
  have h3 := parallelogram_identity_three_terms H hH
  let F : G →+ G →+ ℝ := AddMonoidHom.mk'
    (fun x => AddMonoidHom.mk' (fun y => (H (x + y) - H x - H y) / 2) (fun a b => by
      have := h3 x a b
      rw [← add_assoc]
      linarith))
    (fun a b => by
      ext y
      have := h3 a b y
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      linarith)
  refine ⟨F, fun x y => rfl, fun x => ?_⟩
  have h0 := hH 0 0
  have hx := hH x x
  rw [add_zero, sub_zero] at h0
  rw [sub_self] at hx
  change (H (x + x) - H x - H x) / 2 = H x
  linarith

private lemma bilinear_form_expansion_valuation_height_bounds_5_3 (F : G →+ G →+ ℝ) {k : ℕ} (P : Fin k → G) (v : Fin k → ℤ) :
    F (∑ i, v i • P i) (∑ i, v i • P i) = ∑ i, ∑ j, F (P i) (P j) * v i * v j := by
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.coe_smul,
    Pi.smul_apply, zsmul_eq_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Abstract

private lemma j_invariant_at_least_one (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) := by
  unfold curve_invariant_max_norm
  rw [map_c₄, map_c₆, eq_intCast, eq_intCast, Complex.norm_intCast, Complex.norm_intCast]
  by_cases h4 : W.c₄ = 0
  · have reduction_coordinate_height_dichotomy : W.c₆ ≠ 0 := by
      intro reduction_coordinate_height_dichotomy
      apply hΔ
      have := W.c_relation
      rw [h4, reduction_coordinate_height_dichotomy] at this
      linarith
    have : (1 : ℝ) ≤ |(W.c₆ : ℝ)| := by exact_mod_cast Int.one_le_abs reduction_coordinate_height_dichotomy
    exact le_max_of_le_right (one_le_pow₀ this)
  · have : (1 : ℝ) ≤ |(W.c₄ : ℝ)| := by exact_mod_cast Int.one_le_abs h4
    exact le_max_of_le_left (one_le_pow₀ this)

private lemma height_bound_positive_valuation_height_bounds_5 (A B : ℤ) : 0 < log_height_bound_valuation_height_bounds_5_3 A B :=
  Real.log_pos (lt_max_of_lt_right (by norm_num))

private lemma nonzero_combination_not_torsion {G : Type*} [AddCommGroup G] {k : ℕ} {P : Fin k → G}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (boolean_component_weight : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  rintro ⟨n, hn, hS⟩
  apply boolean_component_weight
  have h1 : ∑ i, ((n : ℤ) * v i) • P i = 0 := by
    simp only [mul_smul, ← Finset.smul_sum, natCast_zsmul, hS]
  funext i
  have := Fintype.linearIndependent_iff.1 hP _ h1 i
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (by exact_mod_cast h) hn.ne'
  · exact h

theorem level_dependent_point_reduction_placeholder : level_dependent_point_reduction := by
  intro d s hSM h_intro_var_20 h_intro_var_30 h_param_12 k W hΔ exists_orthogonal_nilpotent_element P hP
  obtain ⟨hd, hL⟩ := h_intro_var_30
  have moller_character_formula : (0 : ℝ) < d := one_div_pos.1 hd
  obtain ⟨A, B, e, hdisc, h_main_bound_2, hsize, h_approx_bound_9⟩ := hSM W hΔ exists_orthogonal_nilpotent_element
  have hH : ∀ x y, canonical_height_valuation_height_bounds_5_3 (e (x + y)) + canonical_height_valuation_height_bounds_5_3 (e (x - y)) =
      2 * canonical_height_valuation_height_bounds_5_3 (e x) + 2 * canonical_height_valuation_height_bounds_5_3 (e y) := by
    intro x y
    rw [map_add, map_sub]
    exact h_intro_var_20 A B hdisc _ _
  obtain ⟨F, hF, hdiag⟩ := jensen_quadratic_form_existence (fun x => canonical_height_valuation_height_bounds_5_3 (e x)) hH
  let homogeneous_approximation : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => F (P i) (P j)
  have hreg : height_pairing_determinant (W.baseChange ℚ) P = homogeneous_approximation.det := by
    unfold height_pairing_determinant
    congr 1
    ext i j
    simp only [Matrix.of_apply, homogeneous_approximation, hF, h_approx_bound_9]
  have hsymm : homogeneous_approximation.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [Matrix.of_apply, homogeneous_approximation, hF, add_comm (P j) (P i)]
    ring
  set μ := 1 / (d : ℝ) * log_height_bound_valuation_height_bounds_5_3 A B with h_mu_def
  have hμ : 0 < μ := mul_pos hd (height_bound_positive_valuation_height_bounds_5 A B)
  have ideal_restriction_norm_bound : ∀ v : Fin k → ℤ, v ≠ 0 → μ ≤ ∑ i, ∑ j, homogeneous_approximation i j * v i * v j := by
    intro v boolean_component_weight
    have hnt : ¬ IsOfFinAddOrder (e (∑ i, v i • P i)) := by
      rw [← addOrderOf_pos_iff, AddEquiv.addOrderOf_eq, addOrderOf_pos_iff]
      exact nonzero_combination_not_torsion hP boolean_component_weight
    have h1 := hL A B hdisc h_main_bound_2 _ hnt
    rw [← hdiag, bilinear_form_expansion_valuation_height_bounds_5_3] at h1
    exact h1
  obtain ⟨U, hU⟩ := h_param_12 k homogeneous_approximation μ hsymm hμ ideal_restriction_norm_bound
  have height_bound_bilinear : ∀ l, (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
    intro l hl
    have h := congrFun (congrFun (Units.mul_inv U) l) l
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
    simp only [funext_iff, Pi.zero_apply] at hl
    simp [hl] at h
  have H_product_rule : μ ^ k ≤ ∏ l, ∑ i, ∑ j, homogeneous_approximation i j * (U : Matrix (Fin k) (Fin k) ℤ) l i *
      (U : Matrix (Fin k) (Fin k) ℤ) l j := by
    have := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin k => μ)
      (fun _ _ => hμ.le) (fun l _ => ideal_restriction_norm_bound _ (height_bound_bilinear l))
    simpa using this
  set m := k * (k - 1) / 2
  have det_bound_divisibility : μ ^ k ≤ (4 / 3) ^ m * homogeneous_approximation.det := H_product_rule.trans hU
  have h_scalar_det_zero : 0 ≤ homogeneous_approximation.det := by
    have h1 : 0 < (4 / 3 : ℝ) ^ m * homogeneous_approximation.det := (pow_pos hμ k).trans_le det_bound_divisibility
    exact (pos_of_mul_pos_right h1 (by positivity)).le
  have nonvanishing_log_representation : 0 ≤ log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) :=
    Real.log_nonneg (j_invariant_at_least_one W hΔ)
  have hsμ : log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) ≤ (d : ℝ) * s * μ := by
    rw [h_mu_def, ← mul_assoc, mul_assoc (d : ℝ), mul_comm (s : ℝ), ← mul_assoc,
      mul_one_div_cancel moller_character_formula.ne', one_mul]
    exact hsize
  have house_pow_le_pow_house : log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) ^ k ≤ ((d : ℝ) * s) ^ k * μ ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ nonvanishing_log_representation hsμ k
  have h_t_pow : (4 / 3 : ℝ) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  rw [hreg]
  unfold sieve_weight_formula
  push_cast
  calc log (curve_invariant_max_norm (W.map (Int.castRingHom ℂ))) ^ k ≤ ((d : ℝ) * s) ^ k * μ ^ k := house_pow_le_pow_house
    _ ≤ ((d : ℝ) * s) ^ k * ((4 / 3) ^ m * homogeneous_approximation.det) :=
        mul_le_mul_of_nonneg_left det_bound_divisibility (by positivity)
    _ ≤ ((d : ℝ) * s) ^ k * (2 ^ m * homogeneous_approximation.det) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_t_pow h_scalar_det_zero) (by positivity)
    _ = 2 ^ m * ((d : ℝ) * s) ^ k * homogeneous_approximation.det := by ring

end valuation_height_bounds_4
