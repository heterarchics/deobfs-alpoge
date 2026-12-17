module
public import Proofs.sieve_weight_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real

section section_start_12

variable {A : Type*} [AddCommGroup A] {q : A → ℝ}

private lemma quadratic_form_zero_at_zero_valuation_height_bounds_5_3 (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) :
    q 0 = 0 := by
  have h := hq 0 0
  simp only [add_zero, sub_zero] at h
  linarith

private lemma quadratic_form_double (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x : A) : q (x + x) = 4 * q x := by
  have h := hq x x
  rw [sub_self, quadratic_form_zero_at_zero_valuation_height_bounds_5_3 hq] at h
  linarith

private lemma quadratic_form_triple_expansion (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y)
    (x y z : A) :
    q (x + y + z) = q (x + y) + q (x + z) + q (y + z) - q x - q y - q z := by
  have h₁ := hq (x + z) y
  have h₂ := hq (y + z) x
  have h₃ := hq z (x - y)
  have h₄ := hq x y
  rw [show x + z + y = x + y + z by abel] at h₁
  rw [show y + z + x = x + y + z by abel] at h₂
  rw [show z + (x - y) = x + z - y by abel, show z - (x - y) = y + z - x by abel] at h₃
  linarith

private noncomputable def polarization_form (q : A → ℝ) (x y : A) : ℝ :=
  (q (x + y) - q x - q y) / 2

private lemma polarization_additive_in_first_arg
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (x y z : A) :
    polarization_form q (x + y) z = polarization_form q x z + polarization_form q y z := by
  unfold polarization_form
  linarith [quadratic_form_triple_expansion hq x y z]

private lemma polarization_symmetric (x y : A) :
    polarization_form q x y = polarization_form q y x := by
  unfold polarization_form
  rw [add_comm x y]
  ring

private noncomputable def polarization_add_monoid_hom
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (z : A) : A →+ ℝ :=
  AddMonoidHom.mk' (fun x => polarization_form q x z)
    (fun x y => polarization_additive_in_first_arg hq x y z)

private lemma polarization_int_linear_combination {k : ℕ}
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (v : Fin k → ℤ) (P : Fin k → A)
    (z : A) :
    polarization_form q (∑ i, v i • P i) z =
      ∑ i, (v i : ℝ) * polarization_form q (P i) z := by
  have h := map_sum (polarization_add_monoid_hom hq z) (fun i => v i • P i) Finset.univ
  simp only [map_zsmul, zsmul_eq_mul] at h
  exact h

private lemma quadratic_form_matrix_expansion {k : ℕ}
    (hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y) (v : Fin k → ℤ) (P : Fin k → A) :
    q (∑ i, v i • P i) =
      ∑ i, ∑ j, Matrix.of (fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2) i j *
        (v i : ℝ) * (v j : ℝ) := by
  have homogeneous_component_id : ∀ x, q x = polarization_form q x x := fun x => by
    unfold polarization_form
    rw [quadratic_form_double hq]
    ring
  rw [homogeneous_component_id, polarization_int_linear_combination hq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polarization_symmetric, polarization_int_linear_combination hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polarization_symmetric, Matrix.of_apply]
  unfold polarization_form
  ring

end section_start_12

private lemma weierstrass_curve_delta_positive (h_applied_result : height_lower_bound_c4_c6) (W : WeierstrassCurve ℝ) (hΔ : W.Δ ≠ 0) :
    0 < real_archimedean_height_factor W := by
  have h_max_pos : 0 < max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
    by_contra h
    push Not at h
    have h₄ : W.c₄ = 0 := by
      by_contra h'
      have := pow_pos (abs_pos.2 h') 3
      linarith [le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)]
    have h₆ : W.c₆ = 0 := by
      by_contra h'
      have := pow_pos (abs_pos.2 h') 2
      rw [sq_abs] at this
      linarith [le_max_right (|W.c₄| ^ 3) (W.c₆ ^ 2)]
    have hrel := W.c_relation
    rw [h₄, h₆] at hrel
    apply hΔ
    linarith
  have := h_applied_result W hΔ
  have hpos : 0 < (1 / 3 : ℝ) * max (|W.c₄| ^ 3) (W.c₆ ^ 2) ^ (-(1 / 12 : ℝ)) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos h_max_pos _)
  linarith

private lemma nonzero_combination_not_torsion {A : Type*} [AddCommGroup A] {k : ℕ} {P : Fin k → A}
    (hP : LinearIndependent ℤ P) {v : Fin k → ℤ} (boolean_component_weight : v ≠ 0) :
    ¬ IsOfFinAddOrder (∑ i, v i • P i) := by
  intro h
  obtain ⟨n, hn, quadratic_form_real_part_nonnegativity⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h
  have cubic_diophantine_bound_for_helper_fn := Fintype.linearIndependent_iff.1 hP (fun i => (n : ℤ) * v i) (by
    rw [← quadratic_form_real_part_nonnegativity, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_smul, natCast_zsmul])
  apply boolean_component_weight
  funext i
  have := cubic_diophantine_bound_for_helper_fn i
  rcases mul_eq_zero.1 this with h' | h'
  · exact absurd h' (by exact_mod_cast hn.ne')
  · exact h'

private lemma gl_matrix_row_nonzero {k : ℕ} (U : GL (Fin k) ℤ) (l : Fin k) :
    (fun i => (U : Matrix (Fin k) (Fin k) ℤ) l i) ≠ 0 := by
  intro h
  have det_bound_divisibility := congrArg Matrix.det U.mul_inv
  rw [Matrix.det_mul, Matrix.det_one,
    Matrix.det_eq_zero_of_row_eq_zero l (fun j => congrFun h j), zero_mul] at det_bound_divisibility
  exact zero_ne_one det_bound_divisibility

private lemma gl_preserves_integer_span {A : Type*} [AddCommGroup A] {k : ℕ} (U : GL (Fin k) ℤ)
    (P : Fin k → A) :
    Submodule.span ℤ (Set.range fun l => ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i) =
      Submodule.span ℤ (Set.range P) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hU : U.inv * (U : Matrix (Fin k) (Fin k) ℤ) = 1 := U.inv_val
    have hP : ∑ l, U.inv i l • ∑ m, (U : Matrix (Fin k) (Fin k) ℤ) l m • P m = P i := by
      calc _ = ∑ m, (U.inv * (U : Matrix (Fin k) (Fin k) ℤ)) i m • P m := by
            simp_rw [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
            exact Finset.sum_comm
        _ = P i := by rw [hU]; simp [Matrix.one_apply]
    rw [← hP]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

private lemma log_bound_to_exponential {h C X : ℝ} {d e k : ℕ} (hd : 0 < (d : ℝ)) (hh : 0 ≤ h)
    (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hle : h * (log 2 / d) ^ (k - 1) ≤ (4 / 3 : ℝ) ^ e * (C * X)) :
    h ≤ 2 ^ e * C * (2 * d) ^ (k - 1) * X := by
  have nonvanishing_log_representation : (1 : ℝ) ≤ 2 * log 2 := by linarith [Real.log_two_gt_d9]
  have house_one_le_one_house_function_and_theta_polynomials : (1 : ℝ) ≤ (2 * log 2) ^ (k - 1) := one_le_pow₀ nonvanishing_log_representation
  have hsplit : (2 * log 2) ^ (k - 1) = (log 2 / d) ^ (k - 1) * (2 * d) ^ (k - 1) := by
    rw [← mul_pow]
    congr 1
    field_simp
  have h_t_pow : (4 / 3 : ℝ) ^ e ≤ 2 ^ e := pow_le_pow_left₀ (by norm_num) (by norm_num) e
  have modular_difference_expression_derivative : 0 ≤ (2 * (d : ℝ)) ^ (k - 1) := by positivity
  calc h ≤ h * (2 * log 2) ^ (k - 1) := le_mul_of_one_le_right hh house_one_le_one_house_function_and_theta_polynomials
    _ = h * (log 2 / d) ^ (k - 1) * (2 * d) ^ (k - 1) := by rw [hsplit]; ring
    _ ≤ (4 / 3 : ℝ) ^ e * (C * X) * (2 * d) ^ (k - 1) := mul_le_mul_of_nonneg_right hle modular_difference_expression_derivative
    _ ≤ 2 ^ e * (C * X) * (2 * d) ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_t_pow (by positivity)) modular_difference_expression_derivative
    _ = 2 ^ e * C * (2 * d) ^ (k - 1) * X := by ring

theorem main_result_point_reduction : point_reduction_from_derivative_bound := by
  intro S d s h_mod_condition h_applied_result h_transfer_property h_intro_var_20 h_intro_var_30 h_param_12 k n W L M f G θ hW hG hθ P hP field_ext_intro
  obtain ⟨hc, h_intro_var_30⟩ := h_intro_var_30
  have hd : (0 : ℝ) < d := one_div_pos.mp hc
  set c : ℝ := 1 / (d : ℝ)
  have hμ : 0 < c * log 2 := mul_pos hc (Real.log_pos (by norm_num))
  have h_mu_prop : c * log 2 = log 2 / d := by simp only [c]; ring
  obtain ⟨hΔ, exists_orthogonal_nilpotent_element, -, -, -⟩ := id hW
  set X := (M : ℝ) ^ (1 / 2 + θ + 1 / ((n : ℝ) + 1))
  set C₀ : ℝ := (S k 0 n : ℝ)
  have h_disc_ne_zero_2 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
    simpa [WeierstrassCurve.map_Δ] using hΔ
  have sym_implies := weierstrass_curve_delta_positive h_applied_result _ h_disc_ne_zero_2
  set Ω := real_archimedean_height_factor (W.map (Int.castRingHom ℝ))
  have hR : height_pairing_determinant (W.baseChange ℚ) P ≤ C₀ * X := by
    have h0 := h_mod_condition k 0 n W L M f G θ hW hG hθ ![] linearIndependent_empty_type
    have smul_regular_quotient : height_pairing_determinant (W.baseChange ℚ) (![] : Fin 0 → (W.baseChange ℚ).toAffine.Point) = 1 :=
      Matrix.det_fin_zero
    rw [smul_regular_quotient, mul_one] at h0
    have h1 : Ω * height_pairing_determinant (W.baseChange ℚ) P ≤ Ω * (C₀ * X) := by
      have := field_ext_intro.trans h0
      linarith
    exact le_of_mul_le_mul_left h1 sym_implies
  obtain ⟨A, B, e, hdisc, h_main_bound_2, -, he⟩ := h_transfer_property W hΔ exists_orthogonal_nilpotent_element
  set q := naive_height_limit (W.baseChange ℚ)
  have hq : ∀ x y, q (x + y) + q (x - y) = 2 * q x + 2 * q y := fun x y => by
    rw [he, he, he, he, map_add, map_sub]
    exact h_intro_var_20 A B hdisc _ _
  have ideal_restriction_norm_bound : ∀ x, ¬ IsOfFinAddOrder x → c * log 2 ≤ q x := fun x hx => by
    rw [he]
    have hfin : ¬ IsOfFinAddOrder (e x) := fun h' => hx (by
      obtain ⟨m, hm, hm0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h'
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, ?_⟩
      rw [← map_nsmul] at hm0
      exact e.injective (hm0.trans (map_zero e).symm))
    have hsize : log 2 ≤ log_height_bound_valuation_height_bounds_5_3 A B :=
      Real.log_le_log (by norm_num) (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_left hsize hc.le).trans (h_intro_var_30 A B hdisc h_main_bound_2 _ hfin)
  obtain ⟨U, hU⟩ := h_param_12 k (Matrix.of fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2)
    (c * log 2) (by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      rw [add_comm (P j) (P i)]
      ring) hμ (fun v boolean_component_weight => by
      rw [← quadratic_form_matrix_expansion hq]
      exact ideal_restriction_norm_bound _ (nonzero_combination_not_torsion hP boolean_component_weight))
  set Q : Fin k → (W.baseChange ℚ).toAffine.Point :=
    fun l => ∑ i, (U : Matrix (Fin k) (Fin k) ℤ) l i • P i
  have hQ : ∀ l, q (Q l) = ∑ i, ∑ j,
      Matrix.of (fun i j => (q (P i + P j) - q (P i) - q (P j)) / 2) i j *
        ((U : Matrix (Fin k) (Fin k) ℤ) l i : ℝ) * ((U : Matrix (Fin k) (Fin k) ℤ) l j : ℝ) :=
    fun l => quadratic_form_matrix_expansion hq _ P
  have h_phi_q_bound : ∀ l, c * log 2 ≤ q (Q l) := fun l =>
    ideal_restriction_norm_bound _ (nonzero_combination_not_torsion hP (gl_matrix_row_nonzero U l))
  have H_product_rule : ∏ l, q (Q l) ≤ (4 / 3 : ℝ) ^ (k * (k - 1) / 2) * (C₀ * X) := by
    simp_rw [hQ]
    refine hU.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact hR
  refine ⟨Q, gl_preserves_integer_span U P, fun l => ?_⟩
  have eval_depth_eq : q (Q l) * (c * log 2) ^ (k - 1) ≤ ∏ m, q (Q m) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    refine mul_le_mul_of_nonneg_left ?_ (hμ.le.trans (h_phi_q_bound l))
    calc (c * log 2) ^ (k - 1) = ∏ _m ∈ Finset.univ.erase l, c * log 2 := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ l),
            Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ m ∈ Finset.univ.erase l, q (Q m) :=
          Finset.prod_le_prod₀ (fun _ _ => hμ.le) (fun m _ => h_phi_q_bound m)
  have hX : 0 ≤ X := by positivity
  have hC₀ : 0 ≤ C₀ := Nat.cast_nonneg _
  rw [h_mu_prop] at eval_depth_eq
  have log_bound := log_bound_to_exponential hd (hμ.le.trans (h_phi_q_bound l)) hC₀ hX (eval_depth_eq.trans H_product_rule)
  unfold scaled_s_function
  push_cast
  exact log_bound

end valuation_height_bounds_4
