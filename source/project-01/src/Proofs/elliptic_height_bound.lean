import Mathlib
import Proofs.normalized_log_height_2
import Proofs.weierstrass_curve_points
import Proofs.weierstrass_period_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open Polynomial IntermediateField

noncomputable section

namespace height_field_extension

theorem log_linear_bound_first_proof : log_linear_bound_weierstrass_period_bounds := by
  intro N hN
  have hx : (0 : ℝ) < 6 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have h1 : Real.log ((6 * (N : ℝ)) ^ ((1 : ℝ) / 180)) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 180) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
  rw [Real.log_rpow hx] at h1
  linarith

theorem abs_log_height_nonneg {F : Type} [Field F] [CharZero F] (x : F) : 0 ≤ weighted_sum_sieve_parameters_and_approximation x := by
  apply Real.log_nonneg
  unfold NumberField.absMulHeight₁
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := IntermediateField.adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity)
  · exact le_rfl

theorem c4_cubed_over_delta_surjective {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (E : WeierstrassCurve F)
    [E.IsElliptic] : ∃ (l : F) (iteration_data : WeierstrassCurve.VariableChange F), iteration_data • E = augmented_label l := by
  have h_poly_expr : (X ^ 3 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4) * X ^ 2 +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2) * X +
      Polynomial.C ((E.a₃ ^ 2 + 4 * E.a₆) / 4) : F[X]).degree = 3 := by compute_degree!
  obtain ⟨e1, he1⟩ := IsAlgClosed.exists_root _ (by rw [h_poly_expr]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at he1
  have modular_difference_expression_derivative : (X ^ 2 + Polynomial.C ((E.a₁ ^ 2 + 4 * E.a₂) / 4 + e1) * X +
      Polynomial.C ((2 * E.a₄ + E.a₁ * E.a₃) / 2 + (E.a₁ ^ 2 + 4 * E.a₂) / 4 * e1 + e1 ^ 2) :
      F[X]).degree = 2 := by compute_degree!
  obtain ⟨e2, e2_intertwining⟩ := IsAlgClosed.exists_root _ (by rw [modular_difference_expression_derivative]; decide)
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_X, eval_C] at e2_intertwining
  obtain ⟨phi_preserves_sum_condition, h_ratio_bound_3⟩ : ∃ phi_preserves_sum_condition : F, phi_preserves_sum_condition = -((E.a₁ ^ 2 + 4 * E.a₂) / 4) - e1 - e2 := ⟨_, rfl⟩
  have main_implication_one_holds_number_theoretic_transfer : E.a₂ = -(e1 + e2 + phi_preserves_sum_condition) - E.a₁ ^ 2 / 4 := by rw [h_ratio_bound_3]; ring
  have ha4 : E.a₄ = (e1 * e2 + e1 * phi_preserves_sum_condition + e2 * phi_preserves_sum_condition) - E.a₁ * E.a₃ / 2 := by
    rw [h_ratio_bound_3]; linear_combination e2_intertwining
  have a6_coefficient_formula : E.a₆ = -(e1 * e2 * phi_preserves_sum_condition) - E.a₃ ^ 2 / 4 := by
    rw [h_ratio_bound_3]; linear_combination he1 - e1 * e2_intertwining
  have hΔ : E.Δ = 16 * ((e1 - e2) * (e1 - phi_preserves_sum_condition) * (e2 - phi_preserves_sum_condition)) ^ 2 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, main_implication_one_holds_number_theoretic_transfer, ha4, a6_coefficient_formula]
    ring
  have h_ne_zero_right : E.Δ ≠ 0 := E.isUnit_Δ.ne_zero
  have h12 : e2 - e1 ≠ 0 := by
    intro h
    apply h_ne_zero_right
    rw [hΔ, show e1 - e2 = -(e2 - e1) by ring, h]
    ring
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (e2 - e1) (by norm_num : 0 < 2)
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply h12
    rw [← hu]
    ring
  have valuation_witness : e2 = u ^ 2 + e1 := by rw [hu]; ring
  subst valuation_witness
  refine ⟨(phi_preserves_sum_condition - e1) / u ^ 2, ⟨Units.mk0 u hu0, e1, -E.a₁ / 2, -(E.a₃ + e1 * E.a₁) / 2⟩, ?_⟩
  ext
  · simp only [WeierstrassCurve.variableChange_a₁, augmented_label]
    ring
  · simp only [WeierstrassCurve.variableChange_a₂, augmented_label, a_le_t_minus_invR_times_J_t_eq_one, Units.val_inv_eq_inv_val,
      Units.val_mk0, main_implication_one_holds_number_theoretic_transfer]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₃, augmented_label]
    ring
  · simp only [WeierstrassCurve.variableChange_a₄, augmented_label, Units.val_inv_eq_inv_val,
      Units.val_mk0, main_implication_one_holds_number_theoretic_transfer, ha4]
    field_simp
    ring
  · simp only [WeierstrassCurve.variableChange_a₆, augmented_label, Units.val_inv_eq_inv_val,
      Units.val_mk0, main_implication_one_holds_number_theoretic_transfer, ha4, a6_coefficient_formula]
    field_simp
    ring

theorem arithmetic_ineq_w_plus_k_plus_g (d N : ℕ) (hl hj : ℝ) (hd : 1 ≤ d) (hj0 : 0 ≤ hj) (h1 : hl ≤ hj + 10)
    (hN : N ≤ height_bound_formula_weierstrass_period_bounds d hl N ^ 90) :
    (N : ℝ) ≤ 10 ^ 1800 * ((d : ℝ) * (1 + hj)) ^ (180 : ℝ) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set X : ℝ := (d : ℝ) * (1 + hj) with h_ratio_quantity_eq
  have h_diff_at_zero : (d : ℝ) ≤ X := by rw [h_ratio_quantity_eq]; nlinarith
  have hX : 1 ≤ X := le_trans hd' h_diff_at_zero
  rw [show (180 : ℝ) = ((180 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rcases Nat.eq_zero_or_pos N with rfl | h_pos_n
  · simp; positivity
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h_pos_n
  set u : ℝ := (N : ℝ) ^ ((1 : ℝ) / 180) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hN1 (by norm_num)
  have h_u_pow : u ^ 180 = N := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have nonvanishing_log_representation : Real.log (6 * (N : ℝ)) ≤ 1080 * u := by
    have hx : (0 : ℝ) < 6 * (N : ℝ) := by linarith
    have a1 : Real.log ((6 * (N : ℝ)) ^ ((1 : ℝ) / 180)) ≤ (6 * (N : ℝ)) ^ ((1 : ℝ) / 180) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)
    rw [Real.log_rpow hx, Real.mul_rpow (by norm_num) (by linarith)] at a1
    have a2 : (6 : ℝ) ^ ((1 : ℝ) / 180) ≤ 6 := by
      calc (6 : ℝ) ^ ((1 : ℝ) / 180) ≤ (6 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 6 := Real.rpow_one 6
    have a3 : (6 : ℝ) ^ ((1 : ℝ) / 180) * u ≤ 6 * u := by nlinarith
    linarith
  set A : ℝ := 36000 * (d : ℝ) * (3 * hl + 26 * Real.log (6 * (N : ℝ))) with hA
  have h_det_unit_2 : 1 ≤ X * u := by nlinarith
  have h_single_le_sum : A ≤ 1011960000 * (X * u) := by
    have box_power : 3 * hl + 26 * Real.log (6 * (N : ℝ)) ≤ 30 * (1 + hj) + 28080 * u := by linarith
    have box_scalar_multiple : A ≤ 36000 * (d : ℝ) * (30 * (1 + hj) + 28080 * u) := by
      rw [hA]; exact mul_le_mul_of_nonneg_left box_power (by positivity)
    have card_le_two_pow_threshold : (d : ℝ) * u ≤ X * u := by nlinarith
    have complex_expression_le_bound : X ≤ X * u := by nlinarith
    have bound_le_two_pow_threshold : 36000 * (d : ℝ) * (30 * (1 + hj) + 28080 * u) = 1080000 * X + 1010880000 * ((d : ℝ) * u) := by
      rw [h_ratio_quantity_eq]; ring
    linarith
  have hell : ((height_bound_formula_weierstrass_period_bounds d hl N : ℕ) : ℝ) ≤ 10 ^ 10 * (X * u) := by
    have : ((height_bound_formula_weierstrass_period_bounds d hl N : ℕ) : ℝ) ≤ max A 0 + 1 := by
      unfold height_bound_formula_weierstrass_period_bounds
      rcases le_total 0 A with h0 | h0
      · rw [max_eq_left h0]; exact (Nat.ceil_lt_add_one h0).le
      · rw [max_eq_right h0, Nat.ceil_eq_zero.mpr h0]; simp
    have c1 : max A 0 ≤ 1011960000 * (X * u) := max_le h_single_le_sum (by positivity)
    nlinarith
  have term_etrcrc : (N : ℝ) ≤ ((height_bound_formula_weierstrass_period_bounds d hl N : ℕ) : ℝ) ^ 90 := by exact_mod_cast hN
  have h2 : u ^ 180 ≤ (10 ^ 10 * (X * u)) ^ 90 := by
    rw [h_u_pow]; exact le_trans term_etrcrc (pow_le_pow_left₀ (by positivity) hell 90)
  have h3 : u ^ 90 ≤ (10 ^ 10 * X) ^ 90 := by
    have e1 : u ^ 180 = u ^ 90 * u ^ 90 := by ring
    have e2 : (10 ^ 10 * (X * u)) ^ 90 = (10 ^ 10 * X) ^ 90 * u ^ 90 := by ring
    rw [e1, e2] at h2
    exact le_of_mul_le_mul_right h2 (by positivity)
  have h4 : u ≤ 10 ^ 10 * X := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  calc (N : ℝ) = u ^ 180 := h_u_pow.symm
    _ ≤ (10 ^ 10 * X) ^ 180 := pow_le_pow_left₀ (by positivity) h4 180
    _ = 10 ^ 1800 * X ^ 180 := by rw [mul_pow, ← pow_mul]


theorem elliptic_curve_j_invariant_in_algebraic_closure {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) [W.IsElliptic] :
    ∃ l : AlgebraicClosure K, isomorphic_over_algebraic_closure W l := by
  have : (W.baseChange (AlgebraicClosure K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (AlgebraicClosure K))).IsElliptic
  obtain ⟨l, iteration_data, h⟩ := c4_cubed_over_delta_surjective (W.baseChange (AlgebraicClosure K))
  exact ⟨l, iteration_data, h⟩

end height_field_extension

theorem log_linear_bound_second_proof : log_linear_bound_weierstrass_period_bounds := height_field_extension.log_linear_bound_first_proof

theorem non_splitting_from_weighted_sum : matrix_reduction_relation := by
  intro hIE h_alg_indep_basis _ K _ _ W _ N homogeneous_component_mul_of_homogeneous aeval_homogeneous_scalar_mul_polynomial_kernel_quotient
  obtain ⟨l, h_witness_10⟩ := height_field_extension.elliptic_curve_j_invariant_in_algebraic_closure W
  exact height_field_extension.arithmetic_ineq_w_plus_k_plus_g _ _ _ _ Module.finrank_pos (height_field_extension.abs_log_height_nonneg _)
    (h_alg_indep_basis K W l h_witness_10) (hIE K W N l h_witness_10 homogeneous_component_mul_of_homogeneous aeval_homogeneous_scalar_mul_polynomial_kernel_quotient)

end

end elliptic_torsion_conjecture.weierstrass_period_bounds
