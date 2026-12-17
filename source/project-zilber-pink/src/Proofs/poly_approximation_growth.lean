import Proofs.height_growth_bounds_2
import Proofs.polynomial_height_approximation
import Proofs.bounded_by_iterate
import Proofs.integral_closure_valuation_subring
import Proofs.bounded_coeff_degree_bounds

set_option autoImplicit false

noncomputable section
namespace good_triples_height.G
open MvPolynomial NumberField matrix_quadratic_form_bounds approximation_growth_bounds approximation_growth_bounds.G theta_series_lie_algebra.height_bounds_and_theta_series_approximation.K
open bounded_height_framework.V.algebraic_independence_bounding (main_estimates_and_descent)

theorem max_entry_norm_entrywise_bound (p1 : linear_recurrence_and_polynomial_bounds.poly_q) {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {D B Z s : ℕ} (h : linear_recurrence_and_polynomial_bounds.integer_matrix_properties P D B)
    (one_point_weighted_sum_probabilistic_independence_bounds : Fintype.card σ ≤ Z) (h1 : D ≤ s) (h2 : (D + 1) ^ Z * B ≤ 2 ^ s) : main_estimates_and_descent s P := by
  classical
  obtain ⟨d, c⟩ := p1 σ P D B h
  have k : P.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (D + 1)).card :=
    Finset.card_le_card_of_injOn (fun m => ⇑m) (fun m hm => Fintype.mem_piFinset.2 fun i => Finset.mem_range.2
      (Nat.lt_succ_of_le (((monomial_le_degreeOf i hm).trans (degreeOf_le_totalDegree P i)).trans d)))
      fun _ _ _ _ e => DFunLike.coe_injective e
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at k
  refine ⟨d.trans h1, (Finset.sum_le_card_nsmul _ _ B fun m _ => ?_).trans ((Nat.mul_le_mul_right B
    (k.trans (Nat.pow_le_pow_right D.succ_pos one_point_weighted_sum_probabilistic_independence_bounds))).trans h2)⟩
  have : |P.coeff m| ≤ B := by exact_mod_cast c m
  rw [Int.abs_eq_natAbs] at this
  exact_mod_cast this

theorem growth_bound_implies_property_euler_bound_properties (p1 : linear_recurrence_and_polynomial_bounds.poly_q) {E₀ G : ℕ → ℕ} (h : bounded_height_framework.number_field_height.polynomial_height_and_nat_abs_sum E₀)
    (hG : ∀ Z, growth_param_conditions Z → E₀ (4 * Z) * (3 * (E₀ (4 * Z)).factorial) ≤ G Z) : H.number_field_height_bound_height_growth_bounds_2 G := by
  intro σ ν _ _ _ _ ρ Z one_point_weighted_sum_probabilistic_independence_bounds hc hρ F _ _ x v hT hI A B A1 germ_valuation_axioms
  classical
  have k_leq_R_bound := hG Z one_point_weighted_sum_probabilistic_independence_bounds
  have edge_valuation_dichotomy : 65536 ≤ Z := one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨g, hg⟩ : ∃ g, g = 4 * Z := ⟨_, rfl⟩
  rw [← hg] at k_leq_R_bound
  have bound_iterated : E₀ g ≤ G Z := (Nat.le_mul_of_pos_right _ (by positivity)).trans k_leq_R_bound
  have submatrix_2 : ∀ P : MvPolynomial (σ ⊕ ν) ℤ, linear_recurrence_and_polynomial_bounds.integer_matrix_properties P 1 (2 : ℕ) → main_estimates_and_descent g P := fun P hP => max_entry_norm_entrywise_bound p1 hP hc (by omega) (by
    rw [← pow_succ]; exact Nat.pow_le_pow_right two_pos (by omega))
  have g2 : ∀ l, main_estimates_and_descent g (X l : MvPolynomial (σ ⊕ ν) ℤ) := fun l => submatrix_2 _ fun t r h1 h2 => by
    rw [aeval_X, pow_one]; push_cast; linarith [h2 l]
  have eta2_over_eta3_cubed : ∀ l, main_estimates_and_descent g (1 + X l : MvPolynomial (σ ⊕ ν) ℤ) := fun l => submatrix_2 _ fun t r h1 h2 => by
    rw [map_add, map_one, aeval_X, pow_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]; push_cast; linarith [h2 l]
  have analytic_zeta_polynomial_dependence_result : main_estimates_and_descent g (1 : MvPolynomial (σ ⊕ ν) ℤ) := submatrix_2 _ fun t r h1 h2 => by
    rw [map_one, norm_one, pow_one]; push_cast; linarith
  have g_at_base : Z * Z + Z ≤ 2 ^ 2 ^ g := by
    have h1 := sq_le_pow_three one_point_weighted_sum_probabilistic_independence_bounds
    have h2 := Z.lt_two_pow_self
    have h3 : 2 ^ (Z + 1) ≤ 2 ^ 2 ^ g := Nat.pow_le_pow_right two_pos (le_trans (by omega) g.lt_two_pow_self.le)
    rw [pow_succ] at h3
    omega
  have g1 : ∀ i, main_estimates_and_descent (2 ^ 2 ^ g) (ρ i) := fun i => max_entry_norm_entrywise_bound p1 (D := Z) (B := 2 ^ Z) (by exact_mod_cast hρ i) hc
    ((Nat.le_add_left _ _).trans g_at_base) ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Z.lt_two_pow_self Z)).trans (by
      rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right two_pos g_at_base))
  have existence_bound_lie_auxiliary : (1 / (g + 1) : ℝ) * ∑ l, Height.logHeight₁ (x l) ≤ (∑ l, Height.logHeight₁ (x l)) / Z := by
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _)
      (Nat.cast_pos.2 (by omega)) (by exact_mod_cast (by omega : Z ≤ g + 1))
  refine (h g σ ν ((σ ⊕ ν) × Fin 3) ρ (fun k => ![X k.1, 1 + X k.1, if x k.1 = 0 then 1 else 1 + X k.1] k.2)
    (fun k => ![1, 1, if x k.1 = 0 then 1 else X k.1] k.2) (by rw [Fintype.card_prod, Fintype.card_fin]; omega)
    g1 ?_ F x v (fun k => triple_y_one_one_y_inv (x k.1) k.2) (fun s k => v s k.1 * finite_dimensional_join (x k.1) k.2) hT ?_ ?_).elim
    (fun ⟨H, a, b, c⟩ => (a (hI H ((N.mv_poly_degree_bound_from_condition b).mono bound_iterated (pow_le_pow_right₀ one_le_two bound_iterated)) c)).elim) fun a =>
      (a A B A1 germ_valuation_axioms).trans (add_le_add existence_bound_lie_auxiliary (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  · rintro ⟨l, i⟩
    fin_cases i
    · exact ⟨g2 l, analytic_zeta_polynomial_dependence_result⟩
    · exact ⟨eta2_over_eta3_cubed l, analytic_zeta_polynomial_dependence_result⟩
    · change main_estimates_and_descent g (if _ then _ else _) ∧ main_estimates_and_descent g (if _ then _ else _)
      split_ifs
      exacts [⟨analytic_zeta_polynomial_dependence_result, analytic_zeta_polynomial_dependence_result⟩, ⟨eta2_over_eta3_cubed l, g2 l⟩]
  · rintro ⟨l, i⟩
    fin_cases i
    · simp [triple_y_one_one_y_inv]
    · simp [triple_y_one_one_y_inv]
    · by_cases z : x l = 0
      · simp [triple_y_one_one_y_inv, z]
      · simp [triple_y_one_one_y_inv, z, mul_add, add_comm]
  · rintro s ⟨l, i⟩
    fin_cases i
    · simpa [finite_dimensional_join, -pderiv_X] using (pderiv_aeval_sum_identity x (v s) l 1).symm
    · simpa [finite_dimensional_join, -pderiv_X] using (pderiv_aeval_sum_identity x (v s) l 1).symm
    · by_cases z : x l = 0
      · simp [finite_dimensional_join, z]
      · refine Eq.trans ?_ ((pderiv_aeval_sum_identity x (v s) l (-(x l)⁻¹)).symm.trans (Finset.sum_congr rfl fun k _ => ?_))
        · simp [finite_dimensional_join, z]; field_simp
        · simp [triple_y_one_one_y_inv, z, -pderiv_X, mul_add]
  · have d1 : (1 : ℝ) ≤ Module.finrank ℚ F := Nat.one_le_cast.2 Module.finrank_pos
    have p_adic_prime_nonzero : 0 ≤ Real.log |(discr F : ℝ)| / Module.finrank ℚ F :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (by linarith)
    have f1 : (1 : ℝ) ≤ (E₀ g).factorial := Nat.one_le_cast.2 (Nat.factorial_pos _)
    have h1 := Real.pow_div_factorial_le_exp _ (add_nonneg zero_le_one (Real.log_nonneg d1)) (E₀ g)
    rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at h1
    have h2 := mul_le_mul_of_nonneg_right (Real.exp_one_lt_d9.le.trans (by norm_num : _ ≤ (3 : ℝ)))
      (show (0 : ℝ) ≤ Module.finrank ℚ F * (E₀ g).factorial by positivity)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 k_leq_R_bound) (by linarith))
    push_cast
    rw [bounded_height_framework.algebraic_number_theory_minkowski.height_error_bound, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    change _ + Real.log |(discr F : ℝ)| / Module.finrank ℚ F ≤ _
    nlinarith

theorem specific_function_satisfies_property (p1 : linear_recurrence_and_polynomial_bounds.poly_q) : H.number_field_height_bound_height_growth_bounds_2 (iterated_power_tower_bounded_height_finiteness 40) :=
  growth_bound_implies_property_euler_bound_properties p1 (bounded_height_framework.number_field_height.conjecture_A_instance bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller.degree_function_properties_hold _ bounded_height_framework.number_field_height.is_height_bound_conjectures_and_lattice_reduction_2) fun Z one_point_weighted_sum_probabilistic_independence_bounds => by
    have e : ∀ x, diophantine_approximation_height_bounds.sub_fin_succ 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
    have hn := le_refl Z
    refine (?_ : Le 40 Z _) one_point_weighted_sum_probabilistic_independence_bounds
    beta_reduce
    rw [e]
    repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.rational_num_bound

end good_triples_height.G
