import Proofs.tower_double_exp_bound
import Proofs.computable_height_bound_3

namespace bounded_height_framework.D.growth_bound_monotonicity

def Poly (y e a : ℕ) : Prop := a ≤ (y + 2) ^ e
def tower_bound_def_polynomial_tower_bound_algebra (y e a : ℕ) : Prop := a ≤ 2 ^ (y + 2) ^ e

variable {y e e' a b : ℕ}

theorem Poly.mono (h : Poly y e a) (he : e ≤ e') : Poly y e' a := h.trans (Nat.pow_le_pow_right (by omega) he)
theorem Poly.const (e : ℕ) (h : a ≤ 2 ^ e) : Poly y e a := h.trans (Nat.pow_le_pow_left (by omega) e)
theorem Poly.mul (h : Poly y e a) (h' : Poly y e' b) : Poly y (e + e') (a * b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm
theorem Poly.add (h : Poly y e a) (h' : Poly y e' b) : Poly y (max e e' + 1) (a + b) := by
  have h₁ : a ≤ _ := h.mono (le_max_left e e')
  have h₂ : b ≤ _ := h'.mono (le_max_right e e')
  rw [Poly, pow_succ, mul_add]
  omega
theorem Poly.sub_2 (h : Poly y e a) : Poly y e (a - b) := (Nat.sub_le _ _).trans h
theorem Poly.pow (h : Poly y e a) : Poly y (e * b) (a ^ b) := (Nat.pow_le_pow_left h b).trans_eq (pow_mul _ _ _).symm
theorem Poly.log_level_pow_two (h : Poly y e a) : tower_bound_def_polynomial_tower_bound_algebra y e (2 ^ a) := Nat.pow_le_pow_right two_pos h
theorem Poly.poly_implies_tower_bound (h : Poly y e a) : tower_bound_def_polynomial_tower_bound_algebra y e a := Nat.lt_two_pow_self.le.trans h.log_level_pow_two
theorem tower_bound_def_polynomial_tower_bound_algebra.mono (h : tower_bound_def_polynomial_tower_bound_algebra y e a) (he : e ≤ e') : tower_bound_def_polynomial_tower_bound_algebra y e' a := h.trans (Poly.log_level_pow_two (Poly.mono le_rfl he))
theorem tower_bound_def_polynomial_tower_bound_algebra.mul (h : tower_bound_def_polynomial_tower_bound_algebra y e a) (h' : tower_bound_def_polynomial_tower_bound_algebra y e' b) : tower_bound_def_polynomial_tower_bound_algebra y (max e e' + 1) (a * b) :=
  ((Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm).trans (Poly.add (y := y) le_rfl le_rfl).log_level_pow_two
theorem tower_bound_def_polynomial_tower_bound_algebra.add (h : tower_bound_def_polynomial_tower_bound_algebra y e a) (h' : tower_bound_def_polynomial_tower_bound_algebra y e' b) : tower_bound_def_polynomial_tower_bound_algebra y (max e e' + 1) (a + b) :=
  have two : ∀ e, 2 ≤ 2 ^ (y + 2) ^ e := fun e => Nat.le_self_pow (by positivity) 2
  ((Nat.add_le_add h h').trans (Nat.add_le_mul (two e) (two e'))).trans (tower_bound_def_polynomial_tower_bound_algebra.mul (y := y) le_rfl le_rfl)
theorem tower_bound_def_polynomial_tower_bound_algebra.sub_2 (h : tower_bound_def_polynomial_tower_bound_algebra y e a) : tower_bound_def_polynomial_tower_bound_algebra y e (a - b) := (Nat.sub_le _ _).trans h
theorem tower_bound_def_polynomial_tower_bound_algebra.pow (h : tower_bound_def_polynomial_tower_bound_algebra y e a) (h' : Poly y e' b) : tower_bound_def_polynomial_tower_bound_algebra y (e + e') (a ^ b) :=
  ((Nat.pow_le_pow_left h b).trans_eq (pow_mul _ _ _).symm).trans (Poly.mul (y := y) le_rfl h').log_level_pow_two
theorem tower_bound_def_polynomial_tower_bound_algebra.computable_factorial_computable_function_closure_5 (h : Poly y e a) : tower_bound_def_polynomial_tower_bound_algebra y (e + e) a.factorial := (Nat.factorial_le_pow a).trans (h.poly_implies_tower_bound.pow h)

theorem iterated_bound_estimation (a N d : ℕ) :
    constructed_bound tower_double_exp_bound.auxiliary_bound_gaussian_theta_transformations combined_degree_bound_bounded_height_framework (transformed_triple_function_via_composition cubic_bound_function) a N d ≤ 2 ^ (a + N + d + 2) ^ 16000 := by
  have var : ∀ {x}, x ≤ a + N + d → Poly (a + N + d) 1 x := fun h => by rw [Poly, pow_one]; omega
  have ha := var (x := a) (by omega)
  have hN := var (x := N) (by omega)
  have hd := var (x := d) (by omega)
  have idempotent_commutes_with_a := ha.poly_implies_tower_bound
  have denominator_bound_bound_expression_positivity := hN.poly_implies_tower_bound
  have finset_product_norm_ratio := hd.poly_implies_tower_bound
  generalize a + N + d = y at ha hN hd idempotent_commutes_with_a denominator_bound_bound_expression_positivity finset_product_norm_ratio ⊢
  have h : Poly y 190 (combined_degree_bound_bounded_height_framework (bound_scaled_by_degree a N d)) ∧ tower_bound_def_polynomial_tower_bound_algebra y 100 (transformed_triple_function_via_composition cubic_bound_function a N d) := by
    delta combined_degree_bound_bounded_height_framework mixed_degree_bound_bounded_height_framework quintic_degree_bound_bounded_height_framework cubic_degree_bound_bounded_height_framework bound_scaled_by_degree bound_upper_root_height_bounds_3 transformed_triple_function_via_composition combined_degree_bound_root_height_bounds_3 combined_height_function composite_bound_param_root_height_bounds_3 combined_counting_function composite_degree_bound_root_height_bounds_3 helper_nat_expression dim_bound_linear_scaled
      degree_bound_formula_root_height_bounds_3_3 cubic_bound_function degree_bound_param shift_bound_param degree_count_formula dimension_bound_upper house_bound_coefficient_root_height_bounds_3 dimension_bound_lower
      bound_intermediate spectral_decomposition_core
    refine ⟨?_, ?_⟩
    all_goals
      first | with_reducible apply Poly.mono | with_reducible apply tower_bound_def_polynomial_tower_bound_algebra.mono
      case h =>
        repeat' with_reducible first
          | assumption | apply Poly.add | apply Poly.mul | apply Poly.sub_2 | apply Poly.pow | apply tower_bound_def_polynomial_tower_bound_algebra.add
          | apply tower_bound_def_polynomial_tower_bound_algebra.mul | apply tower_bound_def_polynomial_tower_bound_algebra.sub_2 | apply tower_bound_def_polynomial_tower_bound_algebra.pow | apply tower_bound_def_polynomial_tower_bound_algebra.computable_factorial_computable_function_closure_5 | apply Poly.poly_implies_tower_bound
          | exact Poly.const 1 (by decide) | exact Poly.const 3 (by decide) | exact Poly.const 7 (by decide)
      decide
  have hB : tower_bound_def_polynomial_tower_bound_algebra y _ (tower_double_exp_bound.auxiliary_bound_gaussian_theta_transformations (combined_degree_bound_bounded_height_framework (bound_scaled_by_degree a N d))) := (h.1.add (Poly.const 1 le_rfl)).pow.log_level_pow_two
  have one : tower_bound_def_polynomial_tower_bound_algebra y 1 1 := (Poly.const 1 one_le_two).poly_implies_tower_bound
  exact (h.2.mul ((hB.add ((hB.add one).mul h.1.poly_implies_tower_bound)).add one)).mono (by norm_num)

end bounded_height_framework.D.growth_bound_monotonicity

namespace bounded_height_framework.D

theorem minkowski_lower_bound_witness : explicit_root_height_bound fun a N d => 2 ^ (a + N + d + 2) ^ 16000 :=
  fun a N d F _ _ hF G α β lam hD s t hst =>
    (constructed_bound_satisfies tower_double_exp_bound.tower_bound_satisfies_finite_type_property_tower_double_exp_bound oracle_property_combined_degree_bound_relation (transformed_preserves_property cubic_bound_satisfies_requirements) p_adic_criterion_hypothesis_root_height_bounds_3_3 multi_ring_hom_criterion_proof a N d F hF G α β lam hD s t
      hst).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (growth_bound_monotonicity.iterated_bound_estimation a N d)) (by
        have h₀ : ∀ x : F, 0 ≤ diophantine_approximation_height_bounds.ht x := fun x => div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
        have h₁ : 0 ≤ polynomial_in_X_height G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h₀ _
        have h₂ : 0 ≤ height_of_mv_polynomial lam := Finset.sum_nonneg fun _ _ => h₀ _
        have h₃ : 1 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := height_bound_monomial_system.unit_lower_bound F
        linarith [h₀ α, h₀ β]))

end bounded_height_framework.D
