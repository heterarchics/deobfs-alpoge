module
public import Proofs.iterative_lattice_bound
public import Proofs.divisibility_algebra

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.dual_extension_main_theorem
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace cubic_lower_bound

theorem cubic_polynomial_lower_bound {a : ℕ} {G G' : ℕ → ℕ} (hS : bounded_height_framework.V.four_distinct_indices.matrix_reduction_step a G G') (g : ℕ) :
    4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := by
  have h_growth_axioms : ∀ b, b ≤ G b := fun b =>
    le_trans (by
      unfold bounded_height_framework.V.four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors
      calc b ≤ a + b + 2 := by omega
        _ = (a + b + 2) ^ 1 := (pow_one _).symm
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) (Nat.one_le_pow _ _ (by omega)))
      (hS.1.2 b)
  have fiber_product_construction : ∀ n b, b ≤ G^[n] b := fun n => Function.id_le_iterate_of_id_le h_growth_axioms n
  have filtered_filtration : G g ≤ G^[9] g := by
    rw [Function.iterate_succ_apply']
    exact hS.1.1 (fiber_product_construction 8 g)
  have h4 : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ (g + 2) ^ 4 := by
    calc 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ 4 * g ^ 3 + 4 * g ^ 2 + 4 * g + (g ^ 4 + 4 * g ^ 3 + 20 * g ^ 2 + 28 * g + 16) :=
          Nat.le_add_right _ _
      _ = (g + 2) ^ 4 := by ring
  have bilinear_form_add_left_pointwise_product_bilinear_shift : (g + 2) ^ 4 ≤ bounded_height_framework.V.four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors a g := by
    unfold bounded_height_framework.V.four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors
    calc (g + 2) ^ 4 ≤ (a + g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (a + g + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
          (by have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2; omega)
  exact h4.trans (bilinear_form_add_left_pointwise_product_bilinear_shift.trans ((hS.1.2 g).trans (filtered_filtration.trans (hS.2 g))))

end cubic_lower_bound

open cubic_lower_bound divisibility_cramer_rule in
theorem holds_iterative_lattice_bound : cubic_lower_bound := by
  intro a G G' hS g σ ν F _ _ _ _ _ ρ x v hcard hρ hT
  have hD : aeval x (wit_jacobian_determinant ρ).det ≠ 0 := by rw [jacobian_det_eval_commutes]; exact hT.2.1
  rw [Fintype.card_sum] at hcard
  have hB : 4 * g ^ 3 + 4 * g ^ 2 + 4 * g ≤ G' g := cubic_polynomial_lower_bound hS g
  have hh : Fintype.card ν * (2 * g + Fintype.card ν) ≤ 3 * g ^ 2 := by
    calc Fintype.card ν * (2 * g + Fintype.card ν) ≤ g * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * g ^ 2 := by ring
  have card_bound_11 : Fintype.card ν * (2 * g + Fintype.card ν) ≤ G' g := by
    refine hh.trans (le_trans ?_ hB)
    calc 3 * g ^ 2 ≤ 3 * g ^ 2 + (4 * g ^ 3 + g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
  refine ⟨fun v' hT' => ?_, fun s l => ⟨_, _, poly_degree_monotone_algebraic_independence_bounding card_bound_11 (cramer_vector_height_bound hρ s l),
    poly_degree_monotone_algebraic_independence_bounding card_bound_11 (jacobian_det_height_bound hρ), hD, cramer_rule_identity hT s l⟩, fun I => ?_⟩
  · funext s l
    exact mul_left_cancel₀ hD ((cramer_rule_identity hT' s l).trans (cramer_rule_identity hT s l).symm)
  by_cases hz : ∃ t, x (I t) = 0
  · obtain ⟨t, ht⟩ := hz
    refine ⟨0, 1, zero_polynomial_satisfies_property _, constant_one_genericity _, by simp, ?_⟩
    rw [map_one, map_zero, one_mul, cauchy_determinant]
    exact Matrix.det_eq_zero_of_column_eq_zero t fun s => by simp [ht]
  push Not at hz
  refine ⟨_, _, poly_degree_monotone_algebraic_independence_bounding ?_ (gheight_matrix_det _ fun s t => cramer_vector_height_bound hρ s (I t)),
    poly_degree_monotone_algebraic_independence_bounding ?_ (height_finset_prod_number_field_approximation_and_witt_vectors Finset.univ _ fun t _ => valuation_mul_ball_containment_transcendence (jacobian_det_height_bound hρ) (degree_of_variable (I t))),
    ?_, generalized_cramer_determinant hT I hz⟩
  · calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + Fintype.card σ) ≤ g * (3 * g ^ 2 + g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + g) + (g ^ 3 + 3 * g ^ 2 + 4 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · rw [Finset.card_univ]
    calc Fintype.card σ * (Fintype.card ν * (2 * g + Fintype.card ν) + 1) ≤ g * (3 * g ^ 2 + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ ≤ g * (3 * g ^ 2 + 1) + (g ^ 3 + 4 * g ^ 2 + 3 * g) := Nat.le_add_right _ _
      _ = 4 * g ^ 3 + 4 * g ^ 2 + 4 * g := by ring
      _ ≤ G' g := hB
  · simp only [map_prod, map_mul, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun t _ => mul_ne_zero hD (hz t)

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.dual_extension_main_theorem
