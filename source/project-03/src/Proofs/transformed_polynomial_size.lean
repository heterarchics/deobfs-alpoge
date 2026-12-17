module
public import Proofs.polynomial_size_bounds
public import Proofs.bounded_model_cocycle
public import Proofs.iterate_bound_computability

@[expose] public section

noncomputable section

open NumberField Polynomial
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

theorem size_bound_after_transformation {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {b n r : ℕ}
    (hn : n ≤ b) (hr : r ≤ b) {E : F[X][Y]} (hE : (make_size_from_height_scaled F J).half_module.size E ≤ b) :
    (make_size_from_height_scaled F J).poly_height_instance.size (iterated_composition r (reversed_polynomial r (discriminant_resultant_linear_recurrence_and_polynomial_bounds n E))) ≤ iterated_99_composition^[2] G b ∧
      ∀ a, (make_size_from_height_scaled F J).size (iterated_eval_sequence r (reversed_polynomial r (discriminant_resultant_linear_recurrence_and_polynomial_bounds n E)) a) ≤ iterated_99_composition^[2] G b := by
  have hd : (make_size_from_height_scaled F J).poly_height_instance.size (discriminant_resultant_linear_recurrence_and_polynomial_bounds n E) ≤ G^[9] b :=
    (make_size_from_height_scaled F J).bivariate_poly_size_bound_monomial_size_bound_group hG (hG.weight_dominate 0 hn) hE
  have hm : (make_size_from_height_scaled F J).poly_height_instance.size (reversed_polynomial r (discriminant_resultant_linear_recurrence_and_polynomial_bounds n E)) ≤ G^[9 + 8] b :=
    size_bound_of_power_operation hG (hG.weight_dominate 9 hr) hd
  have hH : good_function_structure_probabilistic_independence_bounds (iterated_99_composition^[1] G) := hG.iterate_f_omega_is_fast_growing 1
  have hm' : (make_size_from_height_scaled F J).poly_height_instance.size (reversed_polynomial r (discriminant_resultant_linear_recurrence_and_polynomial_bounds n E)) ≤ (iterated_99_composition^[1] G)^[1] b :=
    hG.bounded_iterate_implies_one_step (by norm_num) hm
  have hr' : r ≤ (iterated_99_composition^[1] G)^[1] b := hH.weight_dominate 1 hr
  obtain ⟨h₁, h₂⟩ := subadditive_monotone_functional.iterated_construction_uniform_bound (make_size_from_height_scaled F J) hG size_inv_nat_le hr' hm'
  have bound_monotone_exponent : ∀ {x : ℕ}, x ≤ iterated_99_composition G ((iterated_99_composition^[1] G)^[1] b) → x ≤ iterated_99_composition^[2] G b := fun hx =>
    hG.bounded_composite_iterate_bound (k := 1) (n := 2) (by norm_num) (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 1) (l := 1) (i := 1) le_rfl hx)
  exact ⟨bound_monotone_exponent h₁, fun a => bound_monotone_exponent (h₂ a)⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
