module
public import Proofs.exponent_growth_bound
public import Proofs.iterate_bound_computability
public import Proofs.monotone_bound_growth
public import Proofs.uniform_bound_mono
import all Proofs.uniform_bound_mono

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private theorem iterated_bound_estimation {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (g d : ℕ) :
    iterated_99_composition^[4] G (g + d) * G^[30] (g + d) * ((degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g).factorial + 1) ≤ iterated_99_composition^[6] G (g + d) := by
  have hH := hG.iterate_f_omega_is_fast_growing 5
  have h1 : iterated_99_composition^[4] G (g + d) ≤ (iterated_99_composition^[5] G)^[1] (g + d) := by
    rw [Function.iterate_one]
    exact hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 4) (le_refl _) (by norm_num)
  have h2 : G^[30] (g + d) ≤ (iterated_99_composition^[5] G)^[1] (g + d) := by
    have h0 : G^[30] (g + d) ≤ iterated_99_composition G (g + d) := hG.bounded_iterate_implies_one_step (n := 30) (by norm_num) (le_refl _)
    rw [Function.iterate_one]
    exact hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) (h0.trans_eq (by rw [Function.iterate_one])) (by norm_num)
  have h3 := hH.iterate_succ_strict_growth (hH.factorial_le_iterate_succ_iterate_growth_coefficient (degree_bound_polynomial_iterate_upper_bound hH (hH.weight_dominate 0 (Nat.le_add_right g d))))
  exact hG.bounded_composite_iterate_bound (by norm_num) (hH.dual_scalar_mul_le (hH.up (hH.dual_scalar_mul_le h1 h2) (by norm_num)) h3)

theorem divisibility_property_of_iterated_G {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (h : growth_bound_condition_linear_recurrence_and_polynomial_bounds G) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    bounded_relation_property_linear_recurrence_and_polynomial_bounds g d (iterated_99_composition^[6] G (g + d) : ℕ) := by
  intro F _ _ hd K L _ _ _ _ _ _ _ _ _ _ hgen S hS
  obtain ⟨S', h_eq_9, term_dpdddv, hsize⟩ := conductor_enlargement_bound (degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g) S
  obtain ⟨x, hx, r, J, e, he⟩ :=
    transcendental_element_existence_linear_recurrence_and_polynomial_bounds hg F hd K L hgen S' fun l hl => hS l fun h => hl (h_eq_9 h)
  obtain ⟨e', coroot_commutes_with_other_e⟩ := h.exponent_bound_growth_step (X := geometric_setup_linear_recurrence_and_polynomial_bounds.mk F K L hd hgen x hx S' r) (i := 0) hG hg
    (Nat.le_add_right g d) (Nat.le_add_left d g) term_dpdddv ⟨J, e, he⟩
  have pm_intertwining : exists_bounded_irreducible_poly F K (8 * g - 8)
      ((iterated_99_composition^[4] G (g + d) : ℕ) * max 1 ((G^[30] (g + d) : ℕ) * conductor_bound F S')) :=
    coroot_commutes_with_other_e.tobounded_generation_structure.bound_from_iterated_growth hG hg (Nat.le_add_right g d) (Nat.le_add_left d g)
  refine pm_intertwining.mono ?_
  have h1 := conductor_lower_bound_one S'
  have h2 := conductor_lower_bound_one S
  have hC : (1 : ℝ) ≤ (G^[30] (g + d) : ℕ) := by exact_mod_cast hG.lam_ge_1 (i := 29)
  have nonvanishing_log_representation : 1 + Real.log (degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g).factorial ≤ (((degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g).factorial + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) (degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g).factorial)]
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le hC h1)]
  calc ((iterated_99_composition^[4] G (g + d) : ℕ) : ℝ) * ((G^[30] (g + d) : ℕ) * conductor_bound F S')
      ≤ (iterated_99_composition^[4] G (g + d) : ℕ) * ((G^[30] (g + d) : ℕ) *
          ((((degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g).factorial + 1 : ℕ) : ℝ) * conductor_bound F S)) := by
        gcongr
        exact hsize.trans (mul_le_mul_of_nonneg_right nonvanishing_log_representation (by linarith))
    _ = ((iterated_99_composition^[4] G (g + d) * G^[30] (g + d) * ((degree_bound_polynomial_linear_recurrence_and_polynomial_bounds g).factorial + 1) : ℕ) : ℝ) * conductor_bound F S := by
        push_cast
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (iterated_bound_estimation hG g d)) (by linarith)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
