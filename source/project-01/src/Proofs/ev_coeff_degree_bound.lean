import Proofs.filtration_data_infrastructure

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField number_field_data bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace ev_coeff_nat_abs_bound

theorem ev_coeff_nat_abs_le_one (e : ℕ) (k : Unit) (i : Fin e) : (padic_matrix_height_bounds.ev 0 e k i).natAbs ≤ 1 := by
  rw [padic_matrix_height_bounds.ev_proj_commutes]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']

end ev_coeff_nat_abs_bound

theorem degree_subadditivity_under_map_implies_degree_bound : ∀ (_ : bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.degree_subtract_image_bound), degree_subadditivity_under_map := by
  intro h_degree_bound_56 A e S hS
  have h := h_degree_bound_56 A (padic_matrix_height_bounds.ev 0 e) S 1 hS one_ne_zero (ev_coeff_nat_abs_bound.ev_coeff_nat_abs_le_one e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit, Fintype.card_fin] at h
  linarith

end bounded_height_framework_2.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_theorems
