import Proofs.galois_fixed_integrality
import Proofs.det_height_valuation
import Proofs.bounded_complex_property
import Proofs.rank_bound_monotonicity

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework.main_hypotheses_bundle_automorphic_transfer_framework_2
open Matrix fast_growing_bounds_algebraic fast_growing_bounds_algebraic.tower_exp_and_integral_bounds

theorem inverse_matrix_entry_bound_automorphism_fixed_points_and_prime_gaps (R n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) (b : growth_param_conditions R) (c : n ≤ R) (h : ∀ i j, vanishing_ideal_cone_geometry R (P i j)) :
    vanishing_ideal_cone_geometry (A 9 R) P.det⁻¹ ∧ ∀ i j, vanishing_ideal_cone_geometry (A 9 R) (P⁻¹ i j) := by
  have t : 2 ≤ R := le_trans (by norm_num) b
  have c' : Fintype.card (Fin n) ≤ R := by simpa using c
  have hd : vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[12] R) P.det := fast_growing_bounds_algebraic.K.filtration_structure_filtration_weight_decomposition.det_algebraic_bound t c' h
  have hadj : ∀ i j, vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[12] R) (P.adjugate i j) := by
    intro i j
    rw [Matrix.adjugate_apply]
    refine fast_growing_bounds_algebraic.K.filtration_structure_filtration_weight_decomposition.det_algebraic_bound t c' fun k l => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · simpa using alpha_k_is_integer (K := ℂ) (c := 1) (R := R) (by norm_num; omega) (by omega)
      · simpa using alpha_k_is_integer (K := ℂ) (c := 0) (R := R) (by norm_num) (by omega)
    · exact h _ _
  have up : nat_poly_bound_growth_bound_predicates^[16] R ≤ A 9 R := (iterated_map_bound_bounded_k b).trans (tower_index_monotone (by norm_num) R)
  have up' : nat_poly_bound_growth_bound_predicates^[12] R ≤ A 9 R := (subring_monotonicity (by norm_num) R).trans up
  refine ⟨fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.denominator_monotone (fast_growing_bounds_algebraic.K.dependence_transfer.property_preserved_under_inverse hd) up', fun i j => ?_⟩
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  have m := set_closed_under_mul_representation_galois_scaled_hom (fast_growing_bounds_algebraic.K.dependence_transfer.property_preserved_under_inverse hd) (hadj i j) (t.trans (R_le_iterated_F 12 R))
  rw [← Function.iterate_add_apply] at m
  exact fast_growing_bounds_algebraic.tower_exp_and_integral_bounds.denominator_monotone m up

theorem trivial_matrix_inverse_integrality : matrix_inverse_integrality := fun R n P b c h => inverse_matrix_entry_bound_automorphism_fixed_points_and_prime_gaps R n P b c h

end fast_growing_bounds_algebraic.bounded_field_degree_framework.main_hypotheses_bundle_automorphic_transfer_framework_2
