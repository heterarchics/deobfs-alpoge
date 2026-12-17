import Proofs.semiabelian_le_bound
import Proofs.lie_algebra_approximation
import Proofs.matrix_cover_decomp

set_option autoImplicit false
noncomputable section
namespace good_triples_height.S
open matrix_quadratic_form_bounds theta_series_lie_algebra theta_series_lie_algebra.lie_algebra_polynomial_separation
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness Le)
attribute [local irreducible] approximation_growth_bounds.E approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness

theorem eight_times_le_E1 {g R : ℕ} (hR : growth_param_conditions R) (h : g ≤ R) : matrix_quadratic_form_bounds.N.truncated_composition_in_kernel g ≤ E 1 R := by
  have a : Le 0 R g := .le_of_le_R h
  have n : ∀ a, a ≤ 9 → Le 0 R a := fun a h => .self_2 (by omega)
  have n1 := n 1 (by omega)
  have shift_two := n 2 (by omega)
  exact approximation_growth_bounds.le_one_of_le_enum hR ((filter_mul_step shift_two (filter_mul_step (filter_mul_step (proj_omega_action (ad a n1) shift_two) (proj_omega_action (n 4 (by omega)) a))
    (ad (proj_omega_action (ad shift_two (filter_mul_step (filter_mul_step shift_two (proj_omega_action a shift_two)) (proj_omega_action shift_two a))) a) n1))).mono (by norm_num))

theorem opaque_implication_exponential_bound_arithmetic (fin_n_vector : matrix_quadratic_form_bounds.N.reduction_main_conjunction) (h : lie_algebra_dual_basis_bound) : main_spec_existence := fun g M lv r R amf_construction => by
  have hR : growth_param_conditions R := (lv.product_with_multiplier.E 95).mono amf_construction.1
  have hg : g ≤ R := (Nat.le_add_right _ _).trans amf_construction.2
  obtain ⟨e, e1, e2⟩ := h g r (1 / matrix_quadratic_form_bounds.N.truncated_composition_in_kernel g) (by unfold matrix_quadratic_form_bounds.N.truncated_composition_in_kernel; positivity) (E 1 R) (hR.E 1) (approximation_growth_bounds.le_R_implies_le_E 1 hg)
    (approximation_growth_bounds.le_R_implies_le_E 1 ((Nat.le_add_left _ _).trans amf_construction.2)) (by rw [one_div, inv_inv]; exact Nat.cast_le.2 (eight_times_le_E1 hR hg))
  rw [approximation_growth_bounds.E_add_cancel] at e1
  refine ⟨e, e1.trans (approximation_growth_bounds.E_mono_left (by norm_num) R), fun 𝔥 T N a b c => ?_⟩
  obtain ⟨H, _, d1, d2, -⟩ := e2 𝔥 T N ⟨a.1, (fin_n_vector g).2 _ a.2.1, a.2.2⟩ b c
  exact ⟨H, fun k i j => (d1 k i j).1, d2⟩

theorem implies_group_representation_bounds_2 (f : approximation_growth_bounds.symplectic_structure) (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (fin_n_vector : matrix_quadratic_form_bounds.N.reduction_main_conjunction) (gl_int_to_matrix_R : main_prop_statement_good_triples_height) (cn : analytic_continuation_principle_good_triples_height) (al : spectral_and_dimension_conditions 6)
    (ms : lie_algebra_dual_basis_bound) : bounded_counting_condition := main_result_exponential_bound_arithmetic f G l b fin_n_vector gl_int_to_matrix_R cn (fun g M h r 𝔲 D => (al g M h r 𝔲 D).1) (opaque_implication_exponential_bound_arithmetic fin_n_vector ms)

end good_triples_height.S
