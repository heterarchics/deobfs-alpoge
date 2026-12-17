import Proofs.diophantine_approximation_bounds_5
import Proofs.diophantine_approximation_12

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.Ab.H
export almost_complex_lattice_automorphic.conjecture_hypothesis_coercions (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar null_space_span_bound_patching_and_fixed_points structure_ambient_group_axioms theta_function_properties_trace_identities_and_valuation_bounds definable_lattice_transfer quadratic_form_bound_under_symplectic_action_matrix_determinant_diophantine_approximation submodule_membership_bound_matrix_determinant_diophantine_approximation def_conjecture_hypothesis_coercions_4 bounded_skew_adjoint_approximation height_bound_sum_elim embedding_data_multivariate_system_framework analytic_set_structure nonvanishing_scalar_existence homogeneous_polynomial_division inductive_span_step uniform_span_bound compatible_family_truncated_gauge_approximation linear_independent_span_extension galois_conjugate_height_transfer existence_of_galois_span_family linear_independence_span_bound)
open Matrix Complex almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity
open W (commutant_of_lie_element over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by root_system_parameters section_data multiplicative_submultiplicative symplectic_structure height_growth_structure nonvanishing_up_to_scalar bounded_integral_element_conjecture_hypothesis_coercions)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level)
open matrix_quadratic_form_bounds (triplet_structure matrix_over chain_threshold_structure)
open NormedSpace (exp)
section
variable {κ κ' : Type} {β β' : ℝ} {x : κ → ℂ} {x' : κ' → ℂ}
theorem bounded_family_power_scaling (h : nonvanishing_up_to_scalar β x) (k : ℕ) (l : k * β ≤ β') (n : x' ≠ 0) (e : ∀ i, ∃ j, x' i = x j ^ k) : nonvanishing_up_to_scalar β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨n, s ^ k, pow_ne_zero _ s0, fun i => (e i).elim fun j q => by rw [q, ← mul_pow]; exact conjecture_hypothesis_coercions.P.mono (conjecture_hypothesis_coercions.P.pow (a j) k) l⟩
theorem bounded_family_scalar_rescaling (h : nonvanishing_up_to_scalar β x) (l : β ≤ β') {x' : κ → ℂ} {c c' : ℂ} (c0 : c ≠ 0) (c1 : c' ≠ 0) (e : ∀ i, c * x i = c' * x' i) : nonvanishing_up_to_scalar β' x' :=
  let ⟨s, s0, a⟩ := h.2
  ⟨fun z => h.1 (funext fun i => (mul_eq_zero.1 ((e i).trans (by simp [z]))).resolve_left c0), s / c * c',
    mul_ne_zero (div_ne_zero s0 c0) c1, fun i => by rw [mul_assoc, ← e, ← mul_assoc, div_mul_cancel₀ _ c0]; exact conjecture_hypothesis_coercions.P.mono (a i) l⟩
end
variable {D H : data_bundle_almost_complex_lattice_automorphic} {l l' : sq_matrix D.n ℚ} {y z : vec_2 D.n ℝ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {γ : gl_int D.n}
  {t : sq_matrix D.n ℚ} {B B' : ℕ}

end almost_complex_lattice_automorphic.descent_approximation_framework.Ab.H
