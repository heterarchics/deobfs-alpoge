import Proofs.determinant_embedding_identities
import Proofs.growth_bound_predicates_2
import Proofs.diophantine_approx_transfer_2
import Proofs.diophantine_bounded_representation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
open Matrix Complex almost_complex_lattice_automorphic.L
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix extract_row_from_torus toR omega_is_good int_matrix_to_real_matrix_quadratic_form_bounds anti_commutes_with_J conjugate_tau period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma)
open matrix_quadratic_form_bounds.torus_fourier_theta_series (real_cast_bound_at_level)
open W (bounded_integral_element_conjecture_hypothesis_coercions nonvanishing_up_to_scalar symplectic_structure over_morphism_component_properties integrality_conditions_main section_data irreducibility_and_nonzero denominators_bounded_by)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up proj_second_component integer_cast_bound_at_level)
open good_tuple_structure_polynomial_representation_and_determinant_solvers (special_theta_set)
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B : ℕ} {q : ℚ} {l : sq_matrix D.n ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x y : vec_2 D.n ℝ} {B₀ : period_domain_seminorm_axiom_bundle D.L D.y₀}
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]
end
section
variable (h : transfer_structure_embedding_tower_proportionality D l r τ B q) (hB : matrix_factorization_of_submodule D.L D.y₀ D.y₀ B₀) {𝒥 : vec_2 D.n ℝ → ℂ} {p b : ℕ} {C : ℂ} (P : hermitian_complex_structure l τ B₀ p b 𝒥 C)
  (hy : y ∈ symplectic_structure D (over_morphism_component_properties l))
include hB
include P hy
end
theorem opaque_main_result_conclusion (k : domain_regular_axiom) (gamma_existence_2 : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.self_referential_property) (nu : metric_dominations_property) (combine_tori : polynomial_bound_property_matrix_determinant_diophantine_approximation_2) (scalar_mul_preserves_valuation : bounded_integer_orthogonality_property) (sp : hypothesis_dim12_skew_alg) (coefficient_true_branch : hypothesis_c_matrix_determinant_diophantine_approximation) (trace_norm_lt_one_implies_x_small : hypothesis_eigenvalue_fixed_point) : descent_approximation_framework.def_descent_approximation_framework_4 := fun n g =>
  ⟨1, one_pos, fun D l r τ B q p b 𝒥 C n1 s1 h a _ C0 e => by
    rw [one_mul, one_mul, pow_one]
    refine ⟨⟨a, jet_implies h k⟩, ⟨C, C0, e⟩, fun γ m δ c1 c2 abs_le_one_cases x hx => ?_⟩
    replace h := bound_monotone_in_parameter_diophantine_bounded_representation h (Nat.le_add_right B (transpose_relation D.L ℤ).det.natAbs)
    have matrix_right_inverse : |(transpose_relation D.L ℤ).det| ≤ (B + (transpose_relation D.L ℤ).det.natAbs : ℕ) := by push_cast; omega
    obtain ⟨B₀, hB⟩ := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.param_matrix (D := D)
    obtain ⟨C', P⟩ := bounded_ratio_witness h hB k a C0 e
    obtain ⟨y, hy, Z, -, s⟩ := (bounded_element_existence_diophantine_bounded_representation coefficient_true_branch trace_norm_lt_one_implies_x_small n g q).choose_spec_2 D l r τ _ n1 s1 matrix_right_inverse h x hx
    obtain ⟨_, _, _, -, t⟩ := (diagonalization_iteration_step gamma_existence_2 nu combine_tori scalar_mul_preserves_valuation sp n g q).choose_spec_2 D l r τ _ n1 s1 matrix_right_inverse h
    obtain ⟨_, _, -, t1, t2⟩ := (t Z _ le_rfl).2 y hy s
    exact box_eqv h hB P hy t1.1 t2.1 ⟨(γ, δ), m, c1, c2, abs_le_one_cases⟩ hx⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.R
