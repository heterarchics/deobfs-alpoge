import Proofs.witt_vector_evaluation_2

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def index_injection_right_right_right_left (g : Fin q) (k : Fin N) (b : Fin (N - 1)) : variable_type_height_and_lattice_definitions N q d :=
  .inr (.inr (.inr (.inl (g, k, b))))

def witt_vector_power_inverse (M : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) :=
  Ring.inverse ((M : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ linear_in_derived_param N q t)

def matrix_entry_definition (M : ℤ) (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    witt_vector_family p (Fin N) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) := fun k =>
    ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d =>
        squared_base_times_linear_param N q t + 1)
      (witt_vector_power_inverse p N q t M * a b) * teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.y' g k b, i)

def mapped_matrix_construction (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    witt_vector_family p (Fin N) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) :=
  witt_vector_family.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => squared_base_times_linear_param N q t + 1) fun k =>
      teichm_ller_lift p (fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_type_injections.u g k, i) ^ linear_in_derived_param N q t *
        matrix_entry_definition p N q d t M i g a k).toRingHom
    (matrix_witt_vector_eval p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (squared_base_times_linear_param N q t) N (inverse_matrix_witt_map p N q d σ B i g))

def alternative_matrix_entry (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    witt_vector_family p (Fin N) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : variable_type_height_and_lattice_definitions N q d × Fin d => squared_base_times_linear_param N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ :
      variable_type_height_and_lattice_definitions N q d × Fin d => squared_base_times_linear_param N q t + 1)
      (inverse_matrix_witt_map p N q d σ B i g j k * witt_vector_power_inverse p N q t M) *
    ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : variable_type_height_and_lattice_definitions N q d × Fin d =>
        squared_base_times_linear_param N q t + 1)
      (a b) * teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (index_injection_right_right_right_left N q d g k b, i)

def evaluation_mapped_construction (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    witt_vector_family p (Fin N) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : index_type_injections N q d × Fin d => squared_base_times_linear_param N q t + 1) :=
  witt_vector_family.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : variable_type_height_and_lattice_definitions N q d × Fin d => squared_base_times_linear_param N q t + 1)
      (eval_witt_vector_polynomial_map p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (squared_base_times_linear_param N q t + 1))).toRingHom
    (alternative_matrix_entry p N q d t σ B M i g a)
end

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds.witt_vector_filtration_2
