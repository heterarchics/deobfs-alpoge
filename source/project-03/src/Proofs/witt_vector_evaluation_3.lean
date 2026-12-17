module
public import Proofs.witt_vector_eval_construction

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework

section
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

def sum_type_injection_right_right_right_left (g : index_type_q_r N q (squared_growth_rate_bound N t)) (k : Fin N) (b : Fin (N - 1)) : variable_sum_type N q d (squared_growth_rate_bound N t) :=
  .inr (.inr (.inr (.inl (g, k, b))))

def ring_inverse_power (M : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) := Ring.inverse ((M : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) ^ squared_growth_rate_bound N t)

def extended_witt_vector_construction (M : ℤ) (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t)) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    tree_truncation_data p (Fin (N + 1)) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) :=
  Fin.cases (motive := fun _ => WittVector p (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1))
    (teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.u g, i)) fun k =>
    ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
      (ring_inverse_power p N t M * a b) * teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (case_sum_type.y' g k b, i)

def composed_evaluation_map (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t)) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    tree_truncation_data p (Fin N) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) :=
  tree_truncation_data.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin (N + 1) => power_of_four_bound N q t + 1) (extended_witt_vector_construction p N q d t M i g a)).toRingHom
    (tree_truncation_data.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin N => power_of_four_bound N q t + 1)
        (monomial_witt_polynomial p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N fun k => (g.2 k : ℕ))).toRingHom
      (matrix_witt_vector_evaluation p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (power_of_four_bound N q t) N (inverse_mapped_matrix p N q d σ B i g.1)))

def alternative_witt_vector_construction (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ)
    (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t)) (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    tree_truncation_data p (Fin N) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : variable_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : variable_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
      (inverse_mapped_matrix p N q d σ B i g.1 j k * ring_inverse_power p N t M) *
    ∑ b, WittVector.map (C : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p →+* computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : variable_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
      (a b) * teichm_ller_lift p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (sum_type_injection_right_right_right_left N q d t g k b, i)

def evaluated_composed_witt_vector (σ : Fin d → (R →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (h_lift_growth_bound : Fin d → Fin q) (M M₀ : ℤ) (pair_element : ℕ) (j₁ j₂ : Fin N) (i : Fin d) (g : index_type_q_r N q (squared_growth_rate_bound N t))
    (a : Fin (N - 1) → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) :
    tree_truncation_data p (Fin N) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : case_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1) :=
  tree_truncation_data.map (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : variable_sum_type N q d (squared_growth_rate_bound N t) × Fin d => power_of_four_bound N q t + 1)
      (eval_matrix_witt_vector p N q d t σ B h_lift_growth_bound M M₀ pair_element j₁ j₂ (power_of_four_bound N q t + 1))).toRingHom
    (alternative_witt_vector_construction p N q d t σ B M i g a)
end

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
