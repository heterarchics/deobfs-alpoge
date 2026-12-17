import Proofs.diophantine_height_bounds_3
import Proofs.parametrization_height_bounds
import Proofs.root_height_degree_bounds
import Proofs.variable_index_bounds
import Proofs.root_height_bound
import Proofs.number_field_degree_bounds

namespace multivariate_polynomial_homogeneous.counting_degree_bounds
open bounded_height_framework
open D E

def cubic_bound_function_definition : ℕ → ℕ → ℕ → ℕ := heights_valuations_kahler.compose_weighted_eval_height_function heights_valuations_kahler.cubic_bound_function
def degree_bound_function_definition (a N d : ℕ) : ℕ := number_field_height_witt.combined_degree_bound_number_field_height_witt (heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization
    a N d)

end multivariate_polynomial_homogeneous.counting_degree_bounds

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds
open bounded_height_framework
open E entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

section Field
open NumberField Polynomial D
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

def good_constant_property (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (a N d J₀ Q : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F), matrix_step_function_data_structure a N G α β lam →
  ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
    ((c a N d * (Q + 1) : ℕ) : ℝ) * heights_valuations_kahler.height_bound_constant_root_height_bound_homogenization G α β lam < diophantine_approximation_height_bounds.ht t → (J₀ : ℝ) ≤
        diophantine_approximation_height_bounds.ht t →
    ∃ (J : ℝ) (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) (m0 : 𝓞 F) (z : Fin 5 → 𝓞 F) (h_index_construction : ℝ) (M : ℤ),
      (J₀ : ℝ) ≤ J ∧ Q * (1 + Real.log |(discr F : ℝ)|) ≤ J ∧ 0 ≤ h_index_construction ∧
      (∀ l, Real.log (max 1 (house (z l : F))) ≤ h_index_construction * heights_valuations_kahler.weight_vector_root_height_bound_homogenization a l * J ∧ h_index_construction *
          heights_valuations_kahler.weight_vector_root_height_bound_homogenization a l ≤ 1 / 5) ∧
      (∀ i, (heights_valuations_kahler.pair_of_polynomials index_type_b_index_type_construction m0 i).totalDegree ≤ heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d ∧
        (∀ m, Q * Real.log (max 1 (house (((heights_valuations_kahler.pair_of_polynomials index_type_b_index_type_construction m0 i).coeff m : 𝓞 F) : F))) ≤
            J) ∧
        MvPolynomial.eval z (heights_valuations_kahler.pair_of_polynomials index_type_b_index_type_construction m0 i) = 0) ∧
      negation_vector (Algebra.norm ℤ (z 0)) ≤ J / 5 ∧
      (d * heights_valuations_kahler.expanded_degree_bound a N * h_index_construction : ℝ) + 1 / heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d ≤
          (heights_valuations_kahler.expanded_degree_bound a N + 1 : ℕ) * (negation_vector (Algebra.norm ℤ (z 0)) / J) ∧
      M ≠ 0 ∧ negation_vector M ≤ heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d * J ∧
      ∀ (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ¬ (p : ℤ) ∣ M →
          heights_valuations_kahler.total_degree_bound_root_height_bound_homogenization a N d < p →
        ∃ (α' β' : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (h_poly_witness : analytic_growth_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), heights_valuations_kahler.monic_homogeneous_coeff_structure a N (index_type_b_index_type_construction.map
            (MvPolynomial.map σ)) ∧
          heights_valuations_kahler.irreducible_polynomial_factorization_bound a N ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map
              heights_valuations_kahler.witt_constant_coeff_ring_hom)) α' β' h_poly_witness ∧
          MvPolynomial.eval ![0, 1] (project_x ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map
              heights_valuations_kahler.witt_constant_coeff_ring_hom))
            (derivative ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map
                heights_valuations_kahler.witt_constant_coeff_ring_hom)))) ≠ 0 ∧
          MvPolynomial.eval ![heights_valuations_kahler.witt_constant_coeff_ring_hom (σ (z 0)), heights_valuations_kahler.witt_constant_coeff_ring_hom (σ (z 2))]
            (project_x ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map heights_valuations_kahler.witt_constant_coeff_ring_hom))
              (derivative ((index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map
                  heights_valuations_kahler.witt_constant_coeff_ring_hom)))) ≠ 0 ∧
          heights_valuations_kahler.witt_constant_coeff_ring_hom (σ (z 0)) ≠ 0 ∧ heights_valuations_kahler.witt_constant_coeff_ring_hom (σ m0) ≠ 0 ∧
          ∀ q, MvPolynomial.eval
              (fun l => σ (z l)) (heights_valuations_kahler.pair_of_polynomials (index_type_b_index_type_construction.map (MvPolynomial.map σ)) (σ m0) q) = 0

end Field

section parameter_constraints_structure_lattice_approximation_construction
def size_exponential_bound : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → degree_bound_function_definition a N d ≤
    (15 * a * N * d) ^ 36 ∧
  48 * d + 56 ≤ witt_vector_weight_filtrations.large_threshold_bounds_group (degree_bound_function_definition a N d) ∧
      2 * witt_vector_weight_filtrations.large_threshold_bounds_group (degree_bound_function_definition a N d) + 2 ≤ (15 * a * N * d) ^ 288
def auxiliary_bound_properties : Prop := ∀ a N d : ℕ, 1 ≤ a → 2 ≤ N → 1 ≤ d → cubic_bound_function_definition a N d ≤
    (15 * a * N * d) ^ 40
end parameter_constraints_structure_lattice_approximation_construction

end multivariate_polynomial_homogeneous.counting_degree_bounds
