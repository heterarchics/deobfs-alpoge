import Proofs.empty_module_placeholder_2
import Proofs.height_bound_encoding
import Proofs.abelian_variety_torsors

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
    Height Module
  Matrix IsDedekindDomain matrix_quadratic_forms factorial_growth_bounds_and_computability solution_search_encoding

def abelian_variety_classification.auxiliary_nat_computation_def (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b n : ℕ) : ℕ :=
  (b + 1) * factorial_growth_bounds_and_computability.aux_func_final_composite b n (aux_bne_expression b n (composed_bound_function_matrix_quadratic_forms e C b))

namespace abelian_variety_computability

open abelian_variety_classification (auxiliary_nat_computation_def)

def conjecture_composite_statement : Prop := evaluation_continuity_factorization ∧ ∀ e C, (elimination_height_bounds.growth_valuation_discriminant_bounds e C → diophantine_height_bounds (combined_growth_bound_matrix_quadratic_forms e C) ∧
  finite_torsion_bound (iterated_pair_second_component e C) ∧ noetherian_fiberwise_analysis (auxiliary_nat_computation_def e C) ∧ solution_completeness (fun T => finset_with_shifted_params T e C) Exists ∧
    solution_completeness (fun T δ => candidate_finset_from_functions T δ e C) ExistsUnique) ∧ (solution_completeness (fun T => finset_with_shifted_params T e C) fun _ =>
      True) ∧
    (Computable e → Computable₂ C →
      Computable (combined_growth_bound_matrix_quadratic_forms e C) ∧ Computable₂ (iterated_pair_second_component e C) ∧
        Computable₂ (auxiliary_nat_computation_def e C))

end abelian_variety_computability
