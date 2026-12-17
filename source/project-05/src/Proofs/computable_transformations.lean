module
public import Proofs.height_bound_exponential
public import Proofs.separable_prime_power_cond
public import Proofs.computable_height_bounds
public import Proofs.resultant_bezout_bounds
public import Proofs.computable_approximation_components

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

theorem computable_transformations_exist (hF : epsilon_bound_algebraic_identity) (hB : main_conjunction) (hS : composite_approximation_error_bound_computable_height_bound_parameters) {T : ℕ → ℕ → ℕ}
    (hT : height_lower_bound_property_def T) : equidistribution_bound_property_computable_height_bound_parameters (composite_bound_function_computable_height_bound_parameters T) (auxiliary_T_evaluation T) := by
  intro f H k hsep hr hH hk X
  have hA := hT (3 * f.natDegree + 1) 3 (by omega)
  have h4 : 1 / (((3 : ℕ) : ℝ) + 1) = (1 / 4 : ℝ) := by norm_num
  rw [h4] at hA
  exact hF composite_bound_param_computable_height_bound_parameters composite_bound_computable_height_bound_parameters hB hS f H k _ hsep hr hH hk hA X

theorem computable_transformations (hF : computability_projections) (hM : T_derived_computability)
    {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => exponential_bound_base_equal_sums_powers_main T x.1 x.2.1 x.2.2) ∧ Computable₂ (resultant_bound_coeff T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => composite_bound_function_computable_height_bound_parameters T x.1 x.2.1 x.2.2) ∧ Computable (auxiliary_T_evaluation T) :=
  ⟨(all_components_computable hT).1, (hM T hT).1, hF T hT, (hM T hT).2⟩

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
