module
public import Proofs.resultant_height_bounds
public import Proofs.separable_poly_approximation
public import Proofs.computable_height_bound_params
public import Proofs.factorial_tower_bounds
public import Mathlib.Computability.Partrec

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial

def equidistribution_bound_property_computable_height_bound_parameters (C : ℕ → ℕ → ℕ → ℕ) (A : ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → ∀ X : ℕ, |(count_kfree_evals f k X : ℝ) - dirichlet_series_root_count f k * X| ≤
      (C f.natDegree H k : ℝ) * (X : ℝ) ^ (1 - epsilon_bound_squarefree_value_density_3 f.natDegree (A f.natDegree) / 2)

def auxiliary_T_evaluation (T : ℕ → ℕ → ℕ) (r : ℕ) : ℕ := T (3 * r + 1) 3

def composite_bound_function_computable_height_bound_parameters (T : ℕ → ℕ → ℕ) (r H k : ℕ) : ℕ :=
  composed_approximation_constant composite_bound_param_computable_height_bound_parameters composite_bound_computable_height_bound_parameters r H k (auxiliary_T_evaluation T r)

def primitive_recursive_operations : Prop :=
  Computable fun x : ℕ × ℕ × ℕ × ℕ × ℕ => composite_bound_computable_height_bound_parameters x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

def computability_computable_height_bound_parameters_3 : Prop := Computable fun x : ℕ × ℕ × ℕ => composite_bound_param_computable_height_bound_parameters x.1 x.2.1 x.2.2

def computability_projections : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T → Computable fun x : ℕ × ℕ × ℕ => composite_bound_function_computable_height_bound_parameters T x.1 x.2.1 x.2.2

def T_derived_computability : Prop :=
  ∀ T : ℕ → ℕ → ℕ, Computable₂ T → Computable₂ (resultant_bound_coeff T) ∧ Computable (auxiliary_T_evaluation T)

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
