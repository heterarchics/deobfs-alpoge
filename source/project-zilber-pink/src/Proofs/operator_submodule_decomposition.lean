module
public import Proofs.witt_matrix_existence

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.witt_approximation_core
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

def differential_shift_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) (I : spanning_communicator_condition (const_fin_fun 2 (m + 1))),
    P ∈ intersection_submodule_height_bound_framework_4 p K m θ r l T s → 2 * (m + 1) * degree_2 p 1 I ≤ T → D p K I P ∈ intersection_submodule_height_bound_framework_4 p K m θ r l T (s + 1)

def ghost_component_weight : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (r : ℕ) (l T s : ℝ)
    (P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))), P ∈ intersection_submodule_height_bound_framework_4 p K m θ r l T s → P ≠ 0 →
    ∃ (P₁ : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) (γ : ℝ), P₁ ≠ 0 ∧ P₁ ∈ intersection_submodule_height_bound_framework_4 p K m θ r l T s ∧ P₁ ∈ weight_eq_submodule p _ K 1 γ

def real_quadratic_bound : Prop :=
  ∀ q s m l κ : ℕ, nonzero_polynomial_existence_property q s m l → homogeneous_factor_existence_property m (2 * (8 * (m + 1) ^ 2 * (l + s))) κ →
    main_existence_property_height_bound_framework_4 q (s + 1) l m κ

end bounded_height_framework.height_bound_framework.witt_approximation_core
