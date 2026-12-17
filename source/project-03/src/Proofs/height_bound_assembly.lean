module
public import Proofs.witt_vector_approximation

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_assembly
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions NumberField Module diophantine_approximation_height_bounds
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)

def ideal_witt_vector_condition {γ Φ B : Type} {s : ℕ} (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (𝒞 : Set (combinatorial_data_structure Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c →
    ∃ Q : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k ∧ κ.monic_homogeneous_degree_condition 𝓜 l D p n c Q R

def existence_of_parameters_height_bound_assembly : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B), 0 < s →
  ∃ D c : ℕ, ∀ l : ℕ, ∃ n W k : ℕ, 0 < n ∧ ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), implicit_function_property 𝓜 I →
    ideal_witt_vector_condition 𝓜 I {κ | κ.valid_params_structure l c W A} l D n k (max k A)

def main_height_bound_witt : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    implicit_function_property 𝓜 I → nondegeneracy_property 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (combinatorial_data_structure Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → ideal_witt_vector_condition 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → combinatorial_data_structure Φ B s) (b : FinitePlace F → combinatorial_data_structure Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → eval_at_derivation c t 𝓜.dl ≠ 0 → poly_eval_via_split_hom c t ϑ 𝓜.W = 0 →
          (∀ f, eval_at_derivation c t 𝓜.dl * v f = poly_eval_via_split_hom c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).sub_fin_succ 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).sub_fin_succ 𝓜 v u i) ≤ 1) →
          d * J ≤ logarithmic_height_sum_diophantine_approximation_framework_2 (fun κ : combinatorial_data_structure Φ B s => κ.power_param 𝓜 l D v u) a b → height_bound_exists_diophantine_approximation_framework_2 e (r * J) t

def prime_condition_prop : Prop := existence_of_specializing_family_height_bound_assembly_2 → Witt_vector_congruence_transfer →
  (∀ (p : ℕ) [Fact p.Prime], bounded_height_framework.height_bound_implications.subalgebra_extension_existence.main_wit_existence_statement p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) → existence_of_parameters_height_bound_assembly

def formula_condition_prop : Prop :=
  graded_valuation_witt_vectors.combined_decomposition_perturbation_property → mv_polynomial_constructions → height_bound_by_places_height_bound_assembly_2 → (uniform_bound_property_diophantine_approximation_framework_2 fun _ => True) → main_height_bound_witt

def gate_condition_prop : Prop := existence_of_parameters_height_bound_assembly → main_height_bound_witt → finiteness_of_valid_configurations → flat_index_bound_existence → diophantine_approximation_property_diophantine_approximation_framework_2_3 Set.univ

theorem main_assembly_theorem_height_bound_assembly (prime_opaque_property_holds : ∀ (p : ℕ) [Fact p.Prime], bounded_height_framework.height_bound_implications.subalgebra_extension_existence.main_wit_existence_statement p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (family : graded_valuation_witt_vectors.combined_decomposition_perturbation_property) (lift_poly_to_extended_vars : existence_of_specializing_family_height_bound_assembly_2) (homogenize_mvpoly : Witt_vector_congruence_transfer) (cover : mv_polynomial_constructions)
    (finite : finiteness_of_valid_configurations) (sizes : height_bound_by_places_height_bound_assembly_2) (values : finite_place_valuation_property) (below : prime_selection_and_log_bound) (loc : local_height_estimate)
    (height : height_of_integer_bound_height_bound_assembly_2) (pair_AD_satisfies : approximation_constant_bounds) (choice : main_chain_implication_witt_coefficient_bounds) (triple_from_pair : prime_condition_prop)
    (formula : formula_condition_prop) (gate : gate_condition_prop) : trivial_to_diophantine_implication := fun product =>
  gate (triple_from_pair lift_poly_to_extended_vars homogenize_mvpoly prime_opaque_property_holds) (formula family cover sizes product) finite
    (choice sizes values (pair_AD_satisfies below) loc height)

end bounded_height_framework.V.height_bound_assembly
