import Proofs.sieve_bilinear_axioms
import Proofs.lifting_approximation
import Proofs.sieve_bilinear_intersection

namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
def tower_exponent_bound_main_estimates_and_descent (n : ℕ) : ℕ := 12000 * n * (E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530) ^ 2
def tower_height_bound_main_estimates_and_descent (n m : ℕ) : ℕ := (200 * m ^ 3) ^ tower_exponent_bound_main_estimates_and_descent n
end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField Module
open bounded_height_framework.E (chain_threshold_structure automorphic_data_axioms growth_param_conditions mem_sup_iff_sub_mul)

def number_field_complexity_bound (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ := C * (normalized_log_discriminant_algebraic_number_theory_minkowski F + (1 + Real.log (finrank ℚ F)) ^ E)
abbrev number_field_type_with_params (F : Type) [Field F] [NumberField F] (n U : ℕ) : Type :=
  main_construction_structure_algebraic_number_theory_minkowski F n (U ^ 13) (threshold_T F n (U ^ 13)) (threshold_H F n)
structure parameter_constraints_main_estimates_and_descent_2 (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ) : Prop where
  q_lower_bound : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ 8 ≤ V ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, r ≤ 40 * n * scaled_convolution_partition_identity F → Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U
  degree : scaled_convolution_partition_identity F ≤ U ∧ constant_log_degree_bound F ≤ t
  size : 4 * threshold_T F n (U ^ 13) ≤ V * J ∧ 0 ≤ log_three_times_bound_plus_house F ∧ normalized_log_discriminant_algebraic_number_theory_minkowski F ≤ degree_dependent_constant F ∧
    (Q : ℝ) ^ 100 * (log_three_times_bound_plus_house F + degree_dependent_constant F + threshold_H F n) ≤ J
  level : 10 ^ 6 * ((mem_sup_iff_sub_mul 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ (E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530) ≤ J ∧
    5 * (2 * Real.log J + 4) ^ n ≤ √t
open Classical in
def grid_finite_set (p r : ℕ) (J ℓ t : ℝ) : Finset ℝ :=
  insert (t ^ 2) (insert (3 * t ^ 2)
    ((Finset.range (r + 1)).biUnion fun i : ℕ => auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset (t ^ 2) p (J - (ℓ + 4 * t ^ 2) * i)))
variable {A : masking_structure} {n : ℕ}
def derived_object (S : algebraic_cocycle_data A n) (V U : ℕ) (J t : ℝ) : auxiliary_structure_sieve_bilinear_intersection_axioms A n :=
  ⟨S, V * J, U, Real.exp (-10 * t), t ^ 2, t, J ^ (11 / 2 : ℝ), 2 ^ (U + 2)⟩
def extended_object (S : algebraic_cocycle_data A n) (Q V U j₀ : ℕ) (J t : ℝ) (Ω : bounded_basis_structure A.F) : growth_data_sorting_network_permutation_bounds A n where
  S := S
  r := Ω.r
  mon := Ω.mon
  h_mon_empty_eq_one := Ω.one
  x := 0
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  growth_rate_param := t ^ 2
  bound_value := J / (Q : ℝ) ^ 12 + 3 * t ^ 2
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (derived_object S V U J t).ρ
  ρ₁ := (derived_object S V U J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure main_hypothesis_bundle_derivation_property_equivalence (S₀ : chain_threshold_structure A.d₀ n) (S : algebraic_cocycle_data A n) (b C Q V U p j₀ : ℕ) (J t : ℝ) (G : number_field_type_with_params A.F n U) (Ω : bounded_basis_structure A.F) :
    Prop where
  par : parameter_constraints_main_estimates_and_descent_2 A.F n Q V U p j₀ J t
  num : automorphic_data_axioms S₀ b J t
  tower_one_lower_bound : growth_param_conditions n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = grid_finite_set p G.r (V * J) G.ℓ t
  submodule_map_sum_elim_zero : auxiliary_structure_properties A 2000

def main_existence_statement_main_estimates_and_descent : Prop := ∀ (F : Type) [Field F] [NumberField F] (n m : ℕ) (J : ℝ), 0 < n → n ≤ m →
  number_field_complexity_bound (tower_exponent_bound_main_estimates_and_descent n) (tower_height_bound_main_estimates_and_descent n m) F ≤ J →
  (100 * m ^ 3) ^ 13 ≤ tower_height_bound_main_estimates_and_descent n m ∧ ∃ V U p j₀ t, parameter_constraints_main_estimates_and_descent_2 F n (100 * m ^ 3) V U p j₀ J t
def grid_bound_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q V U p j₀ : ℕ) (J t : ℝ) (G : number_field_type_with_params F n U),
  parameter_constraints_main_estimates_and_descent_2 F n Q V U p j₀ J t → (∀ z ∈ grid_finite_set p G.r (V * J) G.ℓ t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤ V * J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (grid_finite_set p G.r (V * J) G.ℓ t).card ≤ t ^ 3
def parameter_bounds_statement : Prop := ∀ {A : masking_structure} {n : ℕ} {S₀ : chain_threshold_structure A.d₀ n} {S : algebraic_cocycle_data A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : number_field_type_with_params A.F n U} {Ω : bounded_basis_structure A.F}, main_hypothesis_bundle_derivation_property_equivalence S₀ S b C Q V U p j₀ J t G Ω →
  t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    (Q ^ 100 * V ≤ U ∧ G.r + 1 ≤ U ∧ Ω.r ≤ U) ∧ S.entropy_bound_m ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.sieve_constant ∧ S.sieve_constant ≤ 24 * J ^ 5 ∧ S.transpose_2 ≤ 1 / t ∧
    J ^ 8 ≤ S.card ∧ J ^ (1 / 5 : ℝ) ≤ S.cubic_rational_function_identity ∧ (S.cubic_rational_function_identity : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def base_construction_statement : Prop := ∀ {A : masking_structure} {n : ℕ} {S₀ : chain_threshold_structure A.d₀ n} {S : algebraic_cocycle_data A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : number_field_type_with_params A.F n U} {Ω : bounded_basis_structure A.F}, main_hypothesis_bundle_derivation_property_equivalence S₀ S b C Q V U p j₀ J t G Ω → (derived_object S V U J t).lifting_hypotheses
def grid_base_property : Prop := ∀ {A : masking_structure} {n : ℕ} {S₀ : chain_threshold_structure A.d₀ n} {S : algebraic_cocycle_data A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : number_field_type_with_params A.F n U} {Ω : bounded_basis_structure A.F}, main_hypothesis_bundle_derivation_property_equivalence S₀ S b C Q V U p j₀ J t G Ω →
  ∀ z ∈ grid_finite_set p G.r (V * J) G.ℓ t, (derived_object S V U J t).Base z
def property_statement_main_estimates_and_descent_2 : Prop := ∀ {A : masking_structure} {n : ℕ} {S₀ : chain_threshold_structure A.d₀ n} {S : algebraic_cocycle_data A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : number_field_type_with_params A.F n U} {Ω : bounded_basis_structure A.F}, main_hypothesis_bundle_derivation_property_equivalence S₀ S b C Q V U p j₀ J t G Ω →
  parameter_constraints_modular_lift_approximations (derived_object S V U J t) G (6 * n * (p + 1) ^ n)
def extended_object_property : Prop := ∀ {A : masking_structure} {n : ℕ} {S₀ : chain_threshold_structure A.d₀ n} {S : algebraic_cocycle_data A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : number_field_type_with_params A.F n U} {Ω : bounded_basis_structure A.F}, main_hypothesis_bundle_derivation_property_equivalence S₀ S b C Q V U p j₀ J t G Ω → (extended_object S Q V U j₀ J t Ω).parameter_constraints_scaled_element_existence
def properties_statement : Prop := ∀ {A : masking_structure} {n : ℕ} {S₀ : chain_threshold_structure A.d₀ n} {S : algebraic_cocycle_data A n} {b C Q V U p j₀ : ℕ} {J t : ℝ}
  {G : number_field_type_with_params A.F n U} {Ω : bounded_basis_structure A.F}, main_hypothesis_bundle_derivation_property_equivalence S₀ S b C Q V U p j₀ J t G Ω →
  (extended_object S Q V U j₀ J t Ω).one_step_existence ∧ (extended_object S Q V U j₀ J t Ω).small_set_annihilator
def bounded_estimate_prop : Prop := ∀ (F : Type) [Field F] [NumberField F] (T : problem_data) (s : module_map_teichmuller.sieve_parameter_context) (m : ℕ) (J : ℝ),
  E.local_field_graph_evaluation.lie_submodule_congruence_data T s m → rules_have_short_pl T → number_field_complexity_bound (tower_exponent_bound_main_estimates_and_descent T.n) (tower_height_bound_main_estimates_and_descent T.n m) F ≤ J →
    number_field_approximation_algebraic_number_theory_minkowski F T s m (tower_height_bound_main_estimates_and_descent T.n m) J

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
