import Proofs.sieve_approximation_axioms_2

namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
def auxiliary_power_bound (m : ℕ) : ℕ := (200 * m ^ 3) ^ (6000 * m * E.expanded_bound 2000 m ^ 2)
end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField
open bounded_height_framework.E (chain_threshold_structure automorphic_data_axioms growth_param_conditions mem_sup_iff_sub_mul expanded_bound)

structure parameter_constraints_main_estimates_and_descent_2 (F : Type) [Field F] [NumberField F] (n Q U p j₀ : ℕ) (J t : ℝ) : Prop where
  q_lower_bound : 100 ≤ Q ∧ 0 < n ∧ n ≤ Q ∧ Q ^ 100 ≤ U ∧ (U : ℝ) ^ 60 ≤ t
  depth : 4 * U ^ 4 ≤ 2 ^ p ∧ 2 ^ p ≤ 8 * U ^ 4 ∧ Q ^ 42 ≤ 2 ^ j₀ ∧ 2 ^ j₀ ≤ 2 * Q ^ 42 ∧ j₀ ≤ Q ^ 2
  count : ∀ r : ℕ, (r : ℝ) ≤ 20 * n ^ 2 * (1 + Real.log (Module.finrank ℚ F)) → 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U
  size : (U : ℝ) ^ 36 * (height_bound_algebraic_number_theory_minkowski_3 F n (U ^ 13) + t ^ 2) ≤ J ∧ degree_dependent_constant F ≤ height_bound_algebraic_number_theory_minkowski_3 F n (U ^ 13) ∧
    1 ≤ height_bound_algebraic_number_theory_minkowski_3 F n (U ^ 13) ∧ normalized_log_discriminant_algebraic_number_theory_minkowski F ≤ J
  level : 10 ^ 6 * ((mem_sup_iff_sub_mul 2000 n : ℝ) + 1) ^ 3 ≤ t ∧ t ^ expanded_bound 2000 n ≤ J ∧ Real.log J ≤ t
def shifted_scale (Q r : ℕ) (J t : ℝ) : ℝ := J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * t ^ 2 * r
open Classical in
def grid_finite_set (Q p r : ℕ) (J t : ℝ) : Finset ℝ :=
  insert (t ^ 2 + 2 * t ^ 2 * r) ((Finset.range (Q ^ 13 + 2)).biUnion fun i : ℕ =>
    (auxiliary_structure_sieve_bilinear_intersection_axioms.recursive_finset (t ^ 2) p (shifted_scale Q r J t + i * (J / (Q : ℝ) ^ 13))).biUnion fun z =>
      (Finset.range (r + 1)).image fun c : ℕ => z + 2 * t ^ 2 * c)
variable {A : masking_structure} {n : ℕ}
structure Over (S₀ : chain_threshold_structure A.d₀ n) (S : algebraic_cocycle_data A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * normalized_log_discriminant_algebraic_number_theory_minkowski A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.linear_poly_t = S₀.linear_poly_t ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.cubic_rational_function_identity = S₀.cubic_rational_function_identity ∧ S.data_structure_height_bounds_and_theta_series_approximation = S₀.data_structure_height_bounds_and_theta_series_approximation ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'
def derived_object (S : algebraic_cocycle_data A n) (U r : ℕ) (J t : ℝ) : auxiliary_structure_sieve_bilinear_intersection_axioms A n :=
  ⟨S, J, U, Real.exp (-10 * t), t ^ 2, height_bound_algebraic_number_theory_minkowski_3 A.F n (U ^ 13), J ^ (11 / 2 : ℝ), 2 * 2 ^ r⟩
def extended_object (S : algebraic_cocycle_data A n) (Q U j₀ : ℕ) (J t : ℝ) (G : auxiliary_structure_algebraic_number_theory_minkowski A.F n (U ^ 13) (height_bound_algebraic_number_theory_minkowski_3 A.F n (U ^ 13))) : growth_data_sorting_network_permutation_bounds A n where
  S := S
  r := G.r
  s := G.s
  x := t ^ 2
  J := J
  Q := Q
  π := Real.exp (-10 * t)
  μ := J ^ 6
  D₀ := J ^ 2
  D₁ := J ^ (5 / 4 : ℝ)
  growth_rate_param := t ^ 2
  bound_value := shifted_scale Q G.r J t
  ρ := ⌊J ^ (1 / 10 : ℝ)⌋₊
  ρ₀ := Q ^ 45 * (derived_object S U G.r J t).ρ
  ρ₁ := (derived_object S U G.r J t).ρ
  k := Q ^ 122
  j₀ := j₀
structure main_hypothesis_bundle_derivation_property_equivalence (S₀ : chain_threshold_structure A.d₀ n) (S : algebraic_cocycle_data A n) (b C Q U p j₀ r : ℕ) (J t : ℝ) : Prop where
  par : parameter_constraints_main_estimates_and_descent_2 A.F n Q U p j₀ J t
  num : automorphic_data_axioms S₀ b J t
  tower_one_lower_bound : growth_param_conditions n b C S₀.c₀ J t
  above : Over S₀ S
  sizes : S₀.sizes = grid_finite_set Q p r J t
  count : 30 * (r + 1) ^ n * (p + 1) ^ n ≤ U

def grid_bound_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (n Q U p j₀ r : ℕ) (J t : ℝ), parameter_constraints_main_estimates_and_descent_2 F n Q U p j₀ J t →
  30 * (r + 1) ^ n * (p + 1) ^ n ≤ U → (∀ z ∈ grid_finite_set Q p r J t, t ^ 2 ≤ z ∧ z ≤ 2 * J ∧ z ≤ J / (U : ℝ) ^ 4) ∧
    100 * (n : ℝ) * (grid_finite_set Q p r J t).card ≤ t ^ 3
def existence_of_over : Prop := ∀ {A : masking_structure} {n : ℕ} (S₀ : chain_threshold_structure A.d₀ n) (ξ : ∀ P : Nat.Primes, encoding_function_type (p := P) (A.A₀.res P) n),
  entropy_admissibility A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, full_conditions_bundle (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : algebraic_cocycle_data A n, Over S₀ S
def parameter_bounds_statement : Prop := ∀ {A : masking_structure} {n : ℕ} (S₀ : chain_threshold_structure A.d₀ n) (S : algebraic_cocycle_data A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  main_hypothesis_bundle_derivation_property_equivalence S₀ S b C Q U p j₀ r J t → t ^ 20 ≤ (S.lam : ℝ) ∧ (S.lam : ℝ) * t ^ 29 ≤ J ^ (1 / 10 : ℝ) ∧ Real.exp (-t) ≤ J⁻¹ ∧
    r + 1 ≤ U ∧ S.entropy_bound_m ≤ J ^ (3 / 5 : ℝ) ∧ 0 ≤ S.sieve_constant ∧ S.sieve_constant ≤ 24 * J ^ 5 ∧ S.transpose_2 ≤ 1 / t ∧ J ^ 8 ≤ S.card ∧
    J ^ (1 / 5 : ℝ) ≤ S.cubic_rational_function_identity ∧ (S.cubic_rational_function_identity : ℝ) ≤ J ^ (1 / 4 : ℝ) ∧ 11 * n + 20 ≤ t
def derived_object_property : Prop := ∀ {A : masking_structure} {n : ℕ} (S₀ : chain_threshold_structure A.d₀ n) (S : algebraic_cocycle_data A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  main_hypothesis_bundle_derivation_property_equivalence S₀ S b C Q U p j₀ r J t → (derived_object S U r J t).parameter_constraints_scaled_element_existence
def grid_base_property : Prop := ∀ {A : masking_structure} {n : ℕ} (S₀ : chain_threshold_structure A.d₀ n) (S : algebraic_cocycle_data A n) (b C Q U p j₀ r : ℕ) (J t : ℝ),
  main_hypothesis_bundle_derivation_property_equivalence S₀ S b C Q U p j₀ r J t → ∀ z ∈ grid_finite_set Q p r J t, (derived_object S U r J t).Base z
def extended_object_property : Prop := ∀ {A : masking_structure} {n : ℕ} (S₀ : chain_threshold_structure A.d₀ n) (S : algebraic_cocycle_data A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : auxiliary_structure_algebraic_number_theory_minkowski A.F n (U ^ 13) (height_bound_algebraic_number_theory_minkowski_3 A.F n (U ^ 13))), main_hypothesis_bundle_derivation_property_equivalence S₀ S b C Q U p j₀ G.r J t → (extended_object S Q U j₀ J t G).parameter_constraints_scaled_element_existence
def properties_statement : Prop := ∀ {A : masking_structure} {n : ℕ} (S₀ : chain_threshold_structure A.d₀ n) (S : algebraic_cocycle_data A n) (b C Q U p j₀ : ℕ) (J t : ℝ)
  (G : auxiliary_structure_algebraic_number_theory_minkowski A.F n (U ^ 13) (height_bound_algebraic_number_theory_minkowski_3 A.F n (U ^ 13))), main_hypothesis_bundle_derivation_property_equivalence S₀ S b C Q U p j₀ G.r J t →
  (extended_object S Q U j₀ J t G).one_step_existence ∧ (extended_object S Q U j₀ J t G).small_set_annihilator

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
