module
public import Proofs.diophantine_auxiliary_estimate
public import Proofs.height_bound_error_terms
public import Proofs.height_reduction_transfer
public import Proofs.ultrafilter_discriminant_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial NumberField diophantine_approximation_height_bounds Height bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.One
open Fintype (card)
variable (a : ℕ) (G : ℕ → ℕ)

def inductive_step_on_lattice : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r) (x : σ ⊕ Fin r → ℚ) V A
  (h : ℝ), card σ ≤ a → 𝓛.has_nat_size g → 𝓛.solution_point_data x V A → (height_bound_exists_diophantine_approximation_framework_2 g h fun i => x (.inl (𝓛.e i))) →
    ∃ (witness_and_props : number_field_data_structure_derivations_and_power_series_independence σ r) (A' : _), witness_and_props.has_nat_size (G g) ∧ witness_and_props.solution_point_data x V A' ∧ witness_and_props.s < 𝓛.s ∧ witness_and_props.log_height_with_one ≤ 𝓛.log_height_with_one + G g * h ∧
      ∀ i f, 𝓛.ρ i = rename .inr f → witness_and_props.ρ i = rename .inr f

def height_bound_zero_lattice : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ) (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r) (x : σ ⊕ Fin r → ℚ) V A,
  card σ + r ≤ a → 𝓛.has_nat_size g → 𝓛.solution_point_data x V A → 𝓛.s = 0 → ∑ l, logHeight₁ (x l) ≤ G g * 𝓛.log_height_with_one

def main_diophantine_approximation_number_field_approximation_and_witt_vectors : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ), 0 < r → 0 < k → card σ + r ≤ K →
  (∀ i, (ρ i).totalDegree ≤ 2 ^ δ ∧ bounded_height_number_field_structure g (ρ i)) → (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y →
  100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a → (∀ l, x l ≠ 0) → trivial_square_zero_spec ρ x v →
  (2 ^ G^[3 * K + 3] g ^ (2 * K + 2) : ℕ) ≤ ∑ l, logHeight₁ (x l) →
  green_function_bound x (Matrix.of v) ((∑ l, logHeight₁ (x l)) / k) → bounded_algebraic_dependence (2 ^ G^[3 * K + 3] g) (x ∘ .inl)

def transfer_along_index_map : Prop := ∀ (σ ι ι' : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] (x : ι → ℚ) (v : σ → ι → ℚ)
  (x' : ι' → ℚ) (v' : σ → ι' → ℚ) (f : ι → ι') (a : InfinitePlace ℚ → σ → ι) (b : FinitePlace ℚ → σ → ι),
  (∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l) → (∀ w, cauchy_determinant x v (a w) ≠ 0) →
  (∀ w, cauchy_determinant x v (b w) ≠ 0) →
    green_function_bound x' (Matrix.of v') (height_sum_diophantine_approximation_framework_2_2 (cauchy_determinant x v) (fun I s => x (I s)) a b - card σ ^ 2)

def polynomial_system_normalization_number_field_approximation_and_witt_vectors : Prop := ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), 0 < g → (∀ i, bounded_height_number_field_structure g (ρ i)) → trivial_square_zero_spec ρ x v →
  (∀ s, x (.inl s) ≠ 0) → ∃ (ρ' : Fin (card ν + 1) → MvPolynomial (σ ⊕ Fin (card ν + 1)) ℤ) (x' : _ → ℚ) (v' : σ → _ → ℚ)
    (f : σ ⊕ ν → σ ⊕ Fin (card ν + 1)), (∀ i, (ρ' i).totalDegree ≤ g ∧ bounded_height_number_field_structure (2 * g) (ρ' i)) ∧ trivial_square_zero_spec ρ' x' v' ∧
      (∀ l, x' l ≠ 0) ∧ x' ∘ .inl = x ∘ .inl ∧ ∑ l, logHeight₁ (x' l) = ∑ l, logHeight₁ (x l) ∧
      ∀ l, x l ≠ 0 → x' (f l) = x l ∧ ∀ s, v' s (f l) = v s l

def parameter_inequality_for_approximation : Prop := ∀ g : ℕ, let Z := ((tower_growth_function_number_field_approximation_and_witt_vectors (2 ^ (20000 * (g + 1) ^ 4 + 1)))^[9 ^ 9])^[3 * (g + 1) + 3] (2 * 2 ^ 2 ^ g)
  2 ^ Z ^ (2 * g + 5) ≤ sub_fin_succ 3 (10 ^ 15 * (g + 1) ^ 5)

def prop_universal_simple_implication : Prop := dual_extension_main_theorem.is_data_bundle → ∀ a G G', matrix_reduction_step a G G' → inductive_step_on_lattice a G'
def polynomial_substitution_lift_relations : Prop := ∀ a G G', matrix_reduction_step a G G' → parametrized_height_bounds.log_height_bounds_2 G → jacobian_determinant_valuation_bounds a G → height_bound_zero_lattice a G'
def main_proposition_conjunction : Prop := ∀ a G, dominates_tower a G → (iterate_growth_bounds_3 a G fun g => 2 ^ G g) → main_estimate_number_field_approximation_and_witt_vectors a G → inductive_step_on_lattice a G →
  height_bound_zero_lattice a G → main_diophantine_approximation_number_field_approximation_and_witt_vectors a G
def transfer_consequence : Prop := adelic_transcendence_setup.finite_places_bijection.finite_places_bijection_primes → adelic_transcendence_setup.weighted_family.nonarchimedean_bounds → transfer_along_index_map
def height_and_growth_bounds : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → height_bound_algebraic_independence.weighted_height_sum_bound_height_bound_algebraic_independence_2 → induction_scheme_wrapper_number_field_approximation_and_witt_vectors height_bound_from_witness → induction_scheme_wrapper_number_field_approximation_and_witt_vectors unique_witness_height_bound → transfer_along_index_map → polynomial_system_normalization_number_field_approximation_and_witt_vectors →
  parameter_inequality_for_approximation → (∀ a, main_diophantine_approximation_number_field_approximation_and_witt_vectors a (tower_growth_function_number_field_approximation_and_witt_vectors a)^[9 ^ 9]) → height_bound_with_explicit_error
def final_implication_number_field_approximation_and_witt_vectors : Prop := height_bound_with_explicit_error → height_bound_pair_number_field_approximation_and_witt_vectors

end bounded_height_framework.V.four_distinct_indices
