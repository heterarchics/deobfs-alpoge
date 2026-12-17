import Proofs.height_reduction_transfer
import Proofs.hensel_lift_height_bounds
import Proofs.height_defect_jacobian
import Proofs.height_bound_field_jacobian

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open MvPolynomial NumberField Module bounded_height_framework.V bounded_height_framework.V.four_distinct_indices bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.One bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.approximation_teichmuller
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open diophantine_approximation_height_bounds (ht sub_fin_succ)

section Defs
variable {k : Type} [Field k] {d : ℕ} (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
def nonvanishing_jacobian_on_embedding : Prop := jacobian_nondegeneracy_algebraic_independence_bounding (Finset.univ.map 𝓛.e) (fun i => subst c (𝓛.R i)) a
def invertible_jacobian_matrix (v : Matrix (Fin 𝓛.s) (Fin d) k) : Prop := (∀ i j, v i (𝓛.e j) = if i = j then 1 else 0) ∧
  ∀ b, ∀ i ∉ Finset.univ.map 𝓛.e, ∑ l, ring_hom_from_pq c a (pderiv (.inr l) (𝓛.R i)) * v b l = 0
end Defs

def field_jacobian_criterion : Prop := ∀ (k : Type) [Field k] (d : ℕ) (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  nonvanishing_jacobian_on_embedding 𝓛 c a → ∃ v, invertible_jacobian_matrix 𝓛 c a v

def power_series_extension : Prop := ∀ (k ι : Type) [Field k] [Fintype ι] (T : Finset ι) (ρ : ι → MvPolynomial ι k) (a u : ι → k),
  jacobian_nondegeneracy_algebraic_independence_bounding T ρ a → (∀ i ∉ T, ∑ l, u l * aeval a (pderiv l (ρ i)) = 0) → ∃ γ : ι → PowerSeries k,
    (∀ l, PowerSeries.coeff 0 (γ l) = a l ∧ PowerSeries.coeff 1 (γ l) = u l) ∧ ∀ i ∉ T, aeval γ (ρ i) = 0

def iterative_reduction_property : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k)
  (h : ℝ), 𝓛.size_bound_class g → nonvanishing_jacobian_on_embedding 𝓛 c a → height_bound_exists_diophantine_approximation_framework_2 g h (a ∘ 𝓛.e) → ∃ (witness_and_props : system_data (Fin d) 0) (c' : witness_and_props.γ → k),
    witness_and_props.size_bound_class ((g + 2) ^ (d + 3)) ∧ nonvanishing_jacobian_on_embedding witness_and_props c' a ∧ witness_and_props.s + 1 = 𝓛.s ∧ conductor_sum c' ≤ conductor_sum c + (g + 1) ^ d * h

variable (b : ℕ) (G : ℕ → ℕ)

def height_sum_bound_field_jacobian_criterion_main_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g : ℕ) (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k) (a : Fin d → k),
  d ≤ b → 𝓛.size_bound_class g → nonvanishing_jacobian_on_embedding 𝓛 c a → 𝓛.s = 0 → ∑ l, ht (a l) + d < G g * conductor_sum c

def alternative_height_or_vanishing : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g N : ℕ) (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), d ≤ b → 𝓛.size_bound_class g → nonvanishing_jacobian_on_embedding 𝓛 c a →
  invertible_jacobian_matrix 𝓛 c a v → (∀ i, main_estimates_and_descent g (ξ i)) → height_bound_exists_diophantine_approximation_framework_2 (G g) (G g * conductor_sum c) (a ∘ 𝓛.e) ∨ liftability_condition ξ a v

def auxiliary_system_construction : Prop := ∀ (k : Type) [Field k] [NumberField k] (d g e N : ℕ) (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k)
  (a : Fin d → k) (v : Matrix (Fin 𝓛.s) (Fin d) k) (ξ : Fin N → MvPolynomial (Fin d) ℤ), 0 < e → e ≤ g → 𝓛.size_bound_class g →
  nonvanishing_jacobian_on_embedding 𝓛 c a → invertible_jacobian_matrix 𝓛 c a v → (∀ i, main_estimates_and_descent e (ξ i)) → (∀ i, a (𝓛.e i) ≠ 0) →
  ∃ (r : ℕ) (witness_and_props : system_data (Fin 𝓛.s) r) (c' : witness_and_props.γ → k) (x : Fin 𝓛.s ⊕ Fin r → k) (V : _) (A : _)
    (f : {i // aeval a (ξ i) ≠ 0} → Fin 𝓛.s ⊕ Fin r), 0 < r ∧ 𝓛.s + r ≤ d + N + 1 ∧ witness_and_props.s = 𝓛.s ∧ witness_and_props.size_bound_class (2 * g + 1) ∧
    conductor_sum c' = conductor_sum c ∧ tale_point_data witness_and_props c' x V A ∧ x ∘ .inl = a ∘ 𝓛.e ∧
    (∀ i, x (f i) = aeval a (ξ i) ∧ ∀ j, V j (f i) = ∑ l, aeval a (pderiv l (ξ i)) * v j l) ∧
    ∀ l, ∃ P : MvPolynomial (Fin d) ℤ, main_estimates_and_descent e P ∧ x l = aeval a P

def height_bound_algebraic_evaluation : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d : ℕ)
  (x₀ : F), finrank k F = d → ht x₀ ≤ ∑ l, ht (charpoly_coeff_vector k d x₀ l) + d ∧
    ∀ (e : ℕ) (P : MvPolynomial (Fin d) ℤ), main_estimates_and_descent e P → ht (aeval (charpoly_coeff_vector k d x₀) P) ≤ e * d ^ 2 * (ht x₀ + 1) + e

def submatrix_height_monotonicity_hensel_lift_main_2_2 : Prop := ∀ (k σ ι ι' : Type) [Field k] [NumberField k] [Fintype σ] [DecidableEq σ] (f : ι → ι') (x : ι' → k)
  (V : Matrix σ ι' k) (g g' : ℝ), g' ≤ g → green_function_bound (x ∘ f) (V.submatrix id f) g → green_function_bound x V g'

def tower_growth_bounds : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] (d n L Q : ℕ) (x₀ : F)
  (𝓛 : system_data (Fin d) 0) (c : 𝓛.γ → k), finrank k F = d → x₀ ≠ 0 → x₀ ≠ 1 → 𝓛.size_bound_class (2 ^ 2 ^ L) →
  nonvanishing_jacobian_on_embedding 𝓛 c (charpoly_coeff_vector k d x₀) → 0 < 𝓛.s → d + n + 2 ≤ L → ht x₀ / (n + 2) ≤ defect_at_b x₀ →
  ((Q + 2) ^ 2 ^ 2 ^ tower_level_computation d n L : ℕ) * (conductor_sum c + height_bound_threshold (2 ^ 2 ^ tower_level_computation d n L) k) ≤ ht x₀ →
  height_bound_exists_diophantine_approximation_framework_2 (2 ^ 2 ^ tower_level_computation d n L) (ht x₀ / (Q + 1)) (charpoly_coeff_vector k d x₀ ∘ 𝓛.e)

def conditional_polynomial_piece (d n : ℕ) : ℕ → ℕ → ℕ
  | 0, L => step_three d 3 (2 ^ 2 ^ L)
  | s + 1, L => (2 * (2 ^ 2 ^ tower_level_computation d n L + 1) ^ d * conditional_polynomial_piece d n s (tower_level_computation d n L + d + 3) + 2) ^ 2 ^ 2 ^ tower_level_computation d n L

def final_bound_Q (d n : ℕ) : ℕ := 2 * conditional_polynomial_piece d n d (d + n + 2)
def final_bound_L (d n : ℕ) : ℕ := 2 ^ 2 ^ (fun L => tower_level_computation d n L + d + 3)^[d] (d + n + 2)

def main_implication_short : Prop := dual_extension_main_theorem.main_sieve_estimate → iterative_reduction_property
def poly_degree_height_bounds : Prop := ∀ b G G', four_distinct_indices.field_lifting_and_implicit_function b G G' → parametrized_height_bounds.log_height_bounds_2 G → jacobian_determinant_valuation_bounds b G → height_sum_bound_field_jacobian_criterion_main_2 b G'
def power_series_coeff_one : Prop := power_series_extension → ∀ b G G', four_distinct_indices.field_lifting_and_implicit_function b G G' → height_bound_from_witness G → jacobian_determinant_valuation_bounds b G →
  alternative_height_or_vanishing b G'
def height_degree_bounds : Prop := degree_function_properties → growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → field_jacobian_criterion → (∀ d, alternative_height_or_vanishing d (step_three d 3)) → auxiliary_system_construction →
  height_bound_algebraic_evaluation → submatrix_height_monotonicity_hensel_lift_main_2_2 → schanuel_height_assembly → main_statement_specialized → tower_growth_bounds
def hypothesis_chain_for_bound : Prop := degree_function_properties → iterative_reduction_property → (∀ d, height_sum_bound_field_jacobian_criterion_main_2 d (step_three d 3)) → height_bound_algebraic_evaluation → tower_growth_bounds →
  ∀ d n : ℕ, height_bound_statement_field_jacobian_criterion_main d n (final_bound_Q d n) (final_bound_L d n)
def bound_growth_estimate : Prop := growth_hierarchy_axioms_number_field_approximation_and_witt_vectors → ∀ d n : ℕ,
  final_bound_Q d n ≤ sub_fin_succ 3 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1)) ∧
  final_bound_L d n ≤ sub_fin_succ 2 ((d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1))

end bounded_height_framework.field_jacobian_criterion_main
