module
public import Proofs.diophantine_approximation_transfer_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.dual_extension_main_theorem
open MvPolynomial diophantine_approximation_height_bounds Height bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.four_distinct_indices bounded_height_framework.One
open Fintype (card)

def cubic_lower_bound : Prop := induction_scheme_wrapper_number_field_approximation_and_witt_vectors unique_witness_height_bound

def existence_of_lattice_and_matrix : Prop := ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r g : ℕ)
  (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (x : σ ⊕ Fin r → ℚ) (v : σ → σ ⊕ Fin r → ℚ),
  (∀ i, bounded_height_number_field_structure g (ρ i)) → (∀ l, x l ≠ 0) → trivial_square_zero_spec ρ x v →
    ∃ (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ), 𝓛.has_nat_size g ∧ 𝓛.solution_point_data x (Matrix.of v) A ∧
      𝓛.s = card σ ∧ 𝓛.log_height_with_one = 1 ∧ ∀ i, 𝓛.ρ i = rename .inr (ρ i)

def auxiliary_sequence_bound_iterative_lattice_bound_3 : Prop := ∀ M K : ℕ, 10 ≤ M → ∃ (B : ℕ → ℝ) (Q : ℕ → ℕ), B 0 ≤ 2 ^ M ^ (2 * K + 2) ∧
  (∀ k ≤ K, (M : ℝ) < B k) ∧ ∀ k < K, ((Q k : ℝ) + 2) ^ M * (1 + 2 ^ M) ≤ B k ∧
    (1 + M * 2 ^ M) / B k + M / ((Q k : ℝ) + 1) ≤ 1 / B (k + 1)

def main_iterative_step : Prop := ∀ (a : ℕ) (G : ℕ → ℕ), dominates_tower a G → (iterate_growth_bounds_3 a G fun g => 2 ^ G g) → main_estimate_number_field_approximation_and_witt_vectors a G →
  inductive_step_on_lattice a G → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (r K k δ l y g Q : ℕ) (𝓛 : number_field_data_structure_derivations_and_power_series_independence σ r)
  (x : σ ⊕ Fin r → ℚ) (V : Matrix σ (σ ⊕ Fin r) ℚ) (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ) (H : ℝ),
  0 < r → 0 < 𝓛.s → 0 < k → card σ + r ≤ K →
  (∀ i, ∃ f : MvPolynomial (σ ⊕ Fin r) ℤ, 𝓛.ρ i = rename .inr f ∧ f.totalDegree ≤ 2 ^ δ) →
  (K + 1) * (2 * l + δ + 10 * K + 20) ≤ 2 ^ y → 100 * k * (K + 1) ^ 2 * (y + K + 1) ≤ l → 2 ^ (l + 1) ≤ a →
  𝓛.has_nat_size g → 𝓛.solution_point_data x V A → ∑ i, logHeight₁ (x i) = H → green_function_bound x V (H / k) →
  ((Q : ℝ) + 2) ^ G (G g) * (1 + 2 ^ G g) * 𝓛.log_height_with_one ≤ H →
    bounded_algebraic_dependence (2 ^ G g) (x ∘ .inl) ∨ ∃ (witness_and_props : number_field_data_structure_derivations_and_power_series_independence σ r) (A' : Matrix (Fin witness_and_props.s) (σ ⊕ Fin r) ℚ),
      witness_and_props.has_nat_size (G^[3] g) ∧ witness_and_props.solution_point_data x V A' ∧ witness_and_props.s < 𝓛.s ∧ (∀ i f, 𝓛.ρ i = rename .inr f → witness_and_props.ρ i = rename .inr f) ∧
      witness_and_props.log_height_with_one ≤ 𝓛.log_height_with_one + G^[3] g * max (2 ^ G g * 𝓛.log_height_with_one) (H / ((Q : ℝ) + 1))

def main_proposition_conjunction_implies_triple_implication : Prop := existence_of_lattice_and_matrix → auxiliary_sequence_bound_iterative_lattice_bound_3 → main_iterative_step → main_proposition_conjunction

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.dual_extension_main_theorem
