import Proofs.bounded_coeff_dependence
import Proofs.lattice_height_reduction

noncomputable section

open NumberField Module

namespace derivation_frame_existence.primcodable_structure

def main_height_bound_statement_computable_height_bounds_4 : Prop := ∀ (b c m p N : ℕ) (ι K : Type) [Fintype ι] [Field K] [NumberField K] (y : ι → K) (τ : Fin p → K)
  (u : Fin c → Fin p → K) (J ξ : Fin c → K) (f : K), c ≤ b → m ≤ b → 0 < N → f ≠ 0 → (∀ a, τ a ≠ 0) →
  (∀ j, ξ j ≠ 0 ∧ J j ≠ 0 ∧ ∀ i, u j i ≠ 0) →
  auxiliary_structure_for_height_bound b (fun _ : Unit => (0 : K)) (fun j (i : Option (Fin p)) => J j ^ m / f / i.elim 1 τ) (fun _ _ => 0) →
  auxiliary_structure_for_height_bound b y (fun j => sigma_tendsto_at_top ((J j * ξ j) ^ m / f) τ (u j) (ξ j)) (fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹) →
  (∀ O : ValuationSubring K, O.valuation (N : K) = 1 → ∀ i, y i ∈ O) → ∃ a a',
    Height.logHeight (one_2 τ) ≤ m * bounded_height_framework_2.V.height_sum_diophantine_approximation_framework_2_2 J u a a' + finrank ℚ K * (b + 3) ^ 3 * (1 + Real.log N)

structure main_theorem_package : Prop where
  place_log_height_bound : absolute_value_bound_property_computable_height_bounds_4 → main_height_bound_statement_computable_height_bounds_4
  height_and_tower_bounds : closure_under_arithmetic → bounded_coefficient_characterization → log_height_bounds_2 → main_height_bound_statement_computable_height_bounds_4 → bounded_height_framework_2.additive_point_functor.height_bound_conjunction_for_g → primitive_recursive_height_discriminant

end derivation_frame_existence.primcodable_structure
