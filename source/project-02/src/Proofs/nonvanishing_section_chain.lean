import Proofs.root_separation_bounds
import Proofs.hypothesis_chain_props

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms
open adelic_structure
open main_multivariable_approximation (lifting_data_valuation_ring_axioms)

def nonvanishing_perturbed_section : Prop := ∀ (n d : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (y : X → lifting_data_valuation_ring_axioms (d + 2))
  (b : Fin n → Fin (d + 2)) (Λ : X → ℝ), U.connected_branch_chart → U.is_admissible_tuple y → U.Indep (fun i x => y x (b i)) 1 →
    ContinuousOn Λ U.Ω → U.algebraic_independence_bounding Λ → ∃ g ∈ U.submatrix_adjugate_row (Λ + (n + 1 : ℝ) • eval_at_gen_hom y), g ≠ 0

def existence_nonzero_scaled_section : Prop := ∀ (n d e : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X n) (y : X → lifting_data_valuation_ring_axioms (d + 2))
  (κ : X → ℝ) (b : Fin n → Fin (d + 2)), U.connected_branch_chart → U.is_admissible_tuple y → U.Indep (fun i x => y x (b i)) 1 →
  U.weight_function_structure y κ → (∀ ε > (0 : ℝ), U.algebraic_independence_bounding (κ - eval_at_gen_hom y + ε • U.α)) → U.algebraic_independence_bounding ((e : ℝ) • eval_at_gen_hom y - U.α) →
    ∀ j : ℕ, ∃ h ∈ U.bounded_function_subalgebra ((j + n + 3 : ℝ) • κ - (j : ℝ) • eval_at_gen_hom y), h ≠ 0

def approximation_condition_lift_preservation_main_theorems : Prop := induction_scheme_for_chart_properties fun {_ K} _ _ _ _ {_ _ y _} A U c => ∀ m j : ℕ,
  (∃ h ∈ U.bounded_function_subalgebra ((m : ℝ) • A.masked_perturbed_ratio_flat_main_constructions U c - (j : ℝ) • eval_at_gen_hom (complex_points_of_subalgebra.evaluate_tag y)), h ≠ 0) → ∃ f : K, f ≠ 0 ∧
    ∀ (O : ValuationSubring K) b, (∀ x ∈ A.ring b, x ∈ O) → ∀ a,
      O.valuation (y a ^ j * f) ≤ O.valuation (A.cone_weight_ratio b) ^ m

def main_implication_one_lift_preservation_main_theorems : Prop := entropy_admissibility → bump_function_estimate → pullback_covering_property → nonvanishing_perturbed_section
def main_implication_two_lift_preservation_main_theorems : Prop := entropy_admissibility → nonvanishing_perturbed_section → existence_nonzero_scaled_section
def main_implication_three_lift_preservation_main_theorems : Prop := entropy_admissibility → construction_property → finite_decomposition_property_discriminant_height_main → chart_compatibility_with_indexed_data → approximation_condition_lift_preservation_main_theorems
def main_implication_full_chain : Prop := axiom_jacobian_criterion → property_existence → approximation_data_dual_basis_matrix_structure → growth_param_conditions → matrix_nonsingularity_mod_p → existence_of_subalgebra_and_chart_discriminant_height_main → all_embedding_transfer → finite_decomposition_property_discriminant_height_main →
  chart_compatibility_with_indexed_data → approximation_condition_lift_preservation_main_theorems → existence_nonzero_scaled_section → height_approximation_main → nonnegativity_and_upper_bound → valuation_bound_on_derivations_height_bound_conjectures_3_3

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
