import Proofs.bounded_height_specialization
import Proofs.solution_existence_formula

namespace bounded_height_framework_2.additive_point_functor
open bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices

def auxiliary_growth_bound_height_bound_conjectures_and_lattice_reduction : Prop := height_bound_framework_2.recursive_height_bound_chain.extension_field_existence → ∀ a G G', matrix_reduction_relation a G G' → height_bound_from_witness G →
  jacobian_determinant_valuation_bounds a G → growth_function_lower_bounds a G → resultant_height_bounds_3 G → coefficient_height_bound_number_field_approximation_and_witt_vectors a G → main_height_dichotomy a G'

end bounded_height_framework_2.additive_point_functor

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.four_distinct_indices.main_conjecture_statements
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework_2.field_jacobian_criterion_main (tale_point_data conductor_sum)
open Fintype (card)

def irreducible_factor_evaluation (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F K γ : Type) [Field F] [NumberField F] [Fintype γ] [Field K]
  [Algebra F K] (s g : ℕ) (c : γ → F) (T : Fin s → K) (Θ : K) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (H : ℝ),
  s ≤ a → card γ ≤ g → W.Monic → bounded_univariate_poly_of_mv g W → 1 ≤ H → (∀ k, ht (c k) ≤ H) → AlgebraicIndependent F T →
  poly_eval_via_split_hom (algebraMap F K ∘ c) T Θ W = 0 → integral_over_ideal.separable_polynomial_condition (algebraMap F K ∘ c) T Θ W →
    ∃ (δ : Type) (_ : Fintype δ) (d : δ → F) (W₁ : Polynomial (MvPolynomial ((γ ⊕ δ) ⊕ Fin s) ℤ)),
      W₁.Monic ∧ card δ ≤ G g ∧ bounded_univariate_poly_of_mv (G g) W₁ ∧ (∀ k, ht (d k) ≤ G^[3] g * H) ∧
      poly_eval_via_split_hom (algebraMap F K ∘ Sum.elim c d) T Θ W₁ = 0 ∧
      integral_over_ideal.separable_polynomial_condition (algebraMap F K ∘ Sum.elim c d) T Θ W₁ ∧ generic_specialization_condition (Sum.elim c d) T Θ W₁

def growth_implies_field_extension_schanuel_height_main_3 : Prop := ∀ a G, dominates_tower a G → height_bound_from_witness G → coefficient_height_bound_number_field_approximation_and_witt_vectors a G → irreducible_factor_evaluation a G

def main_theorem_hypotheses_schanuel_height_main : Prop := poly_eval_specialization → specialization_transfer_def → (∀ G, height_bound_from_witness G → height_bound_property_def G) →
  schanuel_type_property_def → statement_of_solutions_existence → extended_main_conjecture → growth_implies_field_extension_schanuel_height_main_3 → main_hypothesis_with_iterated_bound → inductive_hypothesis_wrapper_schanuel_height_main →
  bounded_height_framework_2.additive_point_functor.auxiliary_growth_bound_height_bound_conjectures_and_lattice_reduction

end bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
