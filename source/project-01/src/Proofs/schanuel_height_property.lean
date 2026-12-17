import Proofs.lattice_height_reduction
import Proofs.labeled_polynomial_conjectures
import Proofs.schanuel_transfer_props

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
open MvPolynomial NumberField diophantine_approximation_height_bounds bounded_height_framework_2.V bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.four_distinct_indices.main_conjecture_statements
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open bounded_height_framework_2.field_jacobian_criterion_main (tale_point_data conductor_sum)
open Fintype (card)

def schinzel_main_property (G : ℕ → ℕ) : Prop := ∀ (F γ : Type) [Field F] [NumberField F] [Fintype γ] (s g : ℕ)
  (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (c : γ → F) (H : ℝ) (K : Type) [Field K] [Algebra F K]
  (T : Fin s → K) (Θ : K) (t : Fin s → F) (ϑ : F), card γ ≤ g → W.Monic → bounded_univariate_poly_of_mv g W → bounded_univariate_poly_of_mv g f →
  1 ≤ H → (∀ k, ht (c k) ≤ H) → AlgebraicIndependent F T → poly_eval_via_split_hom (algebraMap F K ∘ c) T Θ W = 0 →
  integral_over_ideal.separable_polynomial_condition (algebraMap F K ∘ c) T Θ W → poly_eval_via_split_hom (algebraMap F K ∘ c) T Θ f ≠ 0 →
  poly_eval_via_split_hom c t ϑ W = 0 → height_bound_exists_diophantine_approximation_framework_2 (G g) (G g * H) t ∨ poly_eval_via_split_hom c t ϑ f ≠ 0

def main_hypothesis_with_iterated_bound : Prop := poly_eval_specialization → ∀ a G, dominates_tower a G → resultant_height_bounds_3 G → height_bound_from_witness G → schinzel_main_property G^[3]
end bounded_height_framework_2.diophantine_approximation_bounds.additive_point_functor.schanuel_height_main
