import Proofs.parametric_height_bound
import Proofs.specialization_height_bound_2
import Proofs.multi_point_approximation
import Proofs.algebraic_element_closure

noncomputable section
namespace bounded_height_framework.transcendence_height_bound_framework
open diophantine_approximation_height_bounds MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_roth_theorem bounded_height_framework.distance_completeness bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_valuation_framework

def nonvanishing_factorization_property_transcendence_height_bound_framework : Prop := ∀ (g : ℕ) (k σ : Type) [Field k] [CharZero k] (θ : k) (Φ : MvPolynomial (Option σ) ℤ),
  let Ψ : MvPolynomial σ k := aeval (fun o : Option σ => o.elim (C θ) X) Φ
  (has_small_degree_annihilator g fun _ : Unit => θ) → main_estimates_and_descent g Φ → Ψ ≠ 0 →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ main_estimates_and_descent ((g + 2) ^ 6) H ∧ Ψ ∣ map (Int.castRingHom k) H

def nonvanishing_property_implication : Prop := size_bound_class.charpoly_degree_bound_bounded_complexity_framework → nonvanishing_factorization_property_transcendence_height_bound_framework
def main_algorithmic_consequence_transcendence_height_bound_framework_3 : Prop := height_bound_specialization.prime_condition_height_bound_specialization → height_bound_specialization.model_condition → height_bound_specialization.residue_condition → nonvanishing_factorization_property_transcendence_height_bound_framework →
  (∀ (P : Pair) (f : P.K), P.decomposition_property 1 0 f → valuation_ring_condition_height_bound_valuation_framework P 1 0 f) →
  ∀ A e err, height_bound_with_linear_coefficient (fun _ P m f => ∀ i, valuation_ring_condition_height_bound_valuation_framework P m 0 (f i)) A e err →
    height_bound_framework_transcendence_height_bound_framework (fun g => e ((g + 2) ^ 6)) fun g => err ((g + 2) ^ 6)
def error_bound_consequence : Prop := product_formula_axiom → ∀ e err, diophantine_approximation_bound_height_bound_roth_theorem e err → parametric_height_bound_multivariable e err
def complexity_chain_implication : Prop := (∀ g j, final_bound_with_factorial g j ≤ tower_degree_parameter g j) → auxiliary_error_bound_expression → height_bound_multivariable_instance_v2

end bounded_height_framework.transcendence_height_bound_framework
