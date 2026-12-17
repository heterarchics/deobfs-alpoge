import Proofs.poly_bound_scheme
import Proofs.uniform_height_bound
set_option autoImplicit false

namespace theta_abelian_variety_heights.Poly
open bounded_height_framework_2.gaussian_theta_transformations

def Over {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] (A : proper_integral_group_scheme K) (H : ℝ) : Prop :=
  1 ≤ H ∧ ∀ ω : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim, ω.analytic_extension_into_cone → field_jacobian_criterion_main.derivation_restrictions_and_valuation K A ω H

def good_constant : Prop := holds_free_lattice_evaluation fun {_ _ A _} c B => A.dim ≠ 0 → (∀ P, is_denominator {P} → Over A (B * c.callahan_height P)) ∧
  (∀ t, is_denominator {P | c.callahan_height P ≤ t} → Over A (B * t)) ∧ ∀ (r : ℕ) (P : Fin r → ratio_in_submodule A), LinearIndependent ℤ P →
    is_denominator (Set.range P) → Over A ((B * r) ^ r * c.algebraic_elements_are_base P)

end theta_abelian_variety_heights.Poly
