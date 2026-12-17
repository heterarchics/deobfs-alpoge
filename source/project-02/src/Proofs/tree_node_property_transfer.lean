module
public import Proofs.specialized_point_unit_product
public import Proofs.eigenvalue_neighborhood_prop

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem functor_with_localization_lift.tree_node_property_transfer (hF : addition_law_exists) (hρ : abelian_function_data ρ) {T : functor_structure ρ}
    (hT : ∀ j, T.good_parametrization_structure j) {t : ℕ} (X : functor_with_localization_lift T t) (hX : X.universal_mapping_property_condition) : X.reduced_system_existence := by
  obtain ⟨D⟩ := functor_with_localization_lift.chart_transition_jacobian_nonempty hT hX
  exact D.eigenvalue_property_neighborhood_homogeneous_units hF hρ hT

end valuation_height_bounds_3.derivation_height_main
