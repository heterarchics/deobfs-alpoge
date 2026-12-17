import Proofs.abelian_variety_coset_cover
import Proofs.group_law_structure

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField valuation_height_bounds_3.derivation_height_main MvPolynomial

def power_annihilation : Prop :=
  ∀ (K : setup_hypotheses_bundle) (A : proper_integral_group_scheme K) (r : ℕ) (c : A.chart_data_matrix_quadratic_forms (r + 1)),
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (T : functor_structure ρ)
      (e : Additive (A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main)) ≃+ T.tree_truncation_data hypothesis_bundle_discriminant_height_main), abelian_function_data ρ ∧ (∀ j, T.good_parametrization_structure j) ∧
      ∀ P y, T.compatibility_condition_extension_data_boundedness (e (.ofMul P)) y ↔ c.unit_ratio_condition P y

def homogeneous_eval_and_closed_set_polynomials : Prop :=
  ∀ (K : setup_hypotheses_bundle) (A : proper_integral_group_scheme K) (r : ℕ) (c : A.chart_data_matrix_quadratic_forms (r + 1)) (X : Set A.X.left), IsClosed X →
    ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), abelian_function_data σ ∧
      ∀ P y, c.unit_ratio_condition P y → (Set.range P.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0)

def finite_level_property : Prop := ∀ (K : setup_hypotheses_bundle) [NumberField K] (A : proper_integral_group_scheme K), ∃ m, Nonempty (A.chart_data_matrix_quadratic_forms m)

def implies_opaque_via_namespace : Prop :=
  finite_level_property → power_annihilation → homogeneous_eval_and_closed_set_polynomials → property_jacobian_ideal → all_values_empty_derivation_height_main → trivially_true_predicate

def implies_opaque_from_opaque : Prop := power_annihilation → homogeneous_eval_and_closed_set_polynomials → property_jacobian_ideal → uniform_height_bound_existence_derivation_height_main → height_bound_statement_diophantine_geometry_main_2

end abelian_variety_computability
