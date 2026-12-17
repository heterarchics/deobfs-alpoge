import Proofs.height_bound_polynomials_2
import Proofs.good_points_derivations
import Proofs.abelian_variety_nullstellensatz

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj valuation_height_bounds_3.derivation_height_main MvPolynomial

def liouville_zero_set_property : Prop :=
  ∀ (K : setup_hypotheses_bundle) (A : proper_integral_group_scheme K) (r : ℕ) (c : A.chart_data_matrix_quadratic_forms (r + 1)),
    (∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m → ∃ Z : Set A.X.left, IsClosed Z ∧
      ∀ P y, c.unit_ratio_condition P y → (Set.range P.left ⊆ Z ↔ aeval y q = 0)) ∧
    ∀ Y Z : Set A.X.left, IsClosed Y → IsClosed Z →
      (∀ P : A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main), Set.range P.left ⊆ Y → Set.range P.left ⊆ Z) → Y ⊆ Z

def finite_place_norm_bounds_2 : Prop := power_annihilation → property_jacobian_ideal → liouville_zero_set_property → derivation_condition_holds →
  valuation_height_bounds_3.derivation_height_main.height_bound_single_polynomial → abelian_variety_computability.height_bound_single_polynomial

def valuations_heights : Prop := power_annihilation → homogeneous_eval_and_closed_set_polynomials → property_jacobian_ideal → liouville_zero_set_property → derivation_condition_holds →
  valuation_height_bounds_3.derivation_height_main.height_bound_multiple_polynomials → abelian_variety_computability.height_bound_multiple_polynomials

end abelian_variety_computability
