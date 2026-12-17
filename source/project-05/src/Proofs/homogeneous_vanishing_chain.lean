import Proofs.height_bound_polynomials
import Proofs.good_points_derivations
import Proofs.abelian_variety_nullstellensatz

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj valuation_height_bounds_4.derivation_height_main MvPolynomial

def closed_set_homogeneous_vanishing : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) (A : proper_integral_group_scheme K) (r : ℕ) (c : A.chart_data_matrix_quadratic_forms (r + 1)),
    (∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m → ∃ Z : Set A.X.left, IsClosed Z ∧
      ∀ P y, c.unit_ratio_condition P y → (Set.range P.left ⊆ Z ↔ aeval y q = 0)) ∧
    ∀ Y Z : Set A.X.left, IsClosed Y → IsClosed Z →
      (∀ P : A.pointed_stalk_hom (algebraMap K integral_log_derivative), Set.range P.left ⊆ Y → Set.range P.left ⊆ Z) → Y ⊆ Z

def finite_place_norm_bounds_2 : Prop := power_annihilation → elimination_data_jacobi_presentation → closed_set_homogeneous_vanishing → derivation_condition_holds →
  valuation_height_bounds_4.derivation_height_main.height_bound_single_polynomial → abelian_variety_computability.height_bound_single_polynomial

def valuations_heights : Prop := power_annihilation → homogeneous_eval_and_closed_set_polynomials → elimination_data_jacobi_presentation → closed_set_homogeneous_vanishing → derivation_condition_holds →
  valuation_height_bounds_4.derivation_height_main.height_bound_multiple_polynomials → abelian_variety_computability.height_bound_multiple_polynomials

end abelian_variety_computability
