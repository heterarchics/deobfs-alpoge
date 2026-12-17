import Proofs.chart_height_diophantine
import Proofs.abelian_variety_nullstellensatz
import Proofs.functor_localization_lift

namespace abelian_variety_computability.torque_structure

open CategoryTheory AlgebraicGeometry MonObj NumberField valuation_height_bounds_4.derivation_height_main MvPolynomial

def existence_of_polynomial_parametrization : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (G : torque_structure K), ∃ (r n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)
    (T : functor_structure ρ) (X : functor_with_localization_lift T G.t) (ψ : ∀ (R : Type) [CommRing R] [Algebra K R],
      X.tree_truncation_data R ≃+ Additive (Over.mk (spec_map_of_ring_hom_abelian_variety_computability (algebraMap K R)) ⟶ G.X)), aeval_scaling_coefficients ρ ∧ (∀ j, T.chart_covering_bijection j) ∧
      ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : X.tree_truncation_data R),
        (ψ S (X.map f P)).toMul.left = spec_map_of_ring_hom_abelian_variety_computability (f : R →+* S) ≫ (ψ R P).toMul.left

def over_category_monomial : Prop := finite_level_property → existence_of_polynomial_parametrization

def scheme_lifts_and_open_cover : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) (G : torque_structure K) (r : ℕ) (κ : Type) (ρ : κ → MvPolynomial (Fin (r + 1)) K)
    (T : functor_structure ρ) (ψ : ∀ (R : Type) [CommRing R] [Algebra K R],
      T.tree_truncation_data R ≃+ Additive (Over.mk (spec_map_of_ring_hom_abelian_variety_computability (algebraMap K R)) ⟶ G.X)),
    (∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T.tree_truncation_data R),
      (ψ S (T.map f P)).toMul.left = spec_map_of_ring_hom_abelian_variety_computability (f : R →+* S) ≫ (ψ R P).toMul.left) →
    (∃ c : G.chart_data_matrix_quadratic_forms (r + 1), (∀ o, c.chart_covering_bijection o ↔ T.chart_covering_bijection o) ∧
      ∀ P y, T.compatibility_condition_extension_data_boundedness P y ↔ c.unit_ratio_condition (ψ integral_log_derivative P).toMul y) ∧
    ∀ X : Set G.X.left, IsClosed X → ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), aeval_scaling_coefficients σ ∧
      ∀ P y, T.compatibility_condition_extension_data_boundedness P y → (Set.range (ψ integral_log_derivative P).toMul.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0)

def chain_to_opaque_conclusion : Prop := existence_of_polynomial_parametrization → reduction_existence_claim → main_existence_claim_derivation_height_main → scheme_lifts_and_open_cover → diophantine_approximation_statement_diophantine_geometry_main_2

def implies_opaque_from_opaque : Prop := diophantine_approximation_statement_diophantine_geometry_main_2 → uniform_height_bound_existence_derivation_height_main → height_bound_statement_diophantine_geometry_main_2

def implies_opaque_via_namespace : Prop := diophantine_approximation_statement_diophantine_geometry_main_2 → valuation_height_bounds_4.derivation_height_main.trivially_true_predicate → trivially_true_predicate

end abelian_variety_computability.torque_structure
