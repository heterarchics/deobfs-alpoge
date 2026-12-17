module
public import Proofs.dual_height_lattice_bound
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open CategoryTheory AlgebraicGeometry MonObj NumberField smooth_frame_approximation_height_bounds Dual

def locally_quasi_finite_condition {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : geometrically_integral_proper_over_spec L} (𝒩 : smooth_model_structure A R) :
    Prop := Surjective 𝒩.hom ∧ ∀ n : ℕ, 0 < n → ∃ f : 𝒩.left ⟶ 𝒩.left, LocallyQuasiFinite f ∧ f ≫ 𝒩.hom = 𝒩.hom ∧
      𝒩.build_monic_poly ≫ f = (𝟙 A.toOver ^ n).left ≫ 𝒩.build_monic_poly

def global_congruence_property : Prop := ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : geometrically_integral_proper_over_spec K)
  (m : transcendence_basis_data_gaussian_theta_transformations K A.functionField_abelian_scheme_morphisms A.dim) (𝒩 : smooth_model_structure A (𝓞 K)), m.place_good_condition →
  locally_quasi_finite_condition 𝒩 ∨ IsProper 𝒩.hom → ∀ H, height_bound_condition_smooth_frame_approximation_height_bounds m (𝒩.coeff_submodule (m.canonical_kahler_generator K A.functionField_abelian_scheme_morphisms)) H ↔
    base_change_transfer K A.functionField_abelian_scheme_morphisms fun L' K' _ _ _ _ _ => height_bound_condition_smooth_frame_approximation_height_bounds m (integral_form_conductor_set L' (𝓞 L') (m.canonical_kahler_generator L' K')) H

def uniform_bound_property_valuation_independence_main_theorems (C : ℕ → ℕ → ℕ → ℕ) : Prop := dual_height_bound_scheme C fun K _ _ A m H =>
  ∀ 𝒩 : smooth_model_structure A (𝓞 K), locally_quasi_finite_condition 𝒩 ∨ IsProper 𝒩.hom →
    height_bound_condition_smooth_frame_approximation_height_bounds m (𝒩.coeff_submodule (m.canonical_kahler_generator K A.functionField_abelian_scheme_morphisms)) H

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
