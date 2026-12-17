import Proofs.bounded_monic_evaluation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.M
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation
variable (F : ℕ → ℕ)
def main_axiom_system : Prop := universal_under_hypothesis fun T m R => ∀ (ξ x : T.X) (g h : T.R), field_data ξ → h ∈ T.span_implies m.Γ → T.ev x h ≠ 0 →
  triangular_group_structure ℂ R (variable_radius_two m ξ) (T.ev ξ g / T.ev ξ h) → triangular_group_structure ℂ (F R) (variable_radius_two m x) (T.ev x g / T.ev x h)
def analytic_function_polynomial_vanishing : Prop := universal_under_hypothesis fun T m R => ∀ x I τ f b, is_bounded_element_bounded_integer_matrix_constructions m R x → T.ev x (m.z (I 0) * m.J I) ≠ 0 → tau_condition m x I τ → bounded_moment_condition m R f →
  vanishing_ideal_cone_geometry (F R) (MvPowerSeries.coeff (.single b 1) (τ f))
def subring_containment_property : Prop := ∀ (T : structure_equiv_lift) (m : T.main_structure_graded_algebra_evaluation_complex) R (E : Finset T.R), (∀ f ∈ E, bounded_moment_condition m R f) →
  ∃ A, valuation_frobenius_approximation.OpSubgroupStructure m A ∧ (∀ f ∈ E, f ∈ T.span_implies A) ∧ A.relIndex m.Γ ∣ R.factorial ^ E.card

end fast_growing_bounds_algebraic.M
