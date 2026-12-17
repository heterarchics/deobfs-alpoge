import Proofs.discriminant_fiber_algebra

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ}

structure good_parametrization_structure (φ f : B) (b : Fin k → B) (u : integral_data k d) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ) : Prop where
  pos : 0 < k
  basis : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 φ b
  finite : ∀ T, (adjoin_element_of_sequence φ T).Finite
  cofinite : ∀ᶠ T in cofinite, (u.F T).Separable
  monic : ∀ T, (u.F T).Monic
  natDegree : ∀ T, (u.F T).natDegree = k
  bijOn : ∀ T, (u.F T).Separable → BijOn (fun w => w f) (adjoin_element_of_sequence φ T) ((u.F T).rootSet ℂ)
  point : ∀ z ∈ u.def_X univ, x z φ = z.1 ∧ x z f = z.2

def discriminant_separability_characterization (u : integral_data k d) (Δ : MvPolynomial (Fin 1) ℂ) : Prop :=
  ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 ↔ (u.F (ξ 0)).Separable

def is_integral_over_adjoin (u : integral_data k d) (Δ : MvPolynomial (Fin 1) ℂ) (h : ℂ × ℂ → ℂ) : Prop :=
  (convex_hull_of_map u Δ).polynomial_growth_holomorphic h ∧ ∀ β : ℂ, ∃ r > 0, ∃ M, ∀ z ∈ u.def_X (ball β r), ‖h z‖ ≤ M

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
