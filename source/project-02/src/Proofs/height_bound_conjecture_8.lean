module
public import Proofs.smooth_variety_rational_points

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry NumberField Module

def height_bound_conjecture_kahler_differential_scheme_theory : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k)
    (D : V.X.IdealSheafData), is_regular_embedding D →
  ∀ (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    (∀ i, V.ideal_sheaf_vanishing_condition D a (ω i)) →
  ∀ (r : ℕ) (ε : ℝ), 0 < ε → ∃ (Z : TopologicalSpace.Closeds V.X) (C : ℝ), Z ≠ ⊤ ∧
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r →
  ∀ P : V.pointed_stalk_hom F, P.pt ∉ Z → P.pt ∉ D.support →
  ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), V_structure.projective_coordinate_condition P V.coord y →
    V_structure.projective_coordinate_condition P ω z →
    Height.logHeight z / finrank k F ≤ V.normalized_height_sum D y +
      (Real.log |(discr F : ℝ)| / finrank k F - Real.log |(discr k : ℝ)|) +
      (a + ε) * (Height.logHeight y / finrank k F) + C

def height_bound_implication_kahler_differential_scheme_theory : Prop := diophantine_approximation_height_bounds.affine_slope_growth_bound_diophantine_approximation_height_bounds → height_bound_conjecture_kahler_differential_scheme_theory

end bounded_height_framework.V.extended_scheme_height_properties
