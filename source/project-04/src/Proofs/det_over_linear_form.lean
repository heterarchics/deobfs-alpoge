module
public import Proofs.torsion_bound_weierstrass
public import Proofs.torsion_embedding_lattice
public import Proofs.weierstrass_point_map
public import Proofs.curve_point_map

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

noncomputable def determinant_over_linear_form (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) : ℂ :=
  (X.det : ℂ) / ((X 1 0 : ℂ) * τ + X 1 1)

end valuation_height_bounds_4.entropy_structure
