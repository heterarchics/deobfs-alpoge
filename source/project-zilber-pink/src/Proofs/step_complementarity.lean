module

public import Proofs.submodule_seminorm_lattice

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R}

theorem step_compl {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') {a : ℝ} (ha : x.measure_m_equals_opaque_constant {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) :=
  h.is_compl ha
end finite_strict_complete_distance
end entropy_decomposition_determinant
