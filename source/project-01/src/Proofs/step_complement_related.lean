module

public import Proofs.submodule_map_lattice

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R] {M : finite_strict_complete_distance.{u} R}

theorem filtration_step_compl {x x' : M.F} (h : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair x x') {a : ℝ} (ha : x.ad_equiv_t_scalar_action {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  obtain ⟨e, he, h₁, h₂⟩ := idempotent_decomposition_from_equivalence h a ha
  rw [← h₁, ← h₂]
  exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_top_idempotent_compl he

end finite_strict_complete_distance
end entropy_decomposition_determinant
