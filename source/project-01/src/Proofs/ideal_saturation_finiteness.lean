import Proofs.diophantine_axiom_framework
import Proofs.homogeneous_poly_finiteness

set_option autoImplicit false

open MvPolynomial

namespace ideal_saturation_main_theorems

theorem main_finiteness_chain : ∀ a b, height_bound_theorem a b → computable_enumeration_number_fields a b := by
  intro a b h N n d K _ _ S
  obtain ⟨c, h⟩ := h N n d (Module.finrank ℚ K)
  have hf : {f : MvPolynomial (Fin N) K | f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤
      c * (1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(NumberField.discr K : ℝ)|)}.Finite :=
    derivation_frame_existence.pair_factorization_definitions.fin (derivation_frame_existence.pair_factorization_definitions.nilpotent_ideal_membership _)
  refine ⟨(hf.finite_subsets.image fun G => saturation_2 (Ideal.span G)).toFinset, fun I hI hl hg => ?_⟩
  obtain ⟨g, G, h1, h2⟩ := h K rfl S I hI hl hg
  refine ⟨g, (Set.Finite.mem_toFinset _).2 ⟨G, h2, ?_⟩⟩
  ext f
  exact (h1 f).symm

end ideal_saturation_main_theorems
