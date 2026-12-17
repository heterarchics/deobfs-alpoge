import Proofs.reduced_basis_valuation
import Proofs.valuation_ring_hom_props_3

namespace bounded_height_framework.reduced_basis_valuation

open Module

theorem base_case_prop_j_holds : prop_j_reduced_basis_valuation := by
  intro _ hM hB L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' W hν hν'
  have hfin : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, homogeneous_submodule_as_span⟩ := basis_linear_independent_and_spans W
  have term_fgsusk : admissible_norm ν (Submodule.span Ω (Set.range (lift_to_extended_index W))) := by rw [homogeneous_submodule_as_span]; exact hν
  have h_admissible_norm_5 : admissible_norm ν' (Submodule.span Ω (Set.range (lift_to_extended_index W))) := by rw [homogeneous_submodule_as_span]; exact hν'
  have h1 := hB L Ω t hb V V' V'' ν (finrank Ω W) (lift_to_extended_index W) term_fgsusk hi
  have h2 := hB L Ω t hb V V' V'' ν' (finrank Ω W) (lift_to_extended_index W) h_admissible_norm_5 hi
  have hML := hM L Ω t hb
  refine ⟨finite_dg_structure.map₂ hML.both (fun x y => x - y) (by simp) h1.1 h2.1, ?_⟩
  unfold volume_of_submodule
  rw [← hML.integral_axioms_2.sub_2 hML.both h1.1 h2.1]
  rfl

end bounded_height_framework.reduced_basis_valuation
