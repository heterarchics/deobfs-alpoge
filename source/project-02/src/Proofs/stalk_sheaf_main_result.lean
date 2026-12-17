module

public import Proofs.kahler_derivations_basis

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry V_structure

theorem v_main_result : stalk_sheaf_implication_chain := by
  intro _ h_intro_86 weight_decomposition_proximity_2 k _ _ V x hx c y hy
  obtain ⟨h, hgen⟩ := h_intro_86 k V x hx c y hy
  refine ⟨h, fun ω ⟨T, e, a, hω⟩ => ?_⟩
  obtain ⟨s, hs⟩ := weight_decomposition_proximity_2 k V.K (V.X.presheaf.stalk x) V.dim (fun i => y (Fin.cast h.symm i))
    hgen T e a
  exact ⟨s, hω.trans hs⟩

end bounded_height_framework.V.extended_scheme_height_properties
