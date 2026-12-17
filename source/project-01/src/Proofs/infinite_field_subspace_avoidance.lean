module

public import Proofs.associated_prime_height_one

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

theorem infinite_field_nonzero_avoidance_integral_closure_weighted_homogeneous_3 : infinite_field_nonzero_avoidance_integral_closure_weighted_homogeneous_2 := by
  intro k E _ _ _ _ V F hV hF
  by_contra! h
  obtain ⟨i, hi⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ
    (p := fun i : Option F => i.elim ⊥ fun U => U.1.comap V.subtype) <| by
    refine Set.eq_univ_of_forall fun c => Set.mem_iUnion.mpr ?_
    by_cases hc : (c : E) = 0
    · exact ⟨none, by simp [Subtype.ext_iff, hc]⟩
    · obtain ⟨U, hU, hcU⟩ := h c c.2 hc
      exact ⟨some ⟨U, hU⟩, hcU⟩
  cases i with
  | none =>
    refine hV ((Submodule.eq_bot_iff V).mpr fun x hx => ?_)
    have : (⟨x, hx⟩ : V) ∈ (⊥ : Submodule k V) := hi.ge Submodule.mem_top
    simpa using this
  | some U =>
    exact hF U.1 U.2 fun x hx => hi.ge (Submodule.mem_top (x := (⟨x, hx⟩ : V)))

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous
