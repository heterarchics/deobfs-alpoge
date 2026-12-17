import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree

open Filter Module special_subvariety_dynamical_conjectures
open scoped Classical

theorem prop_single_implication_a_instance : single_implication_a := by
  intro P I U K _ _ _ φ κ _ a hφ _ S T hS hT f hf
  obtain ⟨s, hsS, hs0⟩ := hS
  obtain ⟨t, htT, height_of_finite_family_nonneg⟩ := hT
  filter_upwards [generic_property_lifts_to_family hφ hf, hφ.map_ne_zero_2 hs0, hφ.map_ne_zero_2 height_of_finite_family_nonneg] with i hi hsi hti
  intro E _ _ _ T' opaque_X_property_from_group_data
  have hS := (P.sum E T' S (fun x : S => φ i x) fun x => opaque_X_property_from_group_data x (Finset.mem_union_left _ x.2)).1
    fun h => hsi (congrFun h ⟨s, hsS⟩)
  have hT := (P.sum E T' T (fun x : T => φ i x) fun x => opaque_X_property_from_group_data x (Finset.mem_union_right _ x.2)).1
    fun h => hti (congrFun h ⟨t, htT⟩)
  have hfe : (fun v => f ⟨dual_algebraic_closure_Q, φ i, v⟩) =
      fun v => Real.log (⨆ x : S, v (φ i x)) - Real.log (⨆ x : T, v (φ i x)) := funext hi
  refine ⟨?_, ?_⟩
  · refine (hS.1.union hT.1).subset fun v frame_derivative_formula => ?_
    rw [Function.mem_support, hi] at frame_derivative_formula
    exact Function.support_sub (fun v => Real.log (⨆ x : S, T'.fin v (φ i x)))
      (fun v => Real.log (⨆ x : T, T'.fin v (φ i x))) frame_derivative_formula
  · rw [hfe]
    have hsum : ∀ g h : AbsoluteValue dual_algebraic_closure_Q ℝ → ℝ, (Function.support fun v => g (T'.fin v)).Finite →
        (Function.support fun v => h (T'.fin v)).Finite →
        T'.sum_phi (fun v => g v - h v) = T'.sum_phi g - T'.sum_phi h := by
      intro g h hg hh
      simp only [Ext.sum_phi, mul_sub, Finset.sum_sub_distrib, finsum_sub_distrib hg hh]
      ring
    rw [hsum _ _ hS.1 hT.1, hS.2, hT.2]
    simp only [has_transition]
    ring

end bounded_height_framework.scheme_height_bounds.binary_tree
