import Mathlib

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.connected_components_via_quotient

theorem connected_component_from_quotient_relation {α ι : Type*} [TopologicalSpace α]
    {X : Set α} {r : ι → ι → Prop} (g : ι → α) (hg : ∀ i, g i ∈ X)
    (reduce_polynomial_identity_to_S : ∀ i j, r i j → g j ∈ connectedComponentIn X (g i))
    {i j : ι} (h : Quot.mk r i = Quot.mk r j) : g j ∈ connectedComponentIn X (g i) := by
  have he := Quot.eqvGen_exact h
  clear h
  induction he with
  | rel x y hxy => exact reduce_polynomial_identity_to_S x y hxy
  | refl x => exact mem_connectedComponentIn (hg x)
  | symm x y _ ih =>
    rw [← connectedComponentIn_eq ih]
    exact mem_connectedComponentIn (hg x)
  | trans x y z _ _ ih₁ ih₂ =>
    rw [connectedComponentIn_eq ih₁]
    exact ih₂

theorem card_connected_components_eq_card_quot {α ι : Type*} [TopologicalSpace α]
    {X : Set α} {r : ι → ι → Prop} (Φ : α → Quot r) (hΦ : ∀ z ∈ X, ∀ᶠ z' in 𝓝[X] z, Φ z' = Φ z)
    (g : ι → α) (hg : ∀ i, g i ∈ X) (h_term_neg_result : ∀ i, Φ (g i) = Quot.mk r i)
    (reduce_polynomial_identity_to_S : ∀ i j, r i j → g j ∈ connectedComponentIn X (g i))
    (hcover : ∀ z ∈ X, ∃ i, g i ∈ connectedComponentIn X z) :
    Nat.card (ConnectedComponents X) = Nat.card (Quot r) := by
  have hloc : IsLocallyConstant (fun z : X => Φ z) := by
    refine IsLocallyConstant.iff_eventually_eq _ |>.2 fun z => ?_
    have := hΦ z z.2
    rw [← map_nhds_subtype_val] at this
    exact this
  have hmem : ∀ z w : X, (w : α) ∈ connectedComponentIn X z → w ∈ connectedComponent z := by
    intro z w hw
    rw [connectedComponentIn_eq_image z.2] at hw
    obtain ⟨w', hw', hww'⟩ := hw
    have : w' = w := Subtype.ext hww'
    exact this ▸ hw'
  have complex_sign_to_zmod2 : ∀ z w : X, w ∈ connectedComponent z → Φ w = Φ z := fun z w hw =>
    hloc.apply_eq_of_isPreconnected isPreconnected_connectedComponent hw
      mem_connectedComponent
  let F : ConnectedComponents X → Quot r := Quotient.lift (fun z : X => Φ z) fun z w hzw => by
    have : w ∈ connectedComponent z := by
      have h_diff_ne_zero : connectedComponent z = connectedComponent w := hzw
      rw [h_diff_ne_zero]
      exact mem_connectedComponent
    exact (complex_sign_to_zmod2 z w this).symm
  refine Nat.card_eq_of_bijective F ⟨fun c c' h_sum_bound_19 => ?_, fun q => ?_⟩
  · induction c using Quotient.inductionOn with | h z => ?_
    induction c' using Quotient.inductionOn with | h w => ?_
    obtain ⟨i, hi⟩ := hcover z z.2
    obtain ⟨j, hj⟩ := hcover w w.2
    have hzi := hmem z ⟨g i, hg i⟩ hi
    have w_nonzero := hmem w ⟨g j, hg j⟩ hj
    have hij : Quot.mk r i = Quot.mk r j := by
      have e1 := complex_sign_to_zmod2 z _ hzi
      have e2 := complex_sign_to_zmod2 w _ w_nonzero
      simp only [h_term_neg_result] at e1 e2
      rw [e1, e2]
      exact h_sum_bound_19
    have hgij := hmem ⟨g i, hg i⟩ ⟨g j, hg j⟩
      (connected_component_from_quotient_relation g hg reduce_polynomial_identity_to_S hij)
    apply ConnectedComponents.coe_eq_coe.2
    rw [connectedComponent_eq hzi, connectedComponent_eq hgij, ← connectedComponent_eq w_nonzero]
  · induction q using Quot.ind with | mk i => ?_
    exact ⟨ConnectedComponents.mk ⟨g i, hg i⟩, h_term_neg_result i⟩

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.connected_components_via_quotient
