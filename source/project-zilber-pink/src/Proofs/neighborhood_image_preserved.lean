import Mathlib
import Proofs.irreducible_component_dimension
set_option autoImplicit false

namespace matrix_quadratic_form_bounds.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {R : A → A → Prop}

private theorem ring_like_structure_on_relation.neighborhood_subset_base {W : Set A} (hW : ring_like_structure_on_relation X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private theorem image_monotone_in_set {W W' : Set A} (h : W ⊆ W') : g_S_bound R W ⊆ g_S_bound R W' := by
  rintro τ' ⟨τ, hτ, hR⟩
  exact ⟨τ, h hτ, hR⟩

private theorem relation_structure.computable_reverse (h : relation_structure X 𝓕 R) : relation_structure X 𝓕 (flip R) where
  mem τ τ' hR := (h.mem τ' τ hR).symm
  left τ hτ := by
    obtain ⟨τ', hR⟩ := h.right τ hτ
    exact ⟨τ', hR⟩
  right τ' hτ' := by
    obtain ⟨τ, hR⟩ := h.left τ' hτ'
    exact ⟨τ, hR⟩
  fwd f hf := by
    obtain ⟨f', hf', hiff⟩ := h.bwd f hf
    exact ⟨f', hf', fun τ τ' hR => (hiff τ' τ hR).symm⟩
  bwd f' hf' := by
    obtain ⟨f, hf, hiff⟩ := h.fwd f' hf'
    exact ⟨f, hf, fun τ τ' hR => (hiff τ' τ hR).symm⟩

private theorem relation_structure.neighborhood_image_membership (h : relation_structure X 𝓕 R) {W : Set A} (hW : ring_like_structure_on_relation X 𝓕 W) {τ τ' : A}
    (hR : R τ τ') (hτ' : τ' ∈ g_S_bound R W) : τ ∈ W := by
  obtain ⟨T, hT, rfl⟩ := hW
  obtain ⟨σ, hσ, h_sigma_prop⟩ := hτ'
  refine ⟨(h.mem τ τ' hR).1, fun f hf => ?_⟩
  obtain ⟨f', -, hiff⟩ := h.fwd f (hT hf)
  exact (hiff τ τ' hR).2 ((hiff σ τ' h_sigma_prop).1 (hσ.2 f hf))

private theorem relation_structure.image_of_neighborhood_is_neighborhood (h : relation_structure X 𝓕 R) {W : Set A} (hW : ring_like_structure_on_relation X 𝓕 W) :
    ring_like_structure_on_relation X 𝓕 (g_S_bound R W) := by
  obtain ⟨T, hT, rfl⟩ := hW
  refine ⟨{f' | f' ∈ 𝓕 ∧ ∃ f ∈ T, ∀ τ τ', R τ τ' → (f τ = 0 ↔ f' τ' = 0)}, fun f' hf' => hf'.1, ?_⟩
  ext τ'
  constructor
  · rintro ⟨τ, hτ, hR⟩
    refine ⟨(h.mem τ τ' hR).2, ?_⟩
    rintro f' ⟨-, f, hf, hiff⟩
    exact (hiff τ τ' hR).1 (hτ.2 f hf)
  · rintro ⟨hτ', h_homogeneous_in_set⟩
    obtain ⟨τ, hR⟩ := h.right τ' hτ'
    refine ⟨τ, ⟨(h.mem τ τ' hR).1, fun f hf => ?_⟩, hR⟩
    obtain ⟨f', hf', hiff⟩ := h.fwd f (hT hf)
    exact (hiff τ τ' hR).2 (h_homogeneous_in_set f' ⟨hf', f, hf, hiff⟩)

private theorem relation_structure.double_image_eq_identity (h : relation_structure X 𝓕 R) {W : Set A} (hW : ring_like_structure_on_relation X 𝓕 W) :
    g_S_bound (flip R) (g_S_bound R W) = W := by
  ext τ
  constructor
  · rintro ⟨τ', hτ', hR⟩
    exact h.neighborhood_image_membership hW hR hτ'
  · intro hτ
    obtain ⟨τ', hR⟩ := h.left τ (hW.neighborhood_subset_base hτ)
    exact ⟨τ', ⟨τ, hτ, hR⟩, hR⟩

private theorem relation_structure.closed_image_preserved (h : relation_structure X 𝓕 R) {W : Set A} (hW : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) :
    is_irreducible_component_irreducible_component_dimension_3 X 𝓕 (g_S_bound R W) := by
  obtain ⟨w_continuous_on, ⟨τ, hτ⟩, hirr⟩ := hW
  refine ⟨h.image_of_neighborhood_is_neighborhood w_continuous_on, ?_, fun Y Z hY one_point_weighted_sum_probabilistic_independence_bounds map_eq_target => ?_⟩
  · obtain ⟨τ', hR⟩ := h.left τ (w_continuous_on.neighborhood_subset_base hτ)
    exact ⟨τ', τ, hτ, hR⟩
  have hr := h.computable_reverse
  have hcover : W ⊆ g_S_bound (flip R) Y ∪ g_S_bound (flip R) Z := by
    intro σ hσ
    obtain ⟨σ', hR⟩ := h.left σ (w_continuous_on.neighborhood_subset_base hσ)
    rcases map_eq_target ⟨σ, hσ, hR⟩ with hY' | hZ'
    · exact Or.inl ⟨σ', hY', hR⟩
    · exact Or.inr ⟨σ', hZ', hR⟩
  rcases hirr _ _ (hr.image_of_neighborhood_is_neighborhood hY) (hr.image_of_neighborhood_is_neighborhood one_point_weighted_sum_probabilistic_independence_bounds) hcover with hW' | hW'
  · left
    exact (image_monotone_in_set hW').trans (hr.double_image_eq_identity hY).subset
  · right
    exact (image_monotone_in_set hW').trans (hr.double_image_eq_identity one_point_weighted_sum_probabilistic_independence_bounds).subset

private theorem relation_structure.closure_subset_image_closure (h : relation_structure X 𝓕 R) (W : Set A) :
    irreducible_chain_indices X 𝓕 W ⊆ irreducible_chain_indices X 𝓕 (g_S_bound R W) := by
  rintro n ⟨c, hc, hsub⟩
  refine ⟨fun i => g_S_bound R (c i), fun i j hij => ?_, fun i => ⟨h.closed_image_preserved (hsub i).1,
    image_monotone_in_set (hsub i).2⟩⟩
  have hlt : c i < c j := hc hij
  refine lt_of_le_of_ne (image_monotone_in_set hlt.le) fun heq => hlt.ne ?_
  rw [← h.double_image_eq_identity (hsub i).1.1, ← h.double_image_eq_identity (hsub j).1.1]
  exact congrArg (g_S_bound (flip R)) heq

end matrix_quadratic_form_bounds.F

theorem matrix_quadratic_form_bounds.F.complex_combinatorial_property_main_result : matrix_quadratic_form_bounds.F.lie_algebra_padic_definitions := by
  intro A X 𝓕 R h
  refine ⟨h.computable_reverse, fun W hW => ⟨h.image_of_neighborhood_is_neighborhood hW, fun τ τ' hR => ⟨fun hτ => ⟨τ, hτ, hR⟩,
    h.neighborhood_image_membership hW hR⟩, h.double_image_eq_identity hW, h.closed_image_preserved, ?_⟩⟩
  refine le_antisymm ?_ (h.closure_subset_image_closure W)
  have := h.computable_reverse.closure_subset_image_closure (g_S_bound R W)
  rwa [h.double_image_eq_identity hW] at this

