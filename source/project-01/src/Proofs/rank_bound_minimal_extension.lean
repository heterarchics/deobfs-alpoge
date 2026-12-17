import Mathlib
import Proofs.irreducible_component_dimension
set_option autoImplicit false

namespace matrix_quadratic_form_bounds.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {is_toric_image_set : Set A → Prop}

private theorem rank_bound_by_dim_difference_rank_dimension_growth {W T : Set A} (hT : is_toric_image_set T) (h_witness_129 : W ⊆ T) :
    codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W ≤ (dim X 𝓕 T : ℤ) - dim X 𝓕 W := by
  unfold codimension_irreducible_component_dimension_3
  have h : sInf {n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ dim X 𝓕 S = n} ≤ dim X 𝓕 T :=
    Nat.sInf_le ⟨T, hT, h_witness_129, rfl⟩
  omega

private theorem exists_minimal_complement_realizing_rank
    (hmono : ∀ W W', W ⊆ W' → dim X 𝓕 W ≤ dim X 𝓕 W')
    (h_cover_8 : ∀ W, is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → ∃ S, IsLeast {S | is_toric_image_set S ∧ W ⊆ S} S) {W : Set A}
    (hW : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) :
    ∃ T, is_toric_image_set T ∧ W ⊆ T ∧ (∀ T', is_toric_image_set T' → W ⊆ T' → T ⊆ T') ∧
      codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W = (dim X 𝓕 T : ℤ) - dim X 𝓕 W := by
  obtain ⟨T, ⟨hT, h_witness_129⟩, ideal_restriction_norm_bound⟩ := h_cover_8 W hW
  refine ⟨T, hT, h_witness_129, fun T' h₁ h₂ => ideal_restriction_norm_bound ⟨h₁, h₂⟩, ?_⟩
  unfold codimension_irreducible_component_dimension_3
  have kernel_nonzero : ({n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ dim X 𝓕 S = n} : Set ℕ).Nonempty :=
    ⟨_, T, hT, h_witness_129, rfl⟩
  obtain ⟨S, hS, h_tau_3, hSn⟩ := Nat.sInf_mem kernel_nonzero
  have h₁ : sInf {n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ dim X 𝓕 S = n} ≤ dim X 𝓕 T :=
    Nat.sInf_le ⟨T, hT, h_witness_129, rfl⟩
  have h₂ : dim X 𝓕 T ≤ dim X 𝓕 S := hmono _ _ (ideal_restriction_norm_bound ⟨hS, h_tau_3⟩)
  have h₃ : sInf {n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ dim X 𝓕 S = n} = dim X 𝓕 T := by omega
  rw [h₃]

theorem height_submodule_implies_matrix_2x2_invariant : height_bound_implications → axiomatization_bundle := by
  intro h1 A X 𝓕 is_toric_image_set hN hS0 h_intro_param_5 S V hS hV h_moment_condition
  obtain ⟨-, -, -, hmono, integrality_under_hasse_derivative_property⟩ := h1 A X 𝓕 hN
  have hlt : ∀ W W', is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W' → W ⊂ W' →
      dim X 𝓕 W < dim X 𝓕 W' := fun W W' hW hW' h => (integrality_under_hasse_derivative_property W hW).2 W' hW' h
  refine ⟨{Q | is_maximal_irreducible_in X 𝓕 is_toric_image_set V Q ∧ defect_condition X 𝓕 is_toric_image_set S V Q},
    (h_intro_param_5 V hV).subset fun Q hQ => hQ.1, fun Q hQ => hQ.2, ?_⟩
  rintro W ⟨T, hT, -, h_witness_124, hdim⟩
  have hW : is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W := h_witness_124.prop.1
  have hWV : W ⊆ V := fun x hx => (h_witness_124.prop.2 hx).1
  have h_witness_129 : W ⊆ T := fun x hx => (h_witness_124.prop.2 hx).2
  have h_inner_sum_lt_dim : codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W < (dim X 𝓕 S : ℤ) - dim X 𝓕 V := by
    have := rank_bound_by_dim_difference_rank_dimension_growth (X := X) (𝓕 := 𝓕) hT h_witness_129
    omega
  set D : Set ℕ := {d | ∃ W', is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W' ∧ W ⊆ W' ∧ W' ⊆ V ∧
    codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W' ≤ codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W ∧ dim X 𝓕 W' = d}
  have h_d_nonempty : D.Nonempty := ⟨_, W, hW, subset_rfl, hWV, le_rfl, rfl⟩
  have h_bdd_above : BddAbove D := ⟨dim X 𝓕 V, by
    rintro _ ⟨W', -, -, h_witness_37, -, rfl⟩
    exact hmono _ _ h_witness_37⟩
  obtain ⟨U, hU, hWU, hUV, h_ssup_mem, hdU⟩ := Nat.sSup_mem h_d_nonempty h_bdd_above
  have h_alg_independent_7 : is_maximal_irreducible_in X 𝓕 is_toric_image_set V U := by
    refine ⟨hU, hUV, fun U' hU' hUU' h_covering_2 => ?_⟩
    by_contra hcon
    rw [not_lt] at hcon
    have hmem : dim X 𝓕 U' ∈ D := ⟨U', hU', hWU.trans hUU'.subset, h_covering_2, hcon.trans h_ssup_mem, rfl⟩
    have h₁ := le_csSup h_bdd_above hmem
    have h₂ := hlt _ _ hU hU' hUU'
    omega
  obtain ⟨T', hT', hUT', h_cover_8, minimal_complement_rank⟩ := exists_minimal_complement_realizing_rank hmono hS0.2 hU
  refine ⟨U, ⟨h_alg_independent_7, T', hT', h_cover_8 S hS (hUV.trans h_moment_condition),
    ⟨⟨hU, Set.subset_inter hUV hUT'⟩, ?_⟩, ?_⟩, hWU⟩
  · rintro Y ⟨hY, h_witness_93⟩ hUY
    by_contra hermitian_diag_result
    have hss : U ⊂ Y := ⟨hUY, hermitian_diag_result⟩
    have h₁ := h_alg_independent_7.2.2 Y hY hss (h_witness_93.trans Set.inter_subset_left)
    have h₂ := rank_bound_by_dim_difference_rank_dimension_growth (X := X) (𝓕 := 𝓕) hT'
      (h_witness_93.trans Set.inter_subset_right)
    have h₃ := hlt _ _ hU hY hss
    omega
  · omega

end matrix_quadratic_form_bounds.F
