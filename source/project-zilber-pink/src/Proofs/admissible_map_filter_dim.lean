import Mathlib
import Proofs.theta_series_local_chart

set_option autoImplicit false

namespace theta_series_lie_algebra.K.admissible_map_filter

open matrix_quadratic_form_bounds

section Gen
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}

theorem subset_X {W : Set A} (h : F.ring_like_structure_on_relation X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun τ hτ => hτ.1

theorem filter_inter_x {Y Z : Set A} (hY : F.ring_like_structure_on_relation X 𝓕 Y) (one_point_weighted_sum_probabilistic_independence_bounds : F.ring_like_structure_on_relation X 𝓕 Z) : F.ring_like_structure_on_relation X 𝓕 (Y ∩ Z) := by
  obtain ⟨T1, h1, rfl⟩ := hY
  obtain ⟨iterated_tower_bounds, h2, rfl⟩ := one_point_weighted_sum_probabilistic_independence_bounds
  refine ⟨T1 ∪ iterated_tower_bounds, Set.union_subset h1 h2, ?_⟩
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hx, ha⟩, -, hb⟩
    exact ⟨hx, fun f hf => hf.elim (ha f) (hb f)⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun f hf => h f (Or.inl hf)⟩, hx, fun f hf => h f (Or.inr hf)⟩

theorem star_filter_monotone {W₁ W₂ : Set A} (h : W₁ ⊆ W₂) : F.irreducible_chain_indices X 𝓕 W₁ ⊆ F.irreducible_chain_indices X 𝓕 W₂ := by
  rintro n ⟨c, hc, hcs⟩
  exact ⟨c, hc, fun i => ⟨(hcs i).1, (hcs i).2.trans h⟩⟩

theorem zero_mem_domain {W : Set A} (hW : F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W) : 0 ∈ F.irreducible_chain_indices X 𝓕 W :=
  ⟨fun _ => W, fun i j hij => absurd hij (by rw [Fin.lt_def]; have := i.2; have := j.2; omega), fun _ => ⟨hW, subset_rfl⟩⟩

theorem dim_monotone {W₁ W₂ : Set A} (hb : BddAbove (F.irreducible_chain_indices X 𝓕 W₂)) (hW₁ : F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W₁) (h : W₁ ⊆ W₂) :
    F.dim X 𝓕 W₁ ≤ F.dim X 𝓕 W₂ :=
  csSup_le_csSup hb ⟨0, zero_mem_domain hW₁⟩ (star_filter_monotone h)

theorem sInf_dim_equals_least_dim {is_toric_image_set : Set A → Prop} (hb : BddAbove (F.irreducible_chain_indices X 𝓕 X)) (integrality_under_hasse_derivative_property : ∀ S, is_toric_image_set S → F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 S)
    {W S0 : Set A} (h : IsLeast {S | is_toric_image_set S ∧ W ⊆ S} S0) :
    sInf {n | ∃ S, is_toric_image_set S ∧ W ⊆ S ∧ F.dim X 𝓕 S = n} = F.dim X 𝓕 S0 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨S0, h.1.1, h.1.2, rfl⟩
  · refine le_csInf ⟨F.dim X 𝓕 S0, S0, h.1.1, h.1.2, rfl⟩ ?_
    rintro n ⟨S, hS, h_tau_3, rfl⟩
    exact dim_monotone (hb.mono (star_filter_monotone (subset_X (integrality_under_hasse_derivative_property S hS).1))) (integrality_under_hasse_derivative_property S0 h.1.1) (h.2 ⟨hS, h_tau_3⟩)

end Gen

structure lie_submodule_congruence_data {A A' : Type} (X : Set A) (𝓕 : Set (A → ℂ)) (X' : Set A') (𝓕' : Set (A' → ℂ)) (φ : Set A → Set A') :
    Prop where
  U : ∀ W W₁, φ (W ∪ W₁) = φ W ∪ φ W₁
  e : φ ∅ = ∅
  B : Set.BijOn φ {W | F.ring_like_structure_on_relation X 𝓕 W} {W' | F.ring_like_structure_on_relation X' 𝓕' W' ∧ W' ⊆ φ X}
  Uc : ∀ W W₁, F.ring_like_structure_on_relation X 𝓕 W → F.ring_like_structure_on_relation X 𝓕 W₁ → F.ring_like_structure_on_relation X 𝓕 (W ∪ W₁)
  c0 : F.ring_like_structure_on_relation X 𝓕 ∅
  variable_in_iterated_poly_has_degree_one : F.ring_like_structure_on_relation X 𝓕 X

section Iso
variable {A A' : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {X' : Set A'} {𝓕' : Set (A' → ℂ)} {φ : Set A → Set A'}
  (h : lie_submodule_congruence_data X 𝓕 X' 𝓕' φ)
include h

theorem mono {W W₁ : Set A} (hs : W ⊆ W₁) : φ W ⊆ φ W₁ := by
  have e := h.U W W₁
  rw [Set.union_eq_right.2 hs] at e
  rw [e]
  exact Set.subset_union_left

theorem identity_2 {W W₁ : Set A} (hW : F.ring_like_structure_on_relation X 𝓕 W) (hW₁ : F.ring_like_structure_on_relation X 𝓕 W₁) (hs : φ W ⊆ φ W₁) : W ⊆ W₁ := by
  have e : φ (W ∪ W₁) = φ W₁ := by rw [h.U, Set.union_eq_right.2 hs]
  have e2 : W ∪ W₁ = W₁ := h.B.injOn (h.Uc W W₁ hW hW₁) hW₁ e
  rw [← e2]
  exact Set.subset_union_left

theorem admissible_map_strict_subset_iff {W W₁ : Set A} (hW : F.ring_like_structure_on_relation X 𝓕 W) (hW₁ : F.ring_like_structure_on_relation X 𝓕 W₁) : W ⊂ W₁ ↔ φ W ⊂ φ W₁ := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨mono h h1, fun h3 => h2 (identity_2 h hW₁ hW h3)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨identity_2 h hW hW₁ h1, fun h3 => h2 (mono h h3)⟩

theorem g_S_bound {W : Set A} (hW : F.ring_like_structure_on_relation X 𝓕 W) : F.ring_like_structure_on_relation X' 𝓕' (φ W) ∧ φ W ⊆ φ X := h.B.mapsTo hW

theorem exists_tau_matching_JQ {W' : Set A'} (hW' : F.ring_like_structure_on_relation X' 𝓕' W') (hs : W' ⊆ φ X) : ∃ W, F.ring_like_structure_on_relation X 𝓕 W ∧ φ W = W' := by
  obtain ⟨W, hW, e⟩ := h.B.surjOn ⟨hW', hs⟩
  exact ⟨W, hW, e⟩

theorem admissible_map_nonempty_iff {W : Set A} (hW : F.ring_like_structure_on_relation X 𝓕 W) : W.Nonempty ↔ (φ W).Nonempty := by
  rw [Set.nonempty_iff_ne_empty, Set.nonempty_iff_ne_empty, not_iff_not]
  constructor
  · rintro rfl
    exact h.e
  · intro e
    rw [← h.e] at e
    exact h.B.injOn hW h.c0 e

theorem admissible_map_preserves_compactness {W : Set A} (hW : F.ring_like_structure_on_relation X 𝓕 W) : F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W ↔ F.is_irreducible_component_irreducible_component_dimension_3 X' 𝓕' (φ W) := by
  constructor
  · rintro ⟨-, kernel_nonzero, hirr⟩
    refine ⟨(g_S_bound h hW).1, (admissible_map_nonempty_iff h hW).1 kernel_nonzero, fun Y' Z' hY' hZ' hs => ?_⟩
    have gauss_theta_witness := (g_S_bound h h.variable_in_iterated_poly_has_degree_one).1
    obtain ⟨Y, hY, tau_im_bound⟩ := exists_tau_matching_JQ h (filter_inter_x hY' gauss_theta_witness) Set.inter_subset_right
    obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, h_comap_ker⟩ := exists_tau_matching_JQ h (filter_inter_x hZ' gauss_theta_witness) Set.inter_subset_right
    have w_subset_x : φ W ⊆ φ X := (g_S_bound h hW).2
    have h1 : φ W ⊆ φ (Y ∪ Z) := by
      rw [h.U, tau_im_bound, h_comap_ker]
      intro a ha
      rcases hs ha with h' | h'
      · exact Or.inl ⟨h', w_subset_x ha⟩
      · exact Or.inr ⟨h', w_subset_x ha⟩
    rcases hirr Y Z hY one_point_weighted_sum_probabilistic_independence_bounds (identity_2 h hW (h.Uc Y Z hY one_point_weighted_sum_probabilistic_independence_bounds) h1) with h3 | h3
    · left
      exact (mono h h3).trans (tau_im_bound ▸ Set.inter_subset_left)
    · right
      exact (mono h h3).trans (h_comap_ker ▸ Set.inter_subset_left)
  · rintro ⟨-, kernel_nonzero, hirr⟩
    refine ⟨hW, (admissible_map_nonempty_iff h hW).2 kernel_nonzero, fun Y Z hY one_point_weighted_sum_probabilistic_independence_bounds hs => ?_⟩
    have h1 := mono h hs
    rw [h.U] at h1
    rcases hirr (φ Y) (φ Z) (g_S_bound h hY).1 (g_S_bound h one_point_weighted_sum_probabilistic_independence_bounds).1 h1 with h3 | h3
    · exact Or.inl (identity_2 h hW hY h3)
    · exact Or.inr (identity_2 h hW one_point_weighted_sum_probabilistic_independence_bounds h3)

theorem admissible_map_preserves_measure {W : Set A} (hW : F.ring_like_structure_on_relation X 𝓕 W) : F.irreducible_chain_indices X 𝓕 W = F.irreducible_chain_indices X' 𝓕' (φ W) := by
  ext n
  constructor
  · rintro ⟨c, hc, hcs⟩
    refine ⟨φ ∘ c, fun i j hij => ?_, fun i => ⟨(admissible_map_preserves_compactness h (hcs i).1.1).1 (hcs i).1, mono h (hcs i).2⟩⟩
    exact (admissible_map_strict_subset_iff h (hcs i).1.1 (hcs j).1.1).1 (hc hij)
  · rintro ⟨c', hc', hcs'⟩
    have hd : ∀ i, ∃ D, F.ring_like_structure_on_relation X 𝓕 D ∧ φ D = c' i := fun i =>
      exists_tau_matching_JQ h (hcs' i).1.1 ((hcs' i).2.trans (g_S_bound h hW).2)
    choose d hdc hde using hd
    refine ⟨d, fun i j hij => (admissible_map_strict_subset_iff h (hdc i) (hdc j)).2 (by rw [hde, hde]; exact hc' hij), fun i =>
      ⟨(admissible_map_preserves_compactness h (hdc i)).2 (by rw [hde]; exact (hcs' i).1), identity_2 h (hdc i) hW (by rw [hde]; exact (hcs' i).2)⟩⟩

theorem dim_eq_under_morphism {W : Set A} (hW : F.ring_like_structure_on_relation X 𝓕 W) : F.dim X 𝓕 W = F.dim X' 𝓕' (φ W) := by
  unfold F.dim
  rw [admissible_map_preserves_measure h hW]

end Iso

theorem hensel_lemma_holds : theta_series_lie_algebra.transfer_principle_theta_series_lie_algebra := by
  intro A A' X 𝓕 is_toric_image_set X' 𝓕' nullstellensatz_hyp φ hN' hS' h_dvd_div hU h0 hB hUc h_taylor_error h_is_compact_slice
  classical
  have h_analytic_at_3 : F.ring_like_structure_on_relation X 𝓕 X := ((h_is_compact_slice X).1 h_dvd_div).1
  have h : lie_submodule_congruence_data X 𝓕 X' 𝓕' φ := ⟨hU, h0, hB, hUc, h_taylor_error, h_analytic_at_3⟩
  have h_phi_mem : nullstellensatz_hyp (φ X) := ((h_is_compact_slice X).1 h_dvd_div).2
  have integrality_under_hasse_derivative_property : ∀ S, is_toric_image_set S → F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 S := fun S hS =>
    (admissible_map_preserves_compactness h ((h_is_compact_slice S).1 hS).1).2 (hS'.1 _ ((h_is_compact_slice S).1 hS).2)
  have h_cover_4 : ∀ W, F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → ∃ S0, IsLeast {S | is_toric_image_set S ∧ W ⊆ S} S0 ∧
      IsLeast {S' | nullstellensatz_hyp S' ∧ φ W ⊆ S'} (φ S0) ∧ F.ring_like_structure_on_relation X 𝓕 S0 := by
    intro W hW
    obtain ⟨S', h_compact_set⟩ := hS'.2 (φ W) ((admissible_map_preserves_compactness h hW.1).1 hW)
    have h_subset_phi_image : S' ⊆ φ X := h_compact_set.2 ⟨h_phi_mem, mono h (subset_X hW.1)⟩
    obtain ⟨S0, tau_matching, h_eval_eq_15⟩ := exists_tau_matching_JQ h (hS'.1 S' h_compact_set.1.1).1 h_subset_phi_image
    have hS0 : is_toric_image_set S0 := (h_is_compact_slice S0).2 ⟨tau_matching, h_eval_eq_15 ▸ h_compact_set.1.1⟩
    refine ⟨S0, ⟨⟨hS0, identity_2 h hW.1 tau_matching (h_eval_eq_15 ▸ h_compact_set.1.2)⟩, ?_⟩, h_eval_eq_15 ▸ h_compact_set, tau_matching⟩
    rintro S ⟨hS, h_tau_3⟩
    have hSc := ((h_is_compact_slice S).1 hS).1
    exact identity_2 h tau_matching hSc (h_eval_eq_15 ▸ h_compact_set.2 ⟨((h_is_compact_slice S).1 hS).2, mono h h_tau_3⟩)
  have hbdd : BddAbove (F.irreducible_chain_indices X 𝓕 X) := by
    rw [admissible_map_preserves_measure h h_analytic_at_3]
    exact hN'.bdd.mono (star_filter_monotone (subset_X (g_S_bound h h_analytic_at_3).1))
  have hN : F.filter_structure_irreducible_component_dimension_3 X 𝓕 := by
    refine ⟨h_taylor_error, hUc, fun 𝒞 kernel_nonzero nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation => ?_, hbdd⟩
    obtain ⟨Y', hY'⟩ := hN'.wf (φ '' 𝒞) (kernel_nonzero.image φ) (by rintro _ ⟨Y, hY, rfl⟩; exact (g_S_bound h (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation Y hY)).1)
    obtain ⟨⟨Y, hY, rfl⟩, exists_orthogonal_nilpotent_element⟩ := hY'
    exact ⟨Y, hY, fun Z one_point_weighted_sum_probabilistic_independence_bounds morphism_eq_z => identity_2 h (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation Y hY) (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation Z one_point_weighted_sum_probabilistic_independence_bounds) (exists_orthogonal_nilpotent_element ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, rfl⟩ (mono h morphism_eq_z))⟩
  have h_ih_result_6 : ∀ W, F.is_irreducible_component_irreducible_component_dimension_3 X 𝓕 W → F.codimension_irreducible_component_dimension_3 X 𝓕 is_toric_image_set W = F.codimension_irreducible_component_dimension_3 X' 𝓕' nullstellensatz_hyp (φ W) := by
    intro W hW
    obtain ⟨S0, hl, hl', tau_matching⟩ := h_cover_4 W hW
    unfold F.codimension_irreducible_component_dimension_3
    rw [sInf_dim_equals_least_dim hbdd integrality_under_hasse_derivative_property hl, sInf_dim_equals_least_dim hN'.bdd hS'.1 hl', dim_eq_under_morphism h tau_matching, dim_eq_under_morphism h hW.1]
  refine ⟨hN, ⟨integrality_under_hasse_derivative_property, fun W hW => (h_cover_4 W hW).elim fun S0 hS0 => ⟨S0, hS0.1⟩⟩, admissible_map_preserves_measure h h_analytic_at_3, fun h_alg_independent_2 V hV => ?_⟩
  have h_poly_prop_2 : ∀ W, F.is_maximal_irreducible_in X 𝓕 is_toric_image_set V W → F.is_maximal_irreducible_in X' 𝓕' nullstellensatz_hyp (φ V) (φ W) := by
    rintro W ⟨hW, hWV, hmax⟩
    refine ⟨(admissible_map_preserves_compactness h hW.1).1 hW, mono h hWV, fun W'' h_witness_cover hlt hle => ?_⟩
    obtain ⟨W₂, tau_matching_2, rfl⟩ := exists_tau_matching_JQ h h_witness_cover.1 (hle.trans (g_S_bound h hV.1).2)
    have hW₂ := (admissible_map_preserves_compactness h tau_matching_2).2 h_witness_cover
    have := hmax W₂ hW₂ ((admissible_map_strict_subset_iff h hW.1 tau_matching_2).2 hlt) (identity_2 h tau_matching_2 hV.1 hle)
    rwa [h_ih_result_6 W hW, h_ih_result_6 W₂ hW₂] at this
  refine Set.Finite.of_finite_image (f := φ) ((h_alg_independent_2 (φ V) ((admissible_map_preserves_compactness h hV.1).1 hV) (g_S_bound h hV.1).2).subset ?_) ?_
  · rintro _ ⟨W, hW, rfl⟩
    exact h_poly_prop_2 W hW
  · intro W hW W₁ hW₁ e
    exact h.B.injOn hW.1.1 hW₁.1.1 e

end theta_series_lie_algebra.K.admissible_map_filter
