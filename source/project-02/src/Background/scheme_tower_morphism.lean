import Mathlib
import Background.noetherian_preservation
import Background.cosimplicial_transitions
import Background.smooth_composition_preserved
import Background.ideal_sheaf_comap_support_3
import Background.smooth_subscheme_covering
import Background.ideal_sheaf_localization_4
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem iso_invariant_pointwise {X X₀ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (e : X₀ ≅ X) (E : List X.IdealSheafData) (x₀ : X₀)
    (h : locally_split_by_chart p E (e.hom.base x₀)) :
    locally_split_by_chart (e.hom ≫ p) (E.map (fun D => D.comap e.hom)) x₀ := by
  obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := h.elim_2
  have hiso : IsIso (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl) := by
    rw [Scheme.Hom.resLE_eq_morphismRestrict]; infer_instance
  have h_final_condition : AlgebraicGeometry.Etale c.map := c.etale_map
  have h_etale_7 : AlgebraicGeometry.Etale (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl) := inferInstance
  have hmem : x₀ ∈ e.hom ⁻¹ᵁ U := hxU
  refine intro_2
    ⟨e.hom ⁻¹ᵁ U, hmem, m,
      ⟨e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl ≫ c.map, ?_, inferInstance⟩, a, ?_, ?_, ?_⟩
  · rw [Category.assoc, c.tale_chart_commute, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
  · intro i hi j hj t is_match_at j_plus_one_le_t
    exact h1 i (by simpa using hi) j (by simpa using hj) t is_match_at j_plus_one_le_t
  · intro i hi hnone
    have hi' : i < E.length := by simpa using hi
    have exists_index_x : (E.map (fun D => D.comap e.hom))[i]'hi = (E[i]'hi').comap e.hom := by simp
    rw [exists_index_x,
      ideal_sheaf_localization_comap e.hom (E[i]'hi') U (e.hom ⁻¹ᵁ U) le_rfl,
      h2 i hi' hnone]
    simp
  · intro i hi t is_match_at
    have hi' : i < E.length := by simpa using hi
    have key : ideal_sheaf_data_restrict ((E[i]'hi').comap e.hom) (e.hom ⁻¹ᵁ U)
        = (coordinate_ideal_sheaf_data k m {t}).comap
            (e.hom.resLE U (e.hom ⁻¹ᵁ U) le_rfl ≫ c.map) := by
      rw [ideal_sheaf_localization_comap e.hom (E[i]'hi') U (e.hom ⁻¹ᵁ U) le_rfl,
        h3 i hi' t is_match_at, tale_chart_data.pullback_ideal_eq, ← Scheme.IdealSheafData.comap_comp]
    have exists_index_x : (E.map (fun D => D.comap e.hom))[i]'hi = (E[i]'hi').comap e.hom := by simp
    rw [exists_index_x]
    exact key

theorem iso_invariant_list_property {X X₀ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (e : X₀ ≅ X) (E : List X.IdealSheafData)
    (h : tale_covering_condition p E) :
    tale_covering_condition (e.hom ≫ p) (E.map (fun D => D.comap e.hom)) := by
  obtain ⟨-, existence_special_eigenvector⟩ := (tale_covering_condition_iff p E).mp h
  refine (tale_covering_condition_iff _ _).mpr
    ⟨?_, fun x₀ => iso_invariant_pointwise p e E x₀ (existence_special_eigenvector (e.hom.base x₀))⟩
  intro D hD
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
  refine ideal_sheaf_data_property_from_local_condition _ ?_
  intro x
  obtain ⟨U₀, h_neighborhood_2, n, c₀, a, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ :=
    (iso_invariant_pointwise p e E x (existence_special_eigenvector (e.hom.base x))).elim_2
  refine ⟨U₀, h_neighborhood_2, n, c₀, ?_⟩
  rcases hai : a i with _ | t
  · exact Or.inl (degree_formula_local_embedding_approximation i hi hai)
  · exact Or.inr ⟨t, unit_shift_lemma i hi t hai⟩

namespace tower_resolution_data

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

theorem tower_morphism_zero (s : tower_resolution_data p I E) :
    s.tower_step_composite_map_to_base 0 = s.toblowup_sequence.isoZero.hom ≫ p := by
  rw [tower_map_eq_composition, blowup_sequence.tower_iso_zero_at_zero]

theorem tower_morphism_succ_tower_step_ideal_boundary (s : tower_resolution_data p I E) (i : ℕ) :
    s.tower_step_composite_map_to_base (i + 1) = s.toblowup_sequence.blowup_sequence_step i ≫ s.tower_step_composite_map_to_base i := by
  rw [tower_map_eq_composition, tower_map_eq_composition, blowup_sequence.cosimplicial_object_succ_transition, ← Category.assoc,
    blowup_sequence.stratum_inclusion_compat]

theorem tower_morphism_smooth [AlgebraicGeometry.Smooth p] (s : tower_resolution_data p I E) (i : ℕ)
    (hi : i ≤ s.toblowup_sequence.length) :
    AlgebraicGeometry.Smooth (s.tower_step_composite_map_to_base i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    rw [tower_morphism_zero]
    infer_instance
  | succ n ih =>
    intro hi
    have hn : n < s.toblowup_sequence.length := hi
    have := ih (le_of_lt hn)
    rw [tower_morphism_succ_tower_step_ideal_boundary]
    exact smooth_preserved_under_composition_with_condition (s.boundary_condition_holds n hn)
      (s.toblowup_sequence.cosimplicial_object_succ_center_commutative n hn)

theorem tower_boundary_property [AlgebraicGeometry.Smooth p] (s : tower_resolution_data p I E)
    (hE : tale_covering_condition p E)
    (hN : ∀ i, i ≤ s.toblowup_sequence.length → NoetherianSpace ↥(s.toblowup_sequence.blowup_sequence_term i)) :
    ∀ i, i ≤ s.toblowup_sequence.length → tale_covering_condition (s.tower_step_composite_map_to_base i) (s.boundary i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hb : s.boundary 0 = E.map (fun D => D.comap s.toblowup_sequence.isoZero.hom) := by
      rw [s.boundary_zero, blowup_sequence.tower_iso_zero_at_zero]
    rw [hb, tower_morphism_zero]
    exact iso_invariant_list_property p s.toblowup_sequence.isoZero E hE
  | succ n ih =>
    intro hi
    have hn : n < s.toblowup_sequence.length := hi
    have : NoetherianSpace ↥(s.toblowup_sequence.blowup_sequence_term (n + 1)) := hN (n + 1) hi
    have key := well_ordering_preserved_under_comap (s.tower_step_composite_map_to_base n)
      (s.toblowup_sequence.blowup_sequence_step n) (s.toblowup_sequence.center n) (s.boundary n)
      (s.toblowup_sequence.cosimplicial_object_succ_center_commutative n hn) (ih (le_of_lt hn))
      (s.boundary_condition_holds n hn)
    rw [tower_morphism_succ_tower_step_ideal_boundary, s.tower_exceptional_list_recurrence n hn]
    exact key

theorem tower_object_noetherian [AlgebraicGeometry.IsNoetherian X] (s : tower_resolution_data p I E) (i : ℕ)
    (hi : i ≤ s.toblowup_sequence.length) :
    AlgebraicGeometry.IsNoetherian (s.toblowup_sequence.blowup_sequence_term i) :=
  filtration_term_noetherian s.toblowup_sequence i hi

theorem tower_boundary_property_noetherian [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.IsNoetherian X] (s : tower_resolution_data p I E) (hE : tale_covering_condition p E) :
    ∀ i, i ≤ s.toblowup_sequence.length → tale_covering_condition (s.tower_step_composite_map_to_base i) (s.boundary i) := by
  refine tower_boundary_property s hE ?_
  intro i hi
  have := s.tower_object_noetherian i hi
  infer_instance

end tower_resolution_data

end ideal_sheaf_smooth_resolution

end
