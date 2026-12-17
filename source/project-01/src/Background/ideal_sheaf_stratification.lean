import Mathlib
import Background.noetherian_preservation
import Background.cosimplicial_transitions
import Background.scheme_presheaf_morphism
import Background.smooth_composition_preserved
import Background.ideal_sheaf_comap_support_3
import Background.ideal_sheaf_localization_4
import Background.closed_immersion_pullback
import Background.comap_subscheme_isomorphism
import Background.generic_freeness_sheaf
import Background.iso_comap_blowup
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.affine_embedding_tower
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem stratification_invariant_under_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (L : List Y.IdealSheafData)
    (h : tale_covering_condition q L) :
    tale_covering_condition (e.hom ≫ q) (L.map (fun D => D.comap e.hom)) := by
  rw [tale_covering_condition_iff] at h ⊢
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D', hD', rfl⟩ := hD
    exact comap_subscheme_iso.ideal_sheaf_data_invariant_under_iso q e D' (h.1 D' hD')
  · intro x
    obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := h.2 (e.hom.base x)
    refine ⟨(TopologicalSpace.Opens.map e.hom.base).obj U, hxU, m,
      tale_chart_data.induced_hom q e c, a, ?_, ?_, ?_⟩
    · intro i hi j hj t hti main_theorem_conjugation_vanishing
      exact hinj i (by simpa using hi) j (by simpa using hj) t hti main_theorem_conjugation_vanishing
    · intro i hi ha
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      rw [comap_domain_eq_comap_resLE, hnone i hi' ha, Scheme.IdealSheafData.comap_top]
    · intro i hi t ht
      have hi' : i < L.length := by simpa using hi
      simp only [List.getElem_map]
      rw [comap_domain_eq_comap_resLE, hsome i hi' t ht, tale_chart_data.chart_subset_comap_iso]

namespace tower_with_ideal_data

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem strat_morphism_zero_eq_iso_zero_comp_p (s : tower_with_ideal_data p I m E) :
    s.composed_projection 0 = s.toblowup_sequence.isoZero.hom ≫ p := by
  rw [tower_with_ideal_data.composed_projection_unfold, tower_with_ideal_data.tower_iso_zero_at_zero]

theorem strat_morphism_succ_recurrence (s : tower_with_ideal_data p I m E) (i : ℕ) :
    s.composed_projection (i + 1) = s.toblowup_sequence.blowup_sequence_step i ≫ s.composed_projection i := by
  have h : s.toblowup_sequence.blowup_sequence_step i ≫ s.toblowup_sequence.stratum_inclusion i
      = s.toblowup_sequence.stratum_inclusion (i + 1) := by
    rw [s.toblowup_sequence.cosimplicial_object_succ_transition i]
    exact s.toblowup_sequence.stratum_inclusion_compat (Nat.le_succ i)
  rw [tower_with_ideal_data.composed_projection_unfold, tower_with_ideal_data.composed_projection_unfold, ← h, Category.assoc]

theorem tower_object_noetherian (h_freeness_condition : generic_freeness_condition_ideal_sheaf_smooth_resolution.{u}) {T : torsion_data.{u}}
    (hT : T.good_hypotheses) (s : T.ultrafilter_limit_homomorphism) (i : ℕ) (hi : i ≤ s.toblowup_sequence.length) :
    AlgebraicGeometry.IsNoetherian (s.toblowup_sequence.blowup_sequence_term i) := by
  induction i with
  | zero =>
      have : AlgebraicGeometry.IsNoetherian T.scheme := hT.noetherian_scheme_from_condition
      exact noetherian_iso_invariant s.toblowup_sequence.isoZero.symm
  | succ n ih =>
      have hn : n < s.toblowup_sequence.length := hi
      have : AlgebraicGeometry.IsNoetherian (s.toblowup_sequence.blowup_sequence_term n) := ih (le_of_lt hn)
      exact noetherian_of_ideal_condition (s.toblowup_sequence.cosimplicial_object_succ_center_commutative n hn)

end tower_with_ideal_data

private theorem strat_smooth_and_boundary_property (h_locally_principal_4 : generic_freeness_condition_ideal_sheaf_smooth_resolution.{u}) {T : torsion_data.{u}}
    (hT : T.good_hypotheses) (s : T.ultrafilter_limit_homomorphism) :
    ∀ i : ℕ, i ≤ s.toblowup_sequence.length →
      AlgebraicGeometry.Smooth (s.composed_projection i) ∧ tale_covering_condition (s.composed_projection i) (s.boundary i) := by
  intro i
  induction i with
  | zero =>
      intro _
      have : AlgebraicGeometry.Smooth T.stratum_inclusion := hT.smooth
      refine ⟨?_, ?_⟩
      · rw [tower_with_ideal_data.strat_morphism_zero_eq_iso_zero_comp_p]
        infer_instance
      · rw [tower_with_ideal_data.strat_morphism_zero_eq_iso_zero_comp_p, s.boundary_zero]
        exact stratification_invariant_under_iso T.stratum_inclusion s.toblowup_sequence.isoZero T.boundary hT.tale_covering_3
  | succ n ih =>
      intro hn
      have hn' : n < s.toblowup_sequence.length := hn
      obtain ⟨eval_homogeneous_scaling_integral_nullstellensatz, h_regular_embedding_2⟩ := ih (le_of_lt hn')
      have : AlgebraicGeometry.Smooth (s.composed_projection n) := eval_homogeneous_scaling_integral_nullstellensatz
      have : AlgebraicGeometry.IsNoetherian (s.toblowup_sequence.blowup_sequence_term (n + 1)) :=
        tower_with_ideal_data.tower_object_noetherian h_locally_principal_4 hT s (n + 1) hn
      have : TopologicalSpace.NoetherianSpace ↥(s.toblowup_sequence.blowup_sequence_term (n + 1)) := inferInstance
      have hπ := s.toblowup_sequence.cosimplicial_object_succ_center_commutative n hn'
      have h_pow_le_e : locally_generated_by_chart (s.composed_projection n) (s.toblowup_sequence.center n) (s.boundary n) := by
        rw [tower_with_ideal_data.composed_projection_unfold]
        exact s.boundary_chart_satisfies_condition n hn'
      refine ⟨?_, ?_⟩
      · rw [tower_with_ideal_data.strat_morphism_succ_recurrence]
        exact smooth_preserved_under_composition_with_condition h_pow_le_e hπ
      · rw [tower_with_ideal_data.strat_morphism_succ_recurrence, s.h_tower n hn']
        exact well_ordering_preserved_under_comap (s.composed_projection n) (s.toblowup_sequence.blowup_sequence_step n)
          (s.toblowup_sequence.center n) (s.boundary n) hπ h_regular_embedding_2 h_pow_le_e

namespace tower_with_ideal_data

theorem strat_morphisms_are_smooth (h_locally_principal_4 : generic_freeness_condition_ideal_sheaf_smooth_resolution.{u}) {T : torsion_data.{u}}
    (hT : T.good_hypotheses) (s : T.ultrafilter_limit_homomorphism) (i : ℕ) (hi : i ≤ s.toblowup_sequence.length) :
    AlgebraicGeometry.Smooth (s.composed_projection i) :=
  (strat_smooth_and_boundary_property h_locally_principal_4 hT s i hi).1

theorem tower_boundary_property (h_locally_principal_4 : generic_freeness_condition_ideal_sheaf_smooth_resolution.{u}) {T : torsion_data.{u}}
    (hT : T.good_hypotheses) (s : T.ultrafilter_limit_homomorphism) (i : ℕ) (hi : i ≤ s.toblowup_sequence.length) :
    tale_covering_condition (s.composed_projection i) (s.boundary i) :=
  (strat_smooth_and_boundary_property h_locally_principal_4 hT s i hi).2

theorem composed_strat_morphism_smooth (h_locally_principal_4 : generic_freeness_condition_ideal_sheaf_smooth_resolution.{u}) {T : torsion_data.{u}}
    (hT : T.good_hypotheses) (s : T.ultrafilter_limit_homomorphism) (i : ℕ) (hi : i ≤ s.toblowup_sequence.length) :
    AlgebraicGeometry.Smooth (s.toblowup_sequence.stratum_inclusion i ≫ T.stratum_inclusion) := by
  rw [← tower_with_ideal_data.composed_projection_unfold]
  exact strat_morphisms_are_smooth h_locally_principal_4 hT s i hi

theorem composed_strat_boundary_property (h_locally_principal_4 : generic_freeness_condition_ideal_sheaf_smooth_resolution.{u})
    {T : torsion_data.{u}} (hT : T.good_hypotheses) (s : T.ultrafilter_limit_homomorphism) (i : ℕ)
    (hi : i ≤ s.toblowup_sequence.length) :
    tale_covering_condition (s.toblowup_sequence.stratum_inclusion i ≫ T.stratum_inclusion) (s.boundary i) := by
  rw [← tower_with_ideal_data.composed_projection_unfold]
  exact tower_boundary_property h_locally_principal_4 hT s i hi

end tower_with_ideal_data

def dimension_bound_property_ideal_sheaf_smooth_resolution : Prop :=
  ∀ T : torsion_data.{u}, T.good_hypotheses → ∀ (s : T.ultrafilter_limit_homomorphism) (i : ℕ), i ≤ s.toblowup_sequence.length →
    scheme_dim (s.toblowup_sequence.blowup_sequence_term i) ≤ T.dim

namespace torsion_data

def step_three (T : torsion_data.{u}) (s : T.ultrafilter_limit_homomorphism) (i : ℕ) : torsion_data.{u} where
  base := T.base
  instField := T.instField
  scheme := s.toblowup_sequence.blowup_sequence_term i
  stratum_inclusion := s.composed_projection i
  ideal := s.ideal i
  mult := T.mult
  boundary := s.boundary i

@[simp]
theorem extracted_stage_base_eq_original (T : torsion_data.{u}) (s : T.ultrafilter_limit_homomorphism) (i : ℕ) :
    (T.step_three s i).base = T.base := rfl

@[simp]
theorem extracted_stage_scheme_eq_object (T : torsion_data.{u}) (s : T.ultrafilter_limit_homomorphism) (i : ℕ) :
    (T.step_three s i).scheme = s.toblowup_sequence.blowup_sequence_term i := rfl

@[simp]
theorem tower_succ_eq (T : torsion_data.{u}) (s : T.ultrafilter_limit_homomorphism) (i : ℕ) :
    (T.step_three s i).stratum_inclusion = s.composed_projection i := rfl

@[simp]
theorem tower_succ_ideal_eq (T : torsion_data.{u}) (s : T.ultrafilter_limit_homomorphism) (i : ℕ) :
    (T.step_three s i).ideal = s.ideal i := rfl

@[simp]
theorem tower_succ_mult_eq (T : torsion_data.{u}) (s : T.ultrafilter_limit_homomorphism) (i : ℕ) :
    (T.step_three s i).mult = T.mult := rfl

@[simp]
theorem tower_succ_boundary_eq (T : torsion_data.{u}) (s : T.ultrafilter_limit_homomorphism) (i : ℕ) :
    (T.step_three s i).boundary = s.boundary i := rfl

@[simp]
theorem tower_succ_dim_eq (T : torsion_data.{u}) (s : T.ultrafilter_limit_homomorphism) (i : ℕ) :
    (T.step_three s i).dim = scheme_dim (s.toblowup_sequence.blowup_sequence_term i) := rfl

theorem good_hypotheses.step_three (h_locally_principal_4 : generic_freeness_condition_ideal_sheaf_smooth_resolution.{u}) {T : torsion_data.{u}}
    (hT : T.good_hypotheses) (s : T.ultrafilter_limit_homomorphism) (i : ℕ) (hi : i ≤ s.toblowup_sequence.length) :
    (T.step_three s i).good_hypotheses := by
  obtain ⟨eval_homogeneous_scaling_integral_nullstellensatz, h_regular_embedding_2⟩ := strat_smooth_and_boundary_property h_locally_principal_4 hT s i hi
  have : AlgebraicGeometry.Smooth (s.composed_projection i) := eval_homogeneous_scaling_integral_nullstellensatz
  have : AlgebraicGeometry.IsNoetherian (s.toblowup_sequence.blowup_sequence_term i) :=
    tower_with_ideal_data.tower_object_noetherian h_locally_principal_4 hT s i hi
  have : TopologicalSpace.NoetherianSpace ↥(s.toblowup_sequence.blowup_sequence_term i) := inferInstance
  refine
    { charZero := hT.charZero
      locally_finite_type_13 := ?_
      generic_preservation_2 := tower_with_ideal_data.ideal_property_2 h_locally_principal_4 hT s i hi
      one_le_mult := hT.one_le_mult
      quasi_compact_hyp := ?_
      smooth := eval_homogeneous_scaling_integral_nullstellensatz
      tale_covering_3 := h_regular_embedding_2 }
  · show AlgebraicGeometry.LocallyOfFiniteType (s.composed_projection i)
    infer_instance
  · show AlgebraicGeometry.QuasiCompact (s.composed_projection i)
    exact ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩

theorem tower_succ_dim_le (hdim : dimension_bound_property_ideal_sheaf_smooth_resolution.{u}) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (s : T.ultrafilter_limit_homomorphism) (i : ℕ) (hi : i ≤ s.toblowup_sequence.length) :
    (T.step_three s i).dim ≤ T.dim :=
  hdim T hT s i hi

end torsion_data

end ideal_sheaf_smooth_resolution

end
