import Mathlib
import Background.noetherian_preservation
import Background.index_erase_complement
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_vanishing
import Background.stalk_ideal_germ
import Background.ideal_sheaf_power_iteration
import Background.closed_immersion_pullback
import Background.diagram_sequence_construction
import Background.krull_dim_subscheme
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.smooth_disjoint_components
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem irreducible_component_is_clopen_ideal_sheaf_smooth_resolution_2 {S : Type*} [TopologicalSpace S]
    [NoetherianSpace S]
    (hsep : ∀ C₁ ∈ irreducibleComponents S, ∀ C₂ ∈ irreducibleComponents S,
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    {K : Set S} (hK : K ∈ irreducibleComponents S) : IsClopen K := by
  have hKc : IsClosed K := isClosed_of_mem_irreducibleComponents K hK
  have hcompl : Kᶜ = ⋃₀ (irreducibleComponents S \ {K}) := by
    ext x
    constructor
    · intro hx
      refine ⟨irreducibleComponent x, ⟨irreducibleComponent_mem_irreducibleComponents .., ?_⟩, ?_⟩
      · simp only [Set.mem_singleton_iff]
        intro h
        exact hx (by rw [← h]; exact (irreducibleComponent_property x).2.1 rfl)
      · exact (irreducibleComponent_property x).2.1 rfl
    · rintro ⟨C, ⟨hC, hCK⟩, hxC⟩ hxK
      have kernel_nonzero : C ≠ K := by
        intro h
        exact hCK (by simp [h])
      exact Set.disjoint_left.mp (hsep C hC K hK kernel_nonzero) hxC hxK
  have finite_irred_comps : (irreducibleComponents S).Finite := NoetherianSpace.finite_irreducibleComponents
  have hfin : (irreducibleComponents S \ {K}).Finite :=
    Set.Finite.subset finite_irred_comps Set.sdiff_subset
  refine ⟨hKc, ?_⟩
  rw [← isClosed_compl_iff, hcompl, Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion (fun C hC => isClosed_of_mem_irreducibleComponents C hC.1)

theorem connected_component_subset_irreducible_component {S : Type*} [TopologicalSpace S]
    [NoetherianSpace S]
    (hsep : ∀ C₁ ∈ irreducibleComponents S, ∀ C₂ ∈ irreducibleComponents S,
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    {K : Set S} (hK : K ∈ irreducibleComponents S) {x : S} (hx : x ∈ K) :
    connectedComponent x ⊆ K :=
  (irreducible_component_is_clopen_ideal_sheaf_smooth_resolution_2 hsep hK).connectedComponent_subset hx

namespace ideal_sheaf_boundary_tower

private theorem boundary_subscheme_smooth_composition (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) := by
  have hmem : T.boundary.get ⟨j, hj⟩ ∈ T.boundary := List.getElem_mem hj
  have hDiv : ideal_sheaf_smooth_over_field T.stratum_inclusion (T.boundary.get ⟨j, hj⟩) :=
    ((tale_covering_condition_iff T.stratum_inclusion T.boundary).mp hV.tale_covering_3).1 _ hmem
  exact ((ideal_sheaf_smooth_over_field_iff _ _).mp hDiv).2

private theorem boundary_subscheme_noetherian_ideal_sheaf_boundary_tower (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (j : ℕ) (hj : j < T.boundary.length) :
    NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme := by
  have := hV.noetherian_scheme_from_condition
  have : NoetherianSpace ↥T.scheme := inferInstance
  exact (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding
    (T.boundary.get ⟨j, hj⟩).subschemeι).isInducing.noetherianSpace

private theorem open_inclusion_composed_kernel_nontrivial {X Z : Scheme.{u}} (hX : NoetherianSpace ↥X) (V : X.Opens)
    (g : X ⟶ Z) (x : ↥X) (hx : x ∈ V) :
    AlgebraicGeometry.Scheme.Hom.ker (V.ι ≫ g) ≠ ⊤ := by
  have := hX
  have : NoetherianSpace ↥V.toScheme := inferInstanceAs (NoetherianSpace ↥(V : Set ↥X))
  intro h
  have : AlgebraicGeometry.QuasiCompact (V.ι ≫ g) := ⟨fun _ _ _ => NoetherianSpace.isCompact _⟩
  have hx' : x ∈ Set.range ⇑V.ι := by simpa using hx
  obtain ⟨y, hy⟩ := hx'
  have h3 : ⇑g x ∈ ((AlgebraicGeometry.Scheme.Hom.ker (V.ι ≫ g)).support : Set ↥Z) := by
    rw [AlgebraicGeometry.Scheme.Hom.support_ker]
    exact subset_closure ⟨y, by simp [hy]⟩
  rw [h] at h3
  simp at h3

theorem boundary_comap_condition_ideal_sheaf_boundary_tower_2 (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (h_intro_var2 : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (j : ℕ) (hj : j < T.boundary.length)
    (morphism_evaluation_at_points : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤) :
    gen_generic_preservation
      ((ideal_sheaf_boundary_tower.ideal_comap_identity T).comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  classical
  have := hV.charZero
  have := hV.smooth
  have := hV.locally_finite_type_13
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) :=
    boundary_subscheme_smooth_composition T hV j hj
  have scheme_noetherian_2 : NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    boundary_subscheme_noetherian_ideal_sheaf_boundary_tower T hV j hj
  have := scheme_noetherian_2
  have h_u_exists_4 : ideal_sheaf_power_condition T.base T.stratum_inclusion T.ideal T.mult := h_intro_var2
  have hcs : ideal_sheaf_vanishing_set T.ideal T.mult = (T.ideal.support : Set ↥T.scheme) :=
    level_set_eq_support T.base T.stratum_inclusion T.ideal T.mult h_u_exists_4 hV.one_le_mult
  have hdisj : ∀ C₁ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      ∀ C₂ ∈ irreducibleComponents ↥(T.boundary.get ⟨j, hj⟩).subscheme,
      C₁ ≠ C₂ → Disjoint C₁ C₂ :=
    smooth_implies_disjoint_components_proof T.base (T.boundary.get ⟨j, hj⟩).subscheme
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) aeval_homogeneous_scaling_span_integrality_transcendence
  have hopen := boundary_connected_component_open T hV j hj
  rw [ideal_sheaf_boundary_tower.boundary_ideal_sheaf_open_case T j hj hopen] at morphism_evaluation_at_points
  have hI : ideal_sheaf_boundary_tower.ideal_comap_identity T = T.ideal := by
    show T.ideal.comap (𝟙 T.scheme) = T.ideal
    simp
  rw [hI, ideal_sheaf_avoids_irreducible_components_iff]
  intro C hC hsub
  have hirr : IsIrreducible C := hC.1
  obtain ⟨x, hxC⟩ := hirr.nonempty
  have h_c_subset_support : C ⊆ ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult := by
    intro y hy
    have h1 : y ∈ ((T.ideal.comap (T.boundary.get ⟨j, hj⟩).subschemeι).support :
        Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := hsub hy
    rw [Set.mem_preimage, hcs]
    simpa [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] using h1
  have hxV : connectedComponent x ⊆
      ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult :=
    fun z hz => h_c_subset_support (connected_component_subset_irreducible_component hdisj hC hxC hz)
  exact absurd morphism_evaluation_at_points (open_inclusion_composed_kernel_nontrivial scheme_noetherian_2 _ _ x hxV)

theorem boundary_element_has_property (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (term_tavmfb : T.multiplicity_bound_torsion_data_pullback_tower) (h_intro_var2 : T.finite_type_multiplicity_condition hV.locally_finite_type_13) (j : ℕ)
    (hj : j < T.boundary.length) (morphism_evaluation_at_points : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤) :
    (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses := by
  have := hV.charZero
  have := hV.smooth
  have := hV.locally_finite_type_13
  have := hV.quasi_compact_hyp
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) :=
    boundary_subscheme_smooth_composition T hV j hj
  have := aeval_homogeneous_scaling_span_integrality_transcendence
  have h_intro_135 : AlgebraicGeometry.LocallyOfFiniteType
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) := inferInstance
  have hqc : AlgebraicGeometry.QuasiCompact
      ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) := inferInstance
  have h_covering_condition_5 : tale_covering_condition ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion)
      ((T.boundary.eraseIdx j).map fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) :=
    well_behaved_ideal_sheaf_data_erase T.stratum_inclusion T.boundary hV.tale_covering_3 j hj
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ideal_sheaf_boundary_tower.boundary_comap_identity T = T.boundary := by
    show List.map (fun D => D.comap (𝟙 T.scheme)) T.boundary = T.boundary
    simp
  have h_regular_embedding_2 : tale_covering_condition ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion)
      (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
        (List.take (T.boundary.length - 1) ((ideal_sheaf_boundary_tower.boundary_comap_identity T).eraseIdx j))) := by
    rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure, List.take_of_length_le (le_of_eq (List.length_eraseIdx_of_lt hj))]
    exact h_covering_condition_5
  exact ⟨hV.charZero, h_intro_135,
    boundary_comap_condition_ideal_sheaf_boundary_tower_2 T hV h_intro_var2 j hj morphism_evaluation_at_points, hV.one_le_mult, hqc, aeval_homogeneous_scaling_span_integrality_transcendence, h_regular_embedding_2⟩

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
