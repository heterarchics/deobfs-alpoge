import Mathlib
import Background.blowup_factorization
import Background.scheme_ideal_support
import Background.noetherian_preservation
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.noetherian_affine_morphisms
import Background.closed_immersion_pullback
import Background.krull_dimension_properties
import Background.krull_dim_local_bound
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.ideal_sheaf_construction
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem topological_krull_dim_nonempty_ne_bot (X : Scheme.{u}) [Nonempty ↥X] :
    topologicalKrullDim ↥X ≠ ⊥ := by
  intro hb
  have hb' : Order.krullDim (IrreducibleCloseds ↥X) = ⊥ := hb
  have hE : IsEmpty (IrreducibleCloseds ↥X) := Order.krullDim_eq_bot_iff.mp hb'
  obtain ⟨x⟩ := ‹Nonempty ↥X›
  exact hE.false ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩

theorem krull_dim_nonempty_ge_one (X : Scheme.{u}) [Nonempty ↥X] : 1 ≤ scheme_dim X := by
  rw [scheme_dim_unfold]
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (topological_krull_dim_nonempty_ne_bot X)
  rw [← hn, withbot_enat_to_nat_coe_eq]
  exact Nat.le_add_left 1 _

theorem krull_dim_empty_eq_zero (X : Scheme.{u}) [IsEmpty ↥X] : scheme_dim X = 0 := by
  have hE : IsEmpty (IrreducibleCloseds ↥X) := by
    constructor
    intro C
    obtain ⟨x, -⟩ := C.2.1
    exact isEmptyElim x
  have h : topologicalKrullDim ↥X = ⊥ := Order.krullDim_eq_bot_iff.mpr hE
  rw [scheme_dim_unfold, h, withbot_enat_to_nat_bot_eq_zero]

private theorem subscheme_equiv_range {X : Scheme.{u}} (D : X.IdealSheafData) :
    Nonempty (↥D.subscheme ≃ₜ ↥(Set.range ⇑D.subschemeι)) :=
  ⟨(Scheme.Hom.isClosedEmbedding D.subschemeι).toIsEmbedding.toHomeomorph⟩

private theorem subscheme_range_is_closed {X : Scheme.{u}} (D : X.IdealSheafData) :
    IsClosed (Set.range ⇑D.subschemeι) :=
  (Scheme.Hom.isClosedEmbedding D.subschemeι).isClosed_range

theorem subscheme_dim_strictly_less (X : Scheme.{u}) [Nonempty ↥X]
    (hfin : topologicalKrullDim ↥X < ⊤) (D : X.IdealSheafData) (hD : locally_principal_ideal D) :
    scheme_dim D.subscheme < scheme_dim X := by
  rcases isEmpty_or_nonempty ↥D.subscheme with hem | kernel_nonzero
  · have := hem
    rw [krull_dim_empty_eq_zero D.subscheme]
    exact lt_of_lt_of_le Nat.zero_lt_one (krull_dim_nonempty_ge_one X)
  · have := kernel_nonzero
    obtain ⟨e⟩ := subscheme_equiv_range D
    have hrange : Set.range ⇑D.subschemeι = (D.support : Set ↥X) :=
      Scheme.IdealSheafData.range_subschemeι D
    refine closed_subscheme_homeomorphic_krull_dim_lt X D.subscheme (Set.range ⇑D.subschemeι)
      (subscheme_range_is_closed D) ?_ ?_ hfin e
    · exact Set.range_nonempty _
    · intro C hC hsub
      rw [hrange] at hsub
      exact hD.irreducible_component_not_in_support hC hsub

theorem connected_component_subset_is_open_noetherian {X : Type u} [TopologicalSpace X]
    [NoetherianSpace X] (P : Set X) : IsOpen {x : X | connectedComponent x ⊆ P} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨connectedComponent x, ?_, connected_component_is_open_noetherian X x,
    mem_connectedComponent⟩
  intro y hy
  show connectedComponent y ⊆ P
  rw [← connectedComponent_eq hy]
  exact hx

theorem connected_component_preimage_open_subscheme (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] (D : X.IdealSheafData) (P : Set ↥X) :
    IsOpen {x : ↥D.subscheme | connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' P} := by
  have := ideal_sheaf_smooth_resolution.subscheme_noetherian D
  exact connected_component_subset_is_open_noetherian _

theorem tower_step_is_proper (T : torsion_data.{u}) (hV : T.good_hypotheses) (_hm : 1 ≤ T.mult)
    (s : T.ultrafilter_limit_homomorphism) : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition :=
  tower_with_ideal_data.tower_component_proper_subscheme_condition generic_freeness_condition_holds hV s

theorem boundary_connected_component_open (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult} := by
  have := hV.noetherian_scheme_from_condition
  have hN : NoetherianSpace ↥T.scheme := inferInstance
  obtain ⟨e⟩ := subscheme_equiv_range (T.boundary.get ⟨j, hj⟩)
  have : NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    noetherianSpace_of_surjective _ e.symm.continuous e.symm.surjective
  exact connected_component_subset_is_open_noetherian _

theorem boundary_connected_component_open_noetherian (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length) :
    IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' ideal_sheaf_vanishing_set T.ideal T.mult} :=
  connected_component_preimage_open_subscheme T.scheme
    (T.boundary.get ⟨j, hj⟩) (ideal_sheaf_vanishing_set T.ideal T.mult)

private theorem boundary_get_mem_boundary (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
  simp

theorem recursive_step_dim_drops (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (kernel_nonzero : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) :
    (ideal_sheaf_boundary_tower.substitute_boundary_subscheme T j hj I₀ E₀).dim < T.dim := by
  obtain ⟨x, -⟩ := kernel_nonzero
  have : Nonempty ↥T.scheme := ⟨x⟩
  have theorem_aux : ideal_sheaf_smooth_over_field T.stratum_inclusion (T.boundary.get ⟨j, hj⟩) :=
    hV.tale_covering_3.1 _ (boundary_get_mem_boundary T j hj)
  have h_locally_principal_4 : locally_principal_ideal (T.boundary.get ⟨j, hj⟩) := theorem_aux.1
  have hlt := subscheme_dim_strictly_less T.scheme
    hV.scheme_krull_dim_lt_top (T.boundary.get ⟨j, hj⟩) h_locally_principal_4
  exact hlt

structure resolution_inductive_hypothesis_ideal_sheaf_smooth_resolution (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) : Prop where
  torsion_mult_bound : ∀ (T : torsion_data.{u}), T.good_hypotheses → T.multiplicity_bound_torsion_data_pullback_tower →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * J = T.ideal
  h_inductive_step_2 : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ → (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition),
        (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
            (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).tower_conditions
          T.stratum_inclusion T.ideal T.mult T.boundary
  resolution_inductive_claim : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ →
      ∀ (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)),
      (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition),
        (scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
            (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).tower_conditions
          T.stratum_inclusion T.ideal T.mult T.boundary
  boundary_divisor_property_ideal_sheaf_smooth_resolution_3 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
  multiplicity_bound_3 : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ → (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses
  ih_statement : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ → (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses
  h_multiplicity_bound : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ → (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (i : ℕ),
        i ≤ s.length →
        ∀ x : ↥((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
            (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).obj i),
          ideal_sheaf_order ((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
            (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  multiplicity_bound_2 : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ →
      ∀ (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)),
      (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (i : ℕ),
        i ≤ s.length + 1 →
        ∀ x : ↥((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
            (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).obj i),
          ideal_sheaf_order ((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
            (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  locus_disjoint_kernel_support_inductive : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ → (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition),
        ideal_sheaf_vanishing_set (s.ideal s.length) T.mult = (∅ : Set ↥(s.blowup_sequence_term s.length)) →
        (ideal_sheaf_vanishing_set ((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
              (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult s.length) T.mult ∩
            ((Scheme.Hom.ker (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj
                (ideal_sheaf_boundary_tower.ideal_comap_identity T) (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr
                s.length)).support :
              Set ↥((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
                (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).obj s.length))) = ∅
  locus_disjoint_kernel_support_extend : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ →
      ∀ (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)),
      (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition),
        ideal_sheaf_vanishing_set (s.ideal s.length) T.mult = (∅ : Set ↥(s.blowup_sequence_term s.length)) →
        (ideal_sheaf_vanishing_set ((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
                (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                  (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult
              (s.length + 1)) T.mult ∩
            ((Scheme.Hom.ker (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj
                (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj) (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr
                s.length)).support :
              Set ↥((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr).obj s.length))) = ∅
  ih_statement_2 : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : scheme_tower S) (d' : scheme_tower S') (hc : d.proper_subscheme_condition)
        (hc' : d'.proper_subscheme_condition),
        stratification_lift ψ d'.to_sphereLike d.to_sphereLike →
        stratification_lift φ (lifted_filtration_ideal_sheaf_smooth_resolution σ' d' hres hno hc').to_sphereLike
          (lifted_filtration_ideal_sheaf_smooth_resolution σ d hres hno hc).to_sphereLike
  h_morphism_compat : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : scheme_tower S) (d' : scheme_tower S') (hc : d.proper_subscheme_condition)
        (hc' : d'.proper_subscheme_condition),
        morphism_respects_complexes ψ d'.to_sphereLike d.to_sphereLike →
        morphism_respects_complexes φ (lifted_filtration_ideal_sheaf_smooth_resolution σ' d' hres hno hc').to_sphereLike
          (lifted_filtration_ideal_sheaf_smooth_resolution σ d hres hno hc).to_sphereLike
  h_multiplicity_bound_4 : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ → (ideal_sheaf_boundary_tower.boundary_step_default T j hj).good_hypotheses →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_default T j hj).ultrafilter_limit_homomorphism)
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (i : ℕ),
        i ≤ s.length →
        ((ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
              (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult i).comap
            (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_sheaf_boundary_tower.ideal_comap_identity T)
              (ideal_sheaf_boundary_tower.boundary_comap_identity T) s hpr i) = s.ideal i
  multiplicity_bound : ∀ (T : torsion_data.{u}) (hV : T.good_hypotheses), T.multiplicity_bound_torsion_data_pullback_tower →
    T.finite_type_multiplicity_condition hV.locally_finite_type_13 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤ →
      ∀ (hb : normalized_blowup (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)),
      (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).good_hypotheses →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (ideal_sheaf_boundary_tower.boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
        (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (i : ℕ),
        i ≤ s.length →
        ((scheme_tower.dia_extend (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
              (ideal_sheaf_boundary_tower.boundary_subscheme_construction hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
                (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr)).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult
              (i + 1)).comap
            (ideal_sheaf_boundary_tower.boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_sheaf_boundary_tower.restricted_ideal_at_boundary_j T j hj)
              (ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj) s hpr i) = s.ideal i
  good_hypotheses_11 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L), (T.map_graded_complex L f).good_hypotheses →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.map_graded_complex L f).boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.map_graded_complex L f) j hj' =
        (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap
          (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
  good_hypotheses_implies : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
      (T.pullback_structure Y q h).good_hypotheses →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.pullback_structure Y q h).boundary.length),
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 (T.pullback_structure Y q h) j hj' =
        (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h
  boundary_ideal_trivial_at_multiplicity_one : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData), T.mult = 1 →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).good_hypotheses →
      T.ideal = pushforward_ideal (T.boundary.get ⟨j, hj⟩).subschemeι J →
      ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤
  good_hypotheses_6 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      AlgebraicGeometry.Smooth
        ((ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).subschemeι ≫ T.stratum_inclusion)
  boundary_divisor_property_ideal_sheaf_smooth_resolution_2 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      locally_generated_by_chart T.stratum_inclusion (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.boundary
  ih_3 : ∀ (T : torsion_data.{u}), T.good_hypotheses →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      (((ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme)) ⊆
        ideal_sheaf_vanishing_set T.ideal T.mult

theorem resolution_inductive_hypothesis_ideal_sheaf_smooth_resolution.todual_structure_bundle {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} (h : resolution_inductive_hypothesis_ideal_sheaf_smooth_resolution hres hno) :
    resolution_inductive_conditions hres hno where
  torsion_mult_bound := h.torsion_mult_bound
  h_inductive_step_2 := h.h_inductive_step_2
  resolution_inductive_claim := h.resolution_inductive_claim
  boundary_divisor_property_ideal_sheaf_smooth_resolution_3 := h.boundary_divisor_property_ideal_sheaf_smooth_resolution_3
  recursive_step_dim_drops := fun T hV kernel_nonzero j hj I₀ E₀ => recursive_step_dim_drops T hV kernel_nonzero j hj I₀ E₀
  multiplicity_bound_3 := h.multiplicity_bound_3
  ih_statement := h.ih_statement
  h_multiplicity_bound := h.h_multiplicity_bound
  multiplicity_bound_2 := h.multiplicity_bound_2
  locus_disjoint_kernel_support_inductive := h.locus_disjoint_kernel_support_inductive
  locus_disjoint_kernel_support_extend := h.locus_disjoint_kernel_support_extend
  h_condition_6 := fun T hV hm s => tower_step_is_proper T hV hm s
  ih_statement_2 := h.ih_statement_2
  h_morphism_compat := h.h_morphism_compat
  h_multiplicity_bound_4 := h.h_multiplicity_bound_4
  multiplicity_bound := h.multiplicity_bound
  good_hypotheses_11 := h.good_hypotheses_11
  good_hypotheses_implies := h.good_hypotheses_implies
  boundary_ideal_trivial_at_multiplicity_one := h.boundary_ideal_trivial_at_multiplicity_one
  boundary_connected_component_open := fun T hV j hj => boundary_connected_component_open T hV j hj
  good_hypotheses_6 := h.good_hypotheses_6
  boundary_divisor_property_ideal_sheaf_smooth_resolution_2 := h.boundary_divisor_property_ideal_sheaf_smooth_resolution_2
  ih_3 := h.ih_3

end ideal_sheaf_smooth_resolution

end
