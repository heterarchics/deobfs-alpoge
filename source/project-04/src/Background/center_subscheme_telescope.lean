import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_ideal_coprod
import Background.blowup_factorization
import Background.scheme_cover_isomorphism
import Background.noetherian_preservation
import Background.filtration_nontrivial_index
import Background.cosimplicial_transitions
import Background.ideal_sheaf_localization_4
import Background.scheme_closed_subset_maps
import Background.smooth_invariant_properties
import Background.coproduct_injection_topology
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.affine_embedding_tower
import Background.good_resolution_criterion
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace affine_embedding_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
  (S : affine_embedding_data k Y indexed_family_pullback_along_sigma)

def stage_map_to_spec_k (i : ℕ) : S.step_three i ⟶ Spec (CommRingCat.of k) :=
  S.chain_from_embedding.stratum_inclusion i ≫ S.ambient_structure_morphism

@[simp] theorem stage_map_to_spec_k_simp (i : ℕ) :
    S.stage_map_to_spec_k i = S.chain_from_embedding.stratum_inclusion i ≫ S.ambient_structure_morphism := rfl

def boundary_data (i : ℕ) : List (S.step_three i).IdealSheafData := S.ideal_sheaf_data_from_embedding.boundary i

theorem boundary_data_eq (i : ℕ) : S.boundary_data i = S.ideal_sheaf_data_from_embedding.boundary i := rfl

def telescope_to_zero (i : ℕ) : S.tower_subscheme i ⟶ S.tower_subscheme 0 :=
  Nat.rec (motive := fun j => S.tower_subscheme j ⟶ S.tower_subscheme 0) (𝟙 _)
    (fun j ih => S.subscheme_lift j ≫ ih) i

@[simp] theorem telescope_to_zero_at_zero : S.telescope_to_zero 0 = 𝟙 (S.tower_subscheme 0) := rfl

@[simp] theorem telescope_to_zero_succ (i : ℕ) :
    S.telescope_to_zero (i + 1) = S.subscheme_lift i ≫ S.telescope_to_zero i := rfl

def initial_map_to_Y : S.tower_subscheme 0 ⟶ Y :=
  (coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0) ≫ S.base_case_iso_choice.hom

theorem initial_map_to_Y_eq :
    S.initial_map_to_Y = (coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0) ≫ S.base_case_iso_choice.hom := rfl

theorem initial_map_commutes : S.initial_map_to_Y ≫ indexed_family_pullback_along_sigma = S.tower_subscheme_inclusion 0 ≫ S.stage_map_to_spec_k 0 := by
  have h_next_component : S.emb ≫ S.ambient_structure_morphism = indexed_family_pullback_along_sigma := S.emb_comp
  have hz : S.chain_from_embedding.stratum_inclusion 0 = S.chain_from_embedding.isoZero.hom :=
    blowup_sequence.tower_iso_zero_at_zero S.chain_from_embedding
  have hspec := S.base_case_commutes
  calc S.initial_map_to_Y ≫ indexed_family_pullback_along_sigma
      = (coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0) ≫ S.base_case_iso_choice.hom ≫ indexed_family_pullback_along_sigma := by
        rw [initial_map_to_Y_eq, Category.assoc]
    _ = ((coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0) ≫ S.base_case_iso_choice.hom ≫
          (S.emb ≫ S.chain_from_embedding.isoZero.inv)) ≫
          (S.chain_from_embedding.isoZero.hom ≫ S.ambient_structure_morphism) := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc, h_next_component]
    _ = S.tower_subscheme_inclusion 0 ≫ S.stage_map_to_spec_k 0 := by
        rw [hspec, stage_map_to_spec_k_simp, hz]

def stage_map_to_Y_ambient_embedding_tower (i : ℕ) : S.vanishing_subscheme_nash_blowing_up_tower i ⟶ Y :=
  S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ S.telescope_to_zero i ≫ S.initial_map_to_Y

theorem stage_map_to_Y_eq (i : ℕ) :
    S.stage_map_to_Y_ambient_embedding_tower i = S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ S.telescope_to_zero i ≫ S.initial_map_to_Y := rfl

def top_index_condition : Prop := S.tower_ideal_seq S.edge_length = ⊤

def smooth_composite_condition : Prop :=
  ∀ i, i < S.edge_length →
    AlgebraicGeometry.Smooth (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ S.tower_subscheme_inclusion i ≫ S.stage_map_to_spec_k i)

def dense_smooth_locus_condition : Prop :=
  ∀ i, i < S.edge_length →
    Dense ((S.stage_map_to_Y_ambient_embedding_tower i).base ⁻¹' (indexed_family_pullback_along_sigma.smoothLocus : Set ↥Y))

def closed_set_membership (h : S.tower_center_condition) : Prop :=
  (S.mk_tower_structure h).strata_in_set ((singular_locus_closed indexed_family_pullback_along_sigma : TopologicalSpace.Closeds ↥Y) : Set ↥Y)

def closed_subscheme_factorization : Prop :=
  ∀ i, i < S.edge_length →
    ∃ (T : (S.center_ideal_data i).subscheme.Opens),
      IsClosed ((T : Set ↥((S.center_ideal_data i).subscheme))) ∧
      ∃ e : S.vanishing_subscheme_nash_blowing_up_tower i ≅ T.toScheme,
        e.hom ≫ T.ι ≫ (S.center_ideal_data i).subschemeι = S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ S.tower_subscheme_inclusion i

def boundary_avoidance_condition : Prop :=
  ∀ i, i < S.edge_length → ∀ (j : ℕ) (hj : j < (S.boundary_data i).length),
    ∀ C ∈ irreducibleComponents ↥(S.vanishing_subscheme_nash_blowing_up_tower i),
      ¬ ((S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ S.tower_subscheme_inclusion i).base '' C ⊆
        ((((S.boundary_data i).get ⟨j, hj⟩).support : TopologicalSpace.Closeds ↥(S.step_three i)) :
          Set ↥(S.step_three i)))

def preimage_covering_condition : Prop :=
  ∀ i, i < S.edge_length →
    (S.stage_map_to_Y_ambient_embedding_tower i).base ⁻¹' ((singular_locus_closed indexed_family_pullback_along_sigma : TopologicalSpace.Closeds ↥Y) : Set ↥Y) =
      (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ S.tower_subscheme_inclusion i).base ⁻¹'
        (⋃ D ∈ S.boundary_data i,
          ((D.support : TopologicalSpace.Closeds ↥(S.step_three i)) : Set ↥(S.step_three i)))

def compatibility_condition_ambient_embedding_tower : Prop :=
  ∀ i, i < S.edge_length → locally_generated_by_chart (S.stage_map_to_spec_k i) (S.center_ideal_data i) (S.boundary_data i)

def smoothness_condition : Prop :=
  ∀ i, i ≤ S.edge_length → AlgebraicGeometry.Smooth (S.stage_map_to_spec_k i)

def tale_covering_condition_holds_on_chain : Prop :=
  ∀ i, i ≤ S.edge_length → tale_covering_condition (S.stage_map_to_spec_k i) (S.boundary_data i)

theorem coprod_inl_composition_identity (h : S.tower_center_condition) (j : ℕ) :
    (coprod.inl : S.tower_subscheme j ⟶ S.tower_step j) ≫ (S.mk_tower_structure h).stratum_inclusion j =
      S.telescope_to_zero j ≫ S.initial_map_to_Y := by
  induction j with
  | zero =>
    have h0 : (S.mk_tower_structure h).stratum_inclusion 0 = S.base_case_iso_choice.hom :=
      blowup_sequence.tower_iso_zero_at_zero (S.mk_tower_structure h)
    rw [h0, S.telescope_to_zero_at_zero, Category.id_comp, S.initial_map_to_Y_eq]
  | succ j ih =>
    have h_equiv : (S.mk_tower_structure h).val_tendsto_inf (Nat.le_succ j) = S.cover_map_nash_blowing_up_tower j := by
      rw [blowup_sequence.cosimplicial_object_transition_compat]
      exact S.tower_functor_map j
    have hd := (S.mk_tower_structure h).stratum_inclusion_compat (Nat.le_succ j)
    rw [h_equiv] at hd
    have e1 : (coprod.inl : S.tower_subscheme (j + 1) ⟶ S.tower_step (j + 1)) ≫
          (S.mk_tower_structure h).stratum_inclusion (j + 1)
        = ((coprod.inl : S.tower_subscheme (j + 1) ⟶ S.tower_step (j + 1)) ≫ S.cover_map_nash_blowing_up_tower j)
            ≫ (S.mk_tower_structure h).stratum_inclusion j :=
      ((Category.assoc (coprod.inl : S.tower_subscheme (j + 1) ⟶ S.tower_step (j + 1))
            (S.cover_map_nash_blowing_up_tower j) ((S.mk_tower_structure h).stratum_inclusion j)).trans
        (congrArg (fun f : S.tower_step (j + 1) ⟶ Y =>
          (coprod.inl : S.tower_subscheme (j + 1) ⟶ S.tower_step (j + 1)) ≫ f) hd)).symm
    have e2 : ((coprod.inl : S.tower_subscheme (j + 1) ⟶ S.tower_step (j + 1)) ≫ S.cover_map_nash_blowing_up_tower j)
            ≫ (S.mk_tower_structure h).stratum_inclusion j
        = (S.subscheme_lift j ≫ (coprod.inl : S.tower_subscheme j ⟶ S.tower_step j))
            ≫ (S.mk_tower_structure h).stratum_inclusion j :=
      congrArg (fun g : S.tower_subscheme (j + 1) ⟶ S.tower_step j =>
        g ≫ (S.mk_tower_structure h).stratum_inclusion j) (S.tower_map_inl_commutes j)
    have eval_rename_sum_inr_eq_aeval_map : (S.subscheme_lift j ≫ (coprod.inl : S.tower_subscheme j ⟶ S.tower_step j))
                                          ≫ (S.mk_tower_structure h).stratum_inclusion j
        = S.subscheme_lift j ≫ ((coprod.inl : S.tower_subscheme j ⟶ S.tower_step j)
            ≫ (S.mk_tower_structure h).stratum_inclusion j) :=
      Category.assoc _ _ _
    have bounded_rational_projection_with_lifting_main_implication_chains : S.subscheme_lift j ≫ ((coprod.inl : S.tower_subscheme j ⟶ S.tower_step j)
                                                                          ≫ (S.mk_tower_structure h).stratum_inclusion j)
        = S.subscheme_lift j ≫ (S.telescope_to_zero j ≫ S.initial_map_to_Y) :=
      congrArg (fun g : S.tower_subscheme j ⟶ Y => S.subscheme_lift j ≫ g) ih
    have main_implication_chain_main_implication_chains_2 : S.subscheme_lift j ≫ (S.telescope_to_zero j ≫ S.initial_map_to_Y)
        = S.telescope_to_zero (j + 1) ≫ S.initial_map_to_Y := by
      rw [S.telescope_to_zero_succ j, Category.assoc]
    exact e1.trans (e2.trans (eval_rename_sum_inr_eq_aeval_map.trans (bounded_rational_projection_with_lifting_main_implication_chains.trans main_implication_chain_main_implication_chains_2)))

end affine_embedding_data

def property_holds_ideal_sheaf_smooth_resolution_2 (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).top_index_condition

def property_holds_ideal_sheaf_smooth_resolution_3 (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).smooth_composite_condition

def property_holds_ideal_sheaf_smooth_resolution_4 (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).dense_smooth_locus_condition

def property_holds_ideal_sheaf_smooth_resolution_5 (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (h_univ_condition : universally_satisfies_condition A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).closed_set_membership (h_univ_condition k Y indexed_family_pullback_along_sigma)

def property_holds_ideal_sheaf_smooth_resolution_6 (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).closed_subscheme_factorization

def property_holds_ideal_sheaf_smooth_resolution_7 (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).boundary_avoidance_condition

def preimage_covering_holds (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).preimage_covering_condition

def compatibility_holds (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).compatibility_condition_ambient_embedding_tower

def smoothness_holds (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).smoothness_condition

def smooth_ideal_sheaf_family_universal_property (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tale_covering_condition_holds_on_chain

private theorem smooth_from_empty_scheme {Z : Scheme.{u}} (f : (⊥_ Scheme.{u}) ⟶ Z) :
    AlgebraicGeometry.Smooth f := by
  have hf : f = initial.to Z := initial.hom_ext _ _
  rw [hf]
  infer_instance

private theorem scheme_comp_base_preimage {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (W : Set ↥C) :
    (f ≫ g).base ⁻¹' W = f.base ⁻¹' (g.base ⁻¹' W) := by
  ext x
  simp

private theorem dense_in_empty_space {α : Type u} [TopologicalSpace α] [IsEmpty α]
    (T : Set α) : Dense T := fun x => isEmptyElim x

private theorem ideal_sheaf_data_on_empty_is_regular_embedding {X : Scheme.{u}} (hX : IsEmpty ↥X)
    (D : X.IdealSheafData) : is_regular_embedding D := fun x => (hX.false x).elim

private theorem smooth_eq_of_eq {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth f := by
  rw [h]
  exact hg

private theorem dense_preimage_eq_of_eq {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g) (W : Set ↥Z)
    (hg : Dense (g.base ⁻¹' W)) : Dense (f.base ⁻¹' W) := by
  rw [h]
  exact hg

private theorem eq_of_eq_x {X Z : Scheme.{u}} {f g : X ⟶ Z} (h : f = g)
    (W : TopologicalSpace.Closeds ↥Z) (hg : is_regular_embedding (vanishing_ideal_pullback g W)) :
    is_regular_embedding (vanishing_ideal_pullback f W) := by
  rw [h]
  exact hg

private theorem dense_coprod_gluing {A B : Scheme.{u}} (T : Set ↥(A ⨿ B))
    (hA : Dense ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' T))
    (hB : Dense ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' T)) : Dense T := by
  rw [dense_iff_inter_open]
  intro U hU kernel_nonzero
  obtain ⟨z, hz⟩ := kernel_nonzero
  by_cases h_eval_vanishes : z ∈ Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base
  · obtain ⟨a, ha⟩ := h_eval_vanishes
    have hopen : IsOpen ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' U) :=
      hU.preimage (Scheme.Hom.continuous _)
    have hne2 : ((coprod.inl : A ⟶ A ⨿ B).base ⁻¹' U).Nonempty := by
      refine ⟨a, ?_⟩
      rw [Set.mem_preimage, ha]
      exact hz
    obtain ⟨x, hxU, h_prod_ne_zero⟩ := (dense_iff_inter_open.mp hA) _ hopen hne2
    exact ⟨(coprod.inl : A ⟶ A ⨿ B).base x, hxU, h_prod_ne_zero⟩
  · have hzr : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [coprod_inr_range_compl_inl_range]
      exact h_eval_vanishes
    obtain ⟨b, hb⟩ := hzr
    have hopen : IsOpen ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' U) :=
      hU.preimage (Scheme.Hom.continuous _)
    have hne2 : ((coprod.inr : B ⟶ A ⨿ B).base ⁻¹' U).Nonempty := by
      refine ⟨b, ?_⟩
      rw [Set.mem_preimage, hb]
      exact hz
    obtain ⟨x, hxU, h_prod_ne_zero⟩ := (dense_iff_inter_open.mp hB) _ hopen hne2
    exact ⟨(coprod.inr : B ⟶ A ⨿ B).base x, hxU, h_prod_ne_zero⟩

private theorem dense_coprod_preimage {A B Z : Scheme.{u}} (g : A ⨿ B ⟶ Z) (W : Set ↥Z)
    (hA : Dense (((coprod.inl : A ⟶ A ⨿ B) ≫ g).base ⁻¹' W))
    (hB : Dense (((coprod.inr : B ⟶ A ⨿ B) ≫ g).base ⁻¹' W)) :
    Dense (g.base ⁻¹' W) := by
  refine dense_coprod_gluing _ ?_ ?_
  · rwa [scheme_comp_base_preimage] at hA
  · rwa [scheme_comp_base_preimage] at hB

private theorem dense_coprod_desc_preimage {P Q Z : Scheme.{u}} (a : P ⟶ Z) (b : Q ⟶ Z)
    (W : Set ↥Z) (ha : Dense (a.base ⁻¹' W)) (hb : Dense (b.base ⁻¹' W)) :
    Dense ((coprod.desc a b).base ⁻¹' W) := by
  refine dense_coprod_preimage (coprod.desc a b) W ?_ ?_
  · rw [coprod.inl_desc]
    exact ha
  · rw [coprod.inr_desc]
    exact hb

private theorem coprod_desc {P Q Z : Scheme.{u}} (a : P ⟶ Z) (b : Q ⟶ Z)
    (W : TopologicalSpace.Closeds ↥Z)
    (ha : is_regular_embedding (vanishing_ideal_pullback a W)) (hb : is_regular_embedding (vanishing_ideal_pullback b W)) :
    is_regular_embedding (vanishing_ideal_pullback (coprod.desc a b) W) := by
  refine is_regular_embedding.local_property_coprod_gluing (coprod.desc a b) W ?_ ?_
  · rw [coprod.inl_desc]
    exact ha
  · rw [coprod.inr_desc]
    exact hb

private theorem smooth_coprod_empty_left {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z) (hA : IsEmpty ↥A)
    (hP : AlgebraicGeometry.Smooth ((coprod.inr : P ⟶ A ⨿ P) ≫ g)) :
    AlgebraicGeometry.Smooth g := by
  have hdesc : coprod.desc ((coprod.inl : A ⟶ A ⨿ P) ≫ g)
      ((coprod.inr : P ⟶ A ⨿ P) ≫ g) = g :=
    coprod.hom_ext (by rw [coprod.inl_desc]) (by rw [coprod.inr_desc])
  have hA' : AlgebraicGeometry.Smooth ((coprod.inl : A ⟶ A ⨿ P) ≫ g) := by
    have := hA
    exact smooth_of_empty_source _
  exact smooth_eq_of_eq hdesc.symm (smooth_coprod_desc _ _ hA' hP)

private theorem dense_coprod_empty_left {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z) (W : Set ↥Z)
    (hA : IsEmpty ↥A)
    (hP : Dense (((coprod.inr : P ⟶ A ⨿ P) ≫ g).base ⁻¹' W)) : Dense (g.base ⁻¹' W) := by
  have := hA
  exact dense_coprod_preimage g W (dense_in_empty_space _) hP

private theorem coprod_empty_left {A P Z : Scheme.{u}} (g : A ⨿ P ⟶ Z)
    (W : TopologicalSpace.Closeds ↥Z) (hA : IsEmpty ↥A)
    (hP : is_regular_embedding (vanishing_ideal_pullback ((coprod.inr : P ⟶ A ⨿ P) ≫ g) W)) :
    is_regular_embedding (vanishing_ideal_pullback g W) :=
  is_regular_embedding.local_property_coprod_gluing g W (ideal_sheaf_data_on_empty_is_regular_embedding hA _) hP

private theorem smooth_eq_to_hom_comp {X₁ X₂ Z W : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (p : Z ⟶ W) (hg : AlgebraicGeometry.Smooth (g ≫ p)) :
    AlgebraicGeometry.Smooth ((eqToHom e ≫ g) ≫ p) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem is_proper_eq_to_hom_comp {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (hg : AlgebraicGeometry.IsProper g) : AlgebraicGeometry.IsProper (eqToHom e ≫ g) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem dense_eq_to_hom_preimage {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂) (g : X₂ ⟶ Z)
    (W : Set ↥Z) (hg : Dense (g.base ⁻¹' W)) : Dense ((eqToHom e ≫ g).base ⁻¹' W) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem eqToHom_preserves_closed_immersion {X₁ X₂ Z : Scheme.{u}} (e : X₁ = X₂)
    (g : X₂ ⟶ Z) (W : TopologicalSpace.Closeds ↥Z) (hg : is_regular_embedding (vanishing_ideal_pullback g W)) :
    is_regular_embedding (vanishing_ideal_pullback (eqToHom e ≫ g) W) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact hg

private theorem homeomorphism_preserves_irreducible_components {α β : Type u} [TopologicalSpace α]
    [TopologicalSpace β] (f : α → β) (g : β → α) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y)
    {C : Set β} (hC : C ∈ irreducibleComponents β) :
    g '' C ∈ irreducibleComponents α := by
  obtain ⟨hirr, hmax⟩ := hC
  refine ⟨hirr.image g hg.continuousOn, ?_⟩
  intro b hb hsub
  have hb' : IsIrreducible (f '' b) := hb.image f hf.continuousOn
  have h_c_subset_support : C ⊆ f '' b := by
    intro y hy
    exact ⟨g y, hsub ⟨y, hy, rfl⟩, hfg y⟩
  have h_log_product_bound := hmax hb' h_c_subset_support
  intro x hx
  exact ⟨f x, h_log_product_bound ⟨x, hx, rfl⟩, hgf x⟩

private theorem ideal_sheaf_data_list_prod_support {X : Scheme.{u}} (L : List X.IdealSheafData) :
    ((L.prod.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ⋃ D ∈ L, ((D.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  induction L with
  | nil =>
      rw [empty_list_prod_eq_top]
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_top]
  | cons D E ih =>
      rw [cons_list_prod]
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_mul, ih]

private theorem ideal_sheaf_data_comap_support {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) :
    (((I.comap f).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = f.base ⁻¹' ((I.support : TopologicalSpace.Closeds ↥Z) : Set ↥Z) := by
  simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]

private theorem noetherian_proper_morphism (h_proper : proper_morphism_condition.{u}) {X : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian X] (s : blowup_sequence X) :
    ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsProper (s.stratum_inclusion i) := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [blowup_sequence.tower_iso_zero_at_zero s]
      infer_instance
  | succ n ih =>
      intro hn
      have hlt : n < s.length := hn
      have : AlgebraicGeometry.IsNoetherian (s.blowup_sequence_term n) :=
        filtration_term_noetherian s n (le_of_lt hlt)
      have : AlgebraicGeometry.IsProper (s.stratum_inclusion n) := ih (le_of_lt hlt)
      have : AlgebraicGeometry.IsProper (s.blowup_sequence_step n) :=
        h_proper _ _ _ _ (s.cosimplicial_object_succ_center_commutative n hlt)
      have h1 : s.blowup_sequence_step n ≫ s.stratum_inclusion n = s.stratum_inclusion (n + 1) := by
        rw [blowup_sequence.cosimplicial_object_succ_transition]
        exact s.stratum_inclusion_compat (Nat.le_succ n)
      rw [← h1]
      infer_instance

private theorem filtration_compatibility_composition {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) :
    ∀ i : ℕ, S.telescope_to_zero i ≫ S.tower_subscheme_inclusion 0 ≫ S.stage_map_to_spec_k 0 = S.tower_subscheme_inclusion i ≫ S.stage_map_to_spec_k i := by
  intro i
  induction i with
  | zero => rw [S.telescope_to_zero_at_zero, Category.id_comp]
  | succ j ih =>
      have h2 : S.tower_map_nash_blowing_up_tower j ≫ S.chain_from_embedding.stratum_inclusion j = S.chain_from_embedding.stratum_inclusion (j + 1) := by
        rw [show S.tower_map_nash_blowing_up_tower j = S.chain_from_embedding.blowup_sequence_step j from rfl, blowup_sequence.cosimplicial_object_succ_transition]
        exact S.chain_from_embedding.stratum_inclusion_compat (Nat.le_succ j)
      have h1 : S.tower_map_nash_blowing_up_tower j ≫ S.stage_map_to_spec_k j = S.stage_map_to_spec_k (j + 1) := by
        rw [S.stage_map_to_spec_k_simp j, S.stage_map_to_spec_k_simp (j + 1), ← Category.assoc, h2]
      calc S.telescope_to_zero (j + 1) ≫ S.tower_subscheme_inclusion 0 ≫ S.stage_map_to_spec_k 0
          = S.subscheme_lift j ≫ (S.telescope_to_zero j ≫ S.tower_subscheme_inclusion 0 ≫ S.stage_map_to_spec_k 0) := by
            rw [S.telescope_to_zero_succ j, Category.assoc]
        _ = S.subscheme_lift j ≫ S.tower_subscheme_inclusion j ≫ S.stage_map_to_spec_k j := by rw [ih]
        _ = (S.subscheme_lift j ≫ S.tower_subscheme_inclusion j) ≫ S.stage_map_to_spec_k j := by rw [Category.assoc]
        _ = (S.tower_subscheme_inclusion (j + 1) ≫ S.tower_map_nash_blowing_up_tower j) ≫ S.stage_map_to_spec_k j := by rw [S.subscheme_lift_commutes]
        _ = S.tower_subscheme_inclusion (j + 1) ≫ (S.tower_map_nash_blowing_up_tower j ≫ S.stage_map_to_spec_k j) := by rw [Category.assoc]
        _ = S.tower_subscheme_inclusion (j + 1) ≫ S.stage_map_to_spec_k (j + 1) := by rw [h1]

private theorem filtration_morphism_factorization {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) (i : ℕ) :
    S.stage_map_to_Y_ambient_embedding_tower i ≫ indexed_family_pullback_along_sigma = S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ S.tower_subscheme_inclusion i ≫ S.stage_map_to_spec_k i := by
  rw [S.stage_map_to_Y_eq i, Category.assoc, Category.assoc, S.initial_map_commutes,
    filtration_compatibility_composition S i]

private theorem coprod_desc_compatibility {A₁ A₀ P Q Z : Scheme.{u}} (φ : Q ⟶ A₀)
    (τ : (A₁ ⨿ (P ⨿ Q)) ⟶ (A₀ ⨿ P)) (u : (A₁ ⨿ (P ⨿ Q)) ⟶ Z) (v : (A₀ ⨿ P) ⟶ Z)
    (w : Q ⟶ Z)
    (hτ : (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) ≫ τ
        = coprod.desc (coprod.inr : P ⟶ (A₀ ⨿ P)) (φ ≫ (coprod.inl : A₀ ⟶ (A₀ ⨿ P))))
    (fatou_component : τ ≫ v = u)
    (hw : φ ≫ ((coprod.inl : A₀ ⟶ (A₀ ⨿ P)) ≫ v) = w) :
    (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) ≫ u
      = coprod.desc ((coprod.inr : P ⟶ (A₀ ⨿ P)) ≫ v) w := by
  rw [← hw, ← fatou_component, ← Category.assoc (coprod.inr : (P ⨿ Q) ⟶ (A₁ ⨿ (P ⨿ Q))) τ v, hτ]
  apply coprod.hom_ext <;> simp

private theorem filtration_step_closed_immersion {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    (S : affine_embedding_data k Y indexed_family_pullback_along_sigma)
    (closed_subscheme_factor : S.closed_subscheme_factorization) (boundary_avoidance_condition_2 : S.boundary_avoidance_condition)
    (h_preimage_covering : S.preimage_covering_condition) (h_compat_embedding : S.compatibility_condition_ambient_embedding_tower) (h_tale_covering_6 : S.tale_covering_condition_holds_on_chain)
    (h_smoothness_3 : S.smoothness_condition) (h_smooth_inductive : smooth_inductive_condition.{u})
    (i : ℕ) (hi : i < S.edge_length) :
    is_regular_embedding (vanishing_ideal_pullback (S.stage_map_to_Y_ambient_embedding_tower i) (singular_locus_closed indexed_family_pullback_along_sigma)) := by
  obtain ⟨T, ht_exists, e, he⟩ := closed_subscheme_factor i hi
  have : AlgebraicGeometry.Smooth (S.stage_map_to_spec_k i) := h_smoothness_3 i (le_of_lt hi)
  have open_immersion_iso : AlgebraicGeometry.IsOpenImmersion e.inv := inferInstance
  have hgf : ∀ x : ↥(S.vanishing_subscheme_nash_blowing_up_tower i), e.inv.base (e.hom.base x) = x := by
    intro x
    simp
  have hfg : ∀ x : ↥(T.toScheme), e.hom.base (e.inv.base x) = x := by
    intro x
    simp
  have centralizer_adjoin_approx : e.inv ≫ (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ S.tower_subscheme_inclusion i) = T.ι ≫ (S.center_ideal_data i).subschemeι := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hbase : ∀ x : ↥(T.toScheme),
      (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ S.tower_subscheme_inclusion i).base (e.inv.base x)
        = (T.ι ≫ (S.center_ideal_data i).subschemeι).base x := by
    intro x
    have hh := congrArg (fun f : T.toScheme ⟶ S.step_three i => f.base x) centralizer_adjoin_approx
    simpa using hh
  have h_nilpotent_3 : ∀ D ∈ S.boundary_data i, ∀ C ∈ irreducibleComponents ↥(T.toScheme),
      ¬ ((T.ι ≫ (S.center_ideal_data i).subschemeι).base '' C ⊆
        ((D.support : TopologicalSpace.Closeds ↥(S.step_three i)) : Set ↥(S.step_three i))) := by
    intro D hD C hC hsub
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hD
    have hC' : e.inv.base '' C ∈ irreducibleComponents ↥(S.vanishing_subscheme_nash_blowing_up_tower i) :=
      homeomorphism_preserves_irreducible_components e.hom.base e.inv.base
        (Scheme.Hom.continuous _) (Scheme.Hom.continuous _) hgf hfg hC
    have h_zero_locus_prop : (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ S.tower_subscheme_inclusion i).base '' (e.inv.base '' C)
        = (T.ι ≫ (S.center_ideal_data i).subschemeι).base '' C := by
      rw [Set.image_image]
      exact Set.image_congr (fun x _ => hbase x)
    have hoff := boundary_avoidance_condition_2 i hi j hj (e.inv.base '' C) hC'
    rw [List.get_eq_getElem] at hoff
    exact hoff (by rw [h_zero_locus_prop]; exact hsub)
  have h_stage_result := h_smooth_inductive k (S.step_three i) (S.stage_map_to_spec_k i) (S.boundary_data i) (S.center_ideal_data i)
      (h_tale_covering_6 i (le_of_lt hi)) (h_compat_embedding i hi) T ht_exists h_nilpotent_3
  have hpre : ∀ W : Set ↥(S.step_three i),
      (T.ι ≫ (S.center_ideal_data i).subschemeι).base ⁻¹' W
        = e.inv.base ⁻¹' ((S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ S.tower_subscheme_inclusion i).base ⁻¹' W) := by
    intro W
    ext x
    simp only [Set.mem_preimage]
    rw [← hbase x]
  have h_boundary_comap : (((((S.boundary_data i).prod.comap
        (T.ι ≫ (S.center_ideal_data i).subschemeι)).support) :
          TopologicalSpace.Closeds ↥(T.toScheme)) : Set ↥(T.toScheme))
      = (T.ι ≫ (S.center_ideal_data i).subschemeι).base ⁻¹'
        (⋃ D ∈ S.boundary_data i,
          ((D.support : TopologicalSpace.Closeds ↥(S.step_three i)) : Set ↥(S.step_three i))) := by
    rw [ideal_sheaf_data_comap_support, ideal_sheaf_data_list_prod_support]
  have hrp : vanishing_ideal_pullback (e.inv ≫ S.stage_map_to_Y_ambient_embedding_tower i) (singular_locus_closed indexed_family_pullback_along_sigma)
      = ((S.boundary_data i).prod.comap (T.ι ≫ (S.center_ideal_data i).subschemeι)).radical := by
    refine vanishing_ideal_radical_characterization _ _ _ ?_
    rw [h_boundary_comap, hpre, ← h_preimage_covering i hi, scheme_comp_base_preimage]
  refine is_regular_embedding.local_property_local_check_open_cover (vanishing_ideal_pullback (S.stage_map_to_Y_ambient_embedding_tower i) (singular_locus_closed indexed_family_pullback_along_sigma))
      (fun _ : Unit => T.toScheme) (fun _ => e.inv) (fun _ => open_immersion_iso) ?_ ?_
  · intro x
    exact ⟨(), e.hom.base x, hgf x⟩
  · intro _
    rw [vanishing_ideal_comap_open_immersion_comp e.inv (S.stage_map_to_Y_ambient_embedding_tower i) (singular_locus_closed indexed_family_pullback_along_sigma), hrp]
    exact h_stage_result

private theorem filtration_smooth_composition {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma)
    (G : ∀ j, S.partial_sup_colimit j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.stage_map_to_Y_ambient_embedding_tower j))
    (h_tau_6 : S.smooth_composite_condition) :
    ∀ j, j ≤ S.edge_length → AlgebraicGeometry.Smooth (G j ≫ indexed_family_pullback_along_sigma) := by
  intro j
  induction j with
  | zero =>
      intro _
      exact smooth_from_empty_scheme (G 0 ≫ indexed_family_pullback_along_sigma)
  | succ j ih =>
      intro hj
      have hj' : j < S.edge_length := hj
      have e1 : G (j + 1) ≫ indexed_family_pullback_along_sigma
          = coprod.desc (G j ≫ indexed_family_pullback_along_sigma) (S.stage_map_to_Y_ambient_embedding_tower j ≫ indexed_family_pullback_along_sigma) :=
        (congrArg (fun t : S.partial_sup_colimit (j + 1) ⟶ Y => t ≫ indexed_family_pullback_along_sigma) (hG j)).trans
          (coprod.desc_comp indexed_family_pullback_along_sigma (G j) (S.stage_map_to_Y_ambient_embedding_tower j))
      refine smooth_eq_of_eq e1 ?_
      refine smooth_coprod_desc _ _ (ih (le_of_lt hj')) ?_
      exact smooth_eq_of_eq (filtration_morphism_factorization S j) (h_tau_6 j hj')

private theorem filtration_dense_smooth_locus_preimage {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] (S : affine_embedding_data k Y indexed_family_pullback_along_sigma)
    (G : ∀ j, S.partial_sup_colimit j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.stage_map_to_Y_ambient_embedding_tower j))
    (homog_vanishing : S.dense_smooth_locus_condition) :
    ∀ j, j ≤ S.edge_length → Dense ((G j).base ⁻¹' (indexed_family_pullback_along_sigma.smoothLocus : Set ↥Y)) := by
  intro j
  induction j with
  | zero =>
      intro _
      have : IsEmpty ↥(S.partial_sup_colimit 0) := (inferInstance : IsEmpty ↥(⊥_ Scheme.{u}))
      exact dense_in_empty_space _
  | succ j ih =>
      intro hj
      have hj' : j < S.edge_length := hj
      refine dense_preimage_eq_of_eq (hG j) _ ?_
      exact dense_coprod_desc_preimage _ _ _ (ih (le_of_lt hj')) (homog_vanishing j hj')

private theorem filtration_closed_immersion_all_steps {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) (G : ∀ j, S.partial_sup_colimit j ⟶ Y)
    (hG : ∀ j, G (j + 1) = coprod.desc (G j) (S.stage_map_to_Y_ambient_embedding_tower j))
    (closed_subscheme_factor : S.closed_subscheme_factorization) (boundary_avoidance_condition_2 : S.boundary_avoidance_condition)
    (h_preimage_covering : S.preimage_covering_condition) (h_compat_embedding : S.compatibility_condition_ambient_embedding_tower) (h_tale_covering_6 : S.tale_covering_condition_holds_on_chain)
    (h_smoothness_3 : S.smoothness_condition) (h_smooth_inductive : smooth_inductive_condition.{u}) :
    ∀ j, j ≤ S.edge_length → is_regular_embedding (vanishing_ideal_pullback (G j) (singular_locus_closed indexed_family_pullback_along_sigma)) := by
  intro j
  induction j with
  | zero =>
      intro _
      exact ideal_sheaf_data_on_empty_is_regular_embedding (inferInstance : IsEmpty ↥(⊥_ Scheme.{u}))
        (vanishing_ideal_pullback (G 0) (singular_locus_closed indexed_family_pullback_along_sigma))
  | succ j ih =>
      intro hj
      have hj' : j < S.edge_length := hj
      refine eq_of_eq_x (hG j) _ ?_
      exact coprod_desc _ _ _ (ih (le_of_lt hj'))
        (filtration_step_closed_immersion S closed_subscheme_factor boundary_avoidance_condition_2 h_preimage_covering h_compat_embedding h_tale_covering_6 h_smoothness_3
          h_smooth_inductive j hj')

private theorem main_result_filtration_construction {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma]
    (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) (h : S.tower_center_condition)
    (top_index_cond : S.top_index_condition) (h_tau_6 : S.smooth_composite_condition) (homog_vanishing : S.dense_smooth_locus_condition)
    (h_closed_membership : S.closed_set_membership h) (closed_subscheme_factor : S.closed_subscheme_factorization)
    (boundary_avoidance_condition_2 : S.boundary_avoidance_condition) (h_preimage_covering : S.preimage_covering_condition)
    (h_compat_embedding : S.compatibility_condition_ambient_embedding_tower) (h_smoothness_3 : S.smoothness_condition) (h_tale_covering_6 : S.tale_covering_condition_holds_on_chain)
    (h_smooth_inductive : smooth_inductive_condition.{u}) (h_proper : proper_morphism_condition.{u}) :
    is_good_resolution k Y indexed_family_pullback_along_sigma (S.to_scheme_morphism h) := by
  have : IsNoetherianRing ↑(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian Y := noetherian_of_locally_finite_type indexed_family_pullback_along_sigma
  have h_f_eq_enreal : ∀ j : ℕ, S.cover_map_nash_blowing_up_tower j ≫ (S.mk_tower_structure h).stratum_inclusion j
      = (S.mk_tower_structure h).stratum_inclusion (j + 1) := by
    intro j
    have h_equiv : (S.mk_tower_structure h).val_tendsto_inf (Nat.le_succ j) = S.cover_map_nash_blowing_up_tower j := by
      rw [blowup_sequence.cosimplicial_object_transition_compat]
      exact S.tower_functor_map j
    have hd := (S.mk_tower_structure h).stratum_inclusion_compat (Nat.le_succ j)
    rw [h_equiv] at hd
    exact hd
  have h_t_prop : ∀ j : ℕ, S.vanishing_subscheme_inclusion_nash_blowing_up_tower j ≫ ((coprod.inl : S.tower_subscheme j ⟶ S.tower_step j) ≫
      (S.mk_tower_structure h).stratum_inclusion j) = S.stage_map_to_Y_ambient_embedding_tower j := by
    intro j
    rw [S.coprod_inl_composition_identity h j]
    exact (S.stage_map_to_Y_eq j).symm
  have h_deriv_eq : ∀ j : ℕ,
      ((coprod.inr : S.partial_sup_colimit (j + 1) ⟶ S.tower_step (j + 1)) ≫
          (S.mk_tower_structure h).stratum_inclusion (j + 1))
        = coprod.desc ((coprod.inr : S.partial_sup_colimit j ⟶ S.tower_step j) ≫
            (S.mk_tower_structure h).stratum_inclusion j) (S.stage_map_to_Y_ambient_embedding_tower j) := fun j =>
    coprod_desc_compatibility (S.vanishing_subscheme_inclusion_nash_blowing_up_tower j) (S.cover_map_nash_blowing_up_tower j) ((S.mk_tower_structure h).stratum_inclusion (j + 1))
      ((S.mk_tower_structure h).stratum_inclusion j) (S.stage_map_to_Y_ambient_embedding_tower j) (coprod.inr_desc _ _) (h_f_eq_enreal j) (h_t_prop j)
  have h_edge_empty : IsEmpty ↥(S.tower_subscheme S.edge_length) := by
    have h2 : Set.range ⇑(S.tower_subscheme_inclusion S.edge_length)
        = (((S.tower_ideal_seq S.edge_length).support : TopologicalSpace.Closeds ↥(S.step_three S.edge_length)) :
          Set ↥(S.step_three S.edge_length)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι _
    have h3 : (((S.tower_ideal_seq S.edge_length).support : TopologicalSpace.Closeds ↥(S.step_three S.edge_length)) :
        Set ↥(S.step_three S.edge_length)) = ∅ := by
      have h1 : S.tower_ideal_seq S.edge_length = ⊤ := top_index_cond
      simp [h1, AlgebraicGeometry.Scheme.IdealSheafData.support_top]
    rw [h3] at h2
    exact Set.range_eq_empty_iff.mp h2
  have htop : (S.to_scheme_morphism h).top_stratum_inclusion
      = eqToHom (blowup_sequence.top_of_top_eq_top (S.mk_tower_structure h)) ≫ (S.mk_tower_structure h).top_stratum_inclusion :=
    blowup_sequence.val_eqToHom_compat (S.mk_tower_structure h)
  have h_preimage_top_2 : (S.mk_tower_structure h).top_stratum_inclusion = (S.mk_tower_structure h).stratum_inclusion S.edge_length :=
    blowup_sequence.cosimplicial_object_last_map_eq_top (S.mk_tower_structure h)
  have smooth_6 : AlgebraicGeometry.Smooth
      (((coprod.inr : S.partial_sup_colimit S.edge_length ⟶ S.tower_step S.edge_length) ≫
        (S.mk_tower_structure h).stratum_inclusion S.edge_length) ≫ indexed_family_pullback_along_sigma) :=
    filtration_smooth_composition S
      (fun j => (coprod.inr : S.partial_sup_colimit j ⟶ S.tower_step j) ≫ (S.mk_tower_structure h).stratum_inclusion j)
      h_deriv_eq h_tau_6 S.edge_length le_rfl
  have h_dense : Dense ((((coprod.inr : S.partial_sup_colimit S.edge_length ⟶ S.tower_step S.edge_length) ≫
      (S.mk_tower_structure h).stratum_inclusion S.edge_length)).base ⁻¹' (indexed_family_pullback_along_sigma.smoothLocus : Set ↥Y)) :=
    filtration_dense_smooth_locus_preimage S
      (fun j => (coprod.inr : S.partial_sup_colimit j ⟶ S.tower_step j) ≫ (S.mk_tower_structure h).stratum_inclusion j)
      h_deriv_eq homog_vanishing S.edge_length le_rfl
  have h_regular_embedding : is_regular_embedding (vanishing_ideal_pullback
      ((coprod.inr : S.partial_sup_colimit S.edge_length ⟶ S.tower_step S.edge_length) ≫
        (S.mk_tower_structure h).stratum_inclusion S.edge_length) (singular_locus_closed indexed_family_pullback_along_sigma)) :=
    filtration_closed_immersion_all_steps S
      (fun j => (coprod.inr : S.partial_sup_colimit j ⟶ S.tower_step j) ≫ (S.mk_tower_structure h).stratum_inclusion j)
      h_deriv_eq closed_subscheme_factor boundary_avoidance_condition_2 h_preimage_covering h_compat_embedding h_tale_covering_6 h_smoothness_3 h_smooth_inductive S.edge_length le_rfl
  have forall_index_leq : AlgebraicGeometry.Smooth ((S.mk_tower_structure h).stratum_inclusion S.edge_length ≫ indexed_family_pullback_along_sigma) := by
    refine smooth_coprod_empty_left (A := S.tower_subscheme S.edge_length) (P := S.partial_sup_colimit S.edge_length)
      ((S.mk_tower_structure h).stratum_inclusion S.edge_length ≫ indexed_family_pullback_along_sigma) h_edge_empty ?_
    exact smooth_eq_of_eq (Category.assoc _ _ _).symm smooth_6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [htop, h_preimage_top_2]
    refine smooth_eq_to_hom_comp _ _ _ ?_
    exact forall_index_leq
  · rw [htop, h_preimage_top_2]
    exact is_proper_eq_to_hom_comp _ _
      (noetherian_proper_morphism h_proper (S.mk_tower_structure h) S.edge_length le_rfl)
  · exact cover_gluing_is_iso_on_smooth_locus indexed_family_pullback_along_sigma _ (blowup_sequence.preserves_membership _ h_closed_membership)
  · rw [htop, h_preimage_top_2]
    refine dense_eq_to_hom_preimage _ _ _ ?_
    exact dense_coprod_empty_left (A := S.tower_subscheme S.edge_length) (P := S.partial_sup_colimit S.edge_length)
      _ _ h_edge_empty h_dense
  · exact blowup_sequence.preserves_membership _ h_closed_membership
  · rw [htop, h_preimage_top_2]
    refine eqToHom_preserves_closed_immersion _ _ _ ?_
    exact coprod_empty_left (A := S.tower_subscheme S.edge_length)
      (P := S.partial_sup_colimit S.edge_length) _ _ h_edge_empty h_regular_embedding

theorem main_theorem_universal (A : smooth_ideal_sheaf_data_family.{u})
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (h_univ_condition : universally_satisfies_condition A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence)
    (top_index_cond : property_holds_ideal_sheaf_smooth_resolution_2 A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence)
    (h_tau_6 : property_holds_ideal_sheaf_smooth_resolution_3 A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence)
    (homog_vanishing : property_holds_ideal_sheaf_smooth_resolution_4 A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence)
    (h_closed_membership : property_holds_ideal_sheaf_smooth_resolution_5 A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence h_univ_condition)
    (closed_subscheme_factor : property_holds_ideal_sheaf_smooth_resolution_6 A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence)
    (boundary_avoidance_condition_2 : property_holds_ideal_sheaf_smooth_resolution_7 A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence)
    (h_preimage_covering : preimage_covering_holds A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence)
    (h_compat_embedding : compatibility_holds A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence)
    (h_smoothness_3 : smoothness_holds A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence)
    (h_tale_covering_6 : smooth_ideal_sheaf_family_universal_property A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence)
    (h_smooth_inductive : smooth_inductive_condition.{u}) (h_proper : proper_morphism_condition.{u}) :
    ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
      [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y],
      is_good_resolution k Y indexed_family_pullback_along_sigma
        ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).to_scheme_morphism (h_univ_condition k Y indexed_family_pullback_along_sigma)) := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _
  exact main_result_filtration_construction (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma)
    (h_univ_condition k Y indexed_family_pullback_along_sigma) (top_index_cond k Y indexed_family_pullback_along_sigma) (h_tau_6 k Y indexed_family_pullback_along_sigma) (homog_vanishing k Y indexed_family_pullback_along_sigma) (h_closed_membership k Y indexed_family_pullback_along_sigma)
    (closed_subscheme_factor k Y indexed_family_pullback_along_sigma) (boundary_avoidance_condition_2 k Y indexed_family_pullback_along_sigma) (h_preimage_covering k Y indexed_family_pullback_along_sigma) (h_compat_embedding k Y indexed_family_pullback_along_sigma) (h_smoothness_3 k Y indexed_family_pullback_along_sigma)
    (h_tale_covering_6 k Y indexed_family_pullback_along_sigma) h_smooth_inductive h_proper

end ideal_sheaf_smooth_resolution

end
