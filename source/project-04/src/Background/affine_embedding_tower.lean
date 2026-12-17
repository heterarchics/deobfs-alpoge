import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.filtration_nontrivial_index
import Background.ideal_sheaf_comap_support
import Background.affine_space_coordinates
import Background.ideal_sheaf_localization_4
import Background.smooth_invariant_properties
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_construction
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

structure affine_embedding_data (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] : Type (u + 1) where
  polynomial_nonunit_divisor_exists : smooth_ideal_sheaf_data_family.{u}
  dim : ℕ
  emb : Y ⟶ affine_space k (ULift.{u} (Fin dim))
  is_closed_immersion_5 : AlgebraicGeometry.IsClosedImmersion emb
  gen_generic_preservation_2 : gen_generic_preservation (Scheme.Hom.ker emb)
  emb_comp : emb ≫ affine_space_projection k (ULift.{u} (Fin dim)) = indexed_family_pullback_along_sigma
  smooth_5 : AlgebraicGeometry.Smooth (affine_space_projection k (ULift.{u} (Fin dim)))
  tale_covering_5 : tale_covering_condition (affine_space_projection k (ULift.{u} (Fin dim)))
      ([] : List (affine_space k (ULift.{u} (Fin dim))).IdealSheafData)

namespace affine_embedding_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
  (S : affine_embedding_data k Y indexed_family_pullback_along_sigma)

abbrev ambient_affine_space : Scheme.{u} := affine_space k (ULift.{u} (Fin S.dim))

abbrev ambient_structure_morphism : S.ambient_affine_space ⟶ Spec (CommRingCat.of k) :=
  affine_space_projection k (ULift.{u} (Fin S.dim))

def ideal_sheaf_data_from_embedding : tower_resolution_data S.ambient_structure_morphism (Scheme.Hom.ker S.emb)
    ([] : List S.ambient_affine_space.IdealSheafData) :=
  haveI := S.smooth_5
  S.polynomial_nonunit_divisor_exists k S.ambient_affine_space S.ambient_structure_morphism (Scheme.Hom.ker S.emb) S.gen_generic_preservation_2 []
    S.tale_covering_5

def chain_from_embedding : blowup_sequence S.ambient_affine_space := S.ideal_sheaf_data_from_embedding.toblowup_sequence

abbrev edge_length : ℕ := S.chain_from_embedding.length

abbrev step_three (i : ℕ) : Scheme.{u} := S.chain_from_embedding.blowup_sequence_term i

abbrev tower_map_nash_blowing_up_tower (i : ℕ) : S.step_three (i + 1) ⟶ S.step_three i := S.chain_from_embedding.blowup_sequence_step i

abbrev center_ideal_data (i : ℕ) : (S.step_three i).IdealSheafData := S.chain_from_embedding.center i

def tower_ideal_seq (i : ℕ) : (S.step_three i).IdealSheafData :=
  Nat.rec (motive := fun j => (S.step_three j).IdealSheafData)
    (Scheme.Hom.ker (S.emb ≫ S.chain_from_embedding.isoZero.inv))
    (fun j ih => ideal_sheaf_data_ker_of_morphism (S.tower_map_nash_blowing_up_tower j) (S.center_ideal_data j) ih) i

@[simp] theorem tower_ideal_seq_zero :
    S.tower_ideal_seq 0 = Scheme.Hom.ker (S.emb ≫ S.chain_from_embedding.isoZero.inv) := rfl

@[simp] theorem tower_ideal_seq_succ (i : ℕ) :
    S.tower_ideal_seq (i + 1) =
      ideal_sheaf_data_ker_of_morphism (S.tower_map_nash_blowing_up_tower i) (S.center_ideal_data i) (S.tower_ideal_seq i) := rfl

abbrev tower_subscheme (i : ℕ) : Scheme.{u} := (S.tower_ideal_seq i).subscheme

abbrev tower_subscheme_inclusion (i : ℕ) : S.tower_subscheme i ⟶ S.step_three i := (S.tower_ideal_seq i).subschemeι

theorem center_subscheme_noetherian (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.step_three i)] :
    TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i) :=
  subscheme_noetherian (S.tower_ideal_seq i)

theorem subscheme_lift_exists (i : ℕ) :
    ∃ f : S.tower_subscheme (i + 1) ⟶ S.tower_subscheme i,
      f ≫ S.tower_subscheme_inclusion i = S.tower_subscheme_inclusion (i + 1) ≫ S.tower_map_nash_blowing_up_tower i := by
  have hle : S.tower_ideal_seq i ≤ (S.tower_ideal_seq (i + 1)).map (S.tower_map_nash_blowing_up_tower i) := by
    refine le_trans (Scheme.IdealSheafData.le_map_comap (S.tower_ideal_seq i) (S.tower_map_nash_blowing_up_tower i)) ?_
    exact Scheme.IdealSheafData.map_mono (S.tower_map_nash_blowing_up_tower i)
      (comap_le_transform (S.tower_map_nash_blowing_up_tower i) (S.center_ideal_data i) (S.tower_ideal_seq i))
  exact ⟨(S.tower_ideal_seq (i + 1)).subschemeMap (S.tower_ideal_seq i) (S.tower_map_nash_blowing_up_tower i) hle,
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ hle⟩

def subscheme_lift (i : ℕ) : S.tower_subscheme (i + 1) ⟶ S.tower_subscheme i := (S.subscheme_lift_exists i).choose

theorem subscheme_lift_commutes (i : ℕ) :
    S.subscheme_lift i ≫ S.tower_subscheme_inclusion i = S.tower_subscheme_inclusion (i + 1) ≫ S.tower_map_nash_blowing_up_tower i :=
  (S.subscheme_lift_exists i).choose_spec

def good_irreducible_components_nash_blowing_up_tower (i : ℕ) : Set (Set ↥(S.tower_subscheme i)) :=
  {C | C ∈ irreducibleComponents ↥(S.tower_subscheme i) ∧
    (S.tower_subscheme_inclusion i).base '' C ⊆ ((S.center_ideal_data i).support : Set ↥(S.step_three i))}

theorem good_irreducible_components_iff_nash_blowing_up_tower (i : ℕ) (C : Set ↥(S.tower_subscheme i)) :
    C ∈ S.good_irreducible_components_nash_blowing_up_tower i ↔
      C ∈ irreducibleComponents ↥(S.tower_subscheme i) ∧
        (S.tower_subscheme_inclusion i).base '' C ⊆ ((S.center_ideal_data i).support : Set ↥(S.step_three i)) := Iff.rfl

def union_of_family (i : ℕ) : Set ↥(S.tower_subscheme i) := ⋃₀ (S.good_irreducible_components_nash_blowing_up_tower i)

theorem union_of_family_eq (i : ℕ) : S.union_of_family i = ⋃₀ (S.good_irreducible_components_nash_blowing_up_tower i) := rfl

theorem union_is_closed (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i)] :
    IsClosed (S.union_of_family i) := by
  have hfin : (irreducibleComponents ↥(S.tower_subscheme i)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hsub : S.good_irreducible_components_nash_blowing_up_tower i ⊆ irreducibleComponents ↥(S.tower_subscheme i) := fun C hC =>
    ((S.good_irreducible_components_iff_nash_blowing_up_tower i C).mp hC).1
  have h_frobenius : (S.good_irreducible_components_nash_blowing_up_tower i).Finite := Set.Finite.subset hfin hsub
  show IsClosed (⋃₀ (S.good_irreducible_components_nash_blowing_up_tower i))
  rw [Set.sUnion_eq_biUnion]
  exact Set.Finite.isClosed_biUnion h_frobenius
    (fun C hC => isClosed_of_mem_irreducibleComponents C (hsub hC))

def closure_as_closed_set (i : ℕ) : TopologicalSpace.Closeds ↥(S.tower_subscheme i) :=
  ⟨closure (S.union_of_family i), isClosed_closure⟩

theorem closure_equals_union (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(S.tower_subscheme i)] :
    (S.closure_as_closed_set i : Set ↥(S.tower_subscheme i)) = S.union_of_family i := by
  show closure (S.union_of_family i) = S.union_of_family i
  exact (S.union_is_closed i).closure_eq

def vanishing_ideal_data (i : ℕ) : (S.tower_subscheme i).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (S.closure_as_closed_set i)

theorem vanishing_ideal_eq (i : ℕ) :
    S.vanishing_ideal_data i = Scheme.IdealSheafData.vanishingIdeal (S.closure_as_closed_set i) := rfl

abbrev vanishing_subscheme_nash_blowing_up_tower (i : ℕ) : Scheme.{u} := (S.vanishing_ideal_data i).subscheme

abbrev vanishing_subscheme_inclusion_nash_blowing_up_tower (i : ℕ) : S.vanishing_subscheme_nash_blowing_up_tower i ⟶ S.tower_subscheme i := (S.vanishing_ideal_data i).subschemeι

def complement_open_set (i : ℕ) : (S.tower_subscheme i).Opens := (S.closure_as_closed_set i).compl

theorem complement_open_eq (i : ℕ) :
    ((S.complement_open_set i : (S.tower_subscheme i).Opens) : Set ↥(S.tower_subscheme i)) =
      (S.closure_as_closed_set i : Set ↥(S.tower_subscheme i))ᶜ := rfl

def ideal_sheaf_comap (i : ℕ) : (S.tower_subscheme i).IdealSheafData :=
  (S.center_ideal_data i).comap (S.tower_subscheme_inclusion i)

theorem comap_ideal_sheaf_data_eq (i : ℕ) :
    S.ideal_sheaf_comap i = (S.center_ideal_data i).comap (S.tower_subscheme_inclusion i) := rfl

def kernel_ideal_sheaf (i : ℕ) : (S.tower_subscheme i).IdealSheafData :=
  Scheme.Hom.ker
    (((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subschemeι ≫ (S.complement_open_set i).ι)

theorem kernel_ideal_sheaf_eq (i : ℕ) :
    S.kernel_ideal_sheaf i =
      Scheme.Hom.ker
        (((S.ideal_sheaf_comap i).comap (S.complement_open_set i).ι).subschemeι ≫
          (S.complement_open_set i).ι) := rfl

def partial_sup_colimit (i : ℕ) : Scheme.{u} :=
  Nat.rec (motive := fun _ => Scheme.{u}) (⊥_ Scheme.{u})
    (fun j ih => ih ⨿ S.vanishing_subscheme_nash_blowing_up_tower j) i

@[simp] theorem cover_zero_is_empty : S.partial_sup_colimit 0 = ⊥_ Scheme.{u} := rfl

@[simp] theorem cover_succ_is_coproduct (i : ℕ) :
    S.partial_sup_colimit (i + 1) = (S.partial_sup_colimit i ⨿ S.vanishing_subscheme_nash_blowing_up_tower i) := rfl

abbrev tower_step (i : ℕ) : Scheme.{u} := S.tower_subscheme i ⨿ S.partial_sup_colimit i

def cover_map_nash_blowing_up_tower (i : ℕ) : S.tower_step (i + 1) ⟶ S.tower_step i :=
  coprod.desc (S.subscheme_lift i ≫ coprod.inl)
    (coprod.desc (coprod.inr : S.partial_sup_colimit i ⟶ S.tower_step i)
        (S.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ coprod.inl) :
      S.partial_sup_colimit i ⨿ S.vanishing_subscheme_nash_blowing_up_tower i ⟶ S.tower_step i)

theorem tower_map_inl_commutes (i : ℕ) :
    (coprod.inl : S.tower_subscheme (i + 1) ⟶ S.tower_step (i + 1)) ≫ S.cover_map_nash_blowing_up_tower i =
      S.subscheme_lift i ≫ (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i) := by
  exact coprod.inl_desc _ _

def ideal_sheaf_data_def (i : ℕ) : (S.tower_step i).IdealSheafData :=
  Scheme.Hom.ker
    ((S.kernel_ideal_sheaf i).subschemeι ≫ (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i))

theorem ideal_sheaf_data_unfold (i : ℕ) :
    S.ideal_sheaf_data_def i =
      Scheme.Hom.ker
        ((S.kernel_ideal_sheaf i).subschemeι ≫
          (coprod.inl : S.tower_subscheme i ⟶ S.tower_step i)) := rfl

private theorem coprod_bot_iso_extension {Z W : Scheme.{u}} (I : Z.IdealSheafData)
    (g : W ⟶ Z) (e0 : W ≅ I.subscheme) (he0 : e0.hom ≫ I.subschemeι = g) :
    ∃ e : (I.subscheme ⨿ (⊥_ Scheme.{u})) ≅ W,
      (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫ e.hom ≫ g =
        I.subschemeι := by
  refine ⟨(coprod.rightUnitor I.subscheme).trans e0.symm, ?_⟩
  have hunit : (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫
      (coprod.rightUnitor I.subscheme).hom = 𝟙 I.subscheme := coprod.inl_desc _ _
  have h1 : (coprod.inl : I.subscheme ⟶ I.subscheme ⨿ (⊥_ Scheme.{u})) ≫
      ((coprod.rightUnitor I.subscheme).trans e0.symm).hom = e0.inv := by
    rw [Iso.trans_hom, ← Category.assoc, hunit, Category.id_comp, Iso.symm_hom]
  rw [← Category.assoc, h1, ← he0, ← Category.assoc, e0.inv_hom_id, Category.id_comp]

private theorem closed_immersion_factors_through_kernel_ambient_embedding_tower {W V : Scheme.{u}} (f : W ⟶ V)
    [AlgebraicGeometry.IsClosedImmersion f] :
    ∃ e : W ≅ (Scheme.Hom.ker f).subscheme,
      e.hom ≫ (Scheme.Hom.ker f).subschemeι = f := by
  have closed_immersion_2 : AlgebraicGeometry.IsClosedImmersion (Scheme.Hom.ker f).subschemeι := inferInstance
  have hk : Scheme.Hom.ker (Scheme.Hom.ker f).subschemeι = Scheme.Hom.ker f :=
    Scheme.IdealSheafData.ker_subschemeι _
  have hα : AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker f).subschemeι f
      (le_of_eq hk) ≫ (Scheme.Hom.ker f).subschemeι = f :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hβ : AlgebraicGeometry.IsClosedImmersion.lift f (Scheme.Hom.ker f).subschemeι
      (le_of_eq hk.symm) ≫ f = (Scheme.Hom.ker f).subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have hm1 : CategoryTheory.Mono f := inferInstance
  have exponential_inverse_for_level_two : CategoryTheory.Mono (Scheme.Hom.ker f).subschemeι := inferInstance
  refine ⟨⟨AlgebraicGeometry.IsClosedImmersion.lift (Scheme.Hom.ker f).subschemeι f (le_of_eq hk),
      AlgebraicGeometry.IsClosedImmersion.lift f (Scheme.Hom.ker f).subschemeι (le_of_eq hk.symm),
      ?_, ?_⟩, hα⟩
  · rw [← cancel_mono f, Category.assoc, hβ, hα, Category.id_comp]
  · rw [← cancel_mono (Scheme.Hom.ker f).subschemeι, Category.assoc, hα, hβ, Category.id_comp]

theorem base_case_iso_exists :
    ∃ e : S.tower_step 0 ≅ Y,
      (coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0) ≫ e.hom ≫
          (S.emb ≫ S.chain_from_embedding.isoZero.inv) = S.tower_subscheme_inclusion 0 := by
  have := S.is_closed_immersion_5
  have hci : AlgebraicGeometry.IsClosedImmersion (S.emb ≫ S.chain_from_embedding.isoZero.inv) :=
    inferInstance
  obtain ⟨e0, he0⟩ := closed_immersion_factors_through_kernel_ambient_embedding_tower (S.emb ≫ S.chain_from_embedding.isoZero.inv)
  exact coprod_bot_iso_extension (Scheme.Hom.ker (S.emb ≫ S.chain_from_embedding.isoZero.inv))
    (S.emb ≫ S.chain_from_embedding.isoZero.inv) e0 he0

def base_case_iso_choice : S.tower_step 0 ≅ Y := S.base_case_iso_exists.choose

theorem base_case_commutes :
    (coprod.inl : S.tower_subscheme 0 ⟶ S.tower_step 0) ≫ S.base_case_iso_choice.hom ≫
        (S.emb ≫ S.chain_from_embedding.isoZero.inv) = S.tower_subscheme_inclusion 0 :=
  S.base_case_iso_exists.choose_spec

def tower_functor : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Functor.ofSequence (fun i => (S.cover_map_nash_blowing_up_tower i).op)).leftOp

theorem tower_functor_obj (i : ℕ) : S.tower_functor.obj (Opposite.op i) = S.tower_step i := rfl

theorem tower_functor_map (i : ℕ) :
    S.tower_functor.map (homOfLE (Nat.le_succ i)).op = S.cover_map_nash_blowing_up_tower i := by
  show ((Functor.ofSequence fun j => (S.cover_map_nash_blowing_up_tower j).op).map (homOfLE (Nat.le_succ i))).unop
      = S.cover_map_nash_blowing_up_tower i
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def tower_center_condition : Prop :=
  ∀ i, i < S.edge_length → normalized_blowup (S.tower_functor.map (homOfLE (Nat.le_succ i)).op) (S.ideal_sheaf_data_def i)

def mk_tower_structure (h : S.tower_center_condition) : blowup_sequence Y where
  length := S.edge_length
  is_scalar_tower_map := S.tower_functor
  isoZero := S.base_case_iso_choice
  center := S.ideal_sheaf_data_def
  blowup_map := h

@[simp] theorem tower_structure_length (h : S.tower_center_condition) : (S.mk_tower_structure h).length = S.edge_length := rfl

@[simp] theorem some_field_eq_base (h : S.tower_center_condition) : (S.mk_tower_structure h).is_scalar_tower_map = S.tower_functor := rfl

theorem iso_zero_eq_base (h : S.tower_center_condition) : (S.mk_tower_structure h).isoZero = S.base_case_iso_choice := rfl

@[simp] theorem center_eq_base (h : S.tower_center_condition) (i : ℕ) :
    (S.mk_tower_structure h).center i = S.ideal_sheaf_data_def i := rfl

def to_scheme_morphism (h : S.tower_center_condition) : blowup_sequence Y := (S.mk_tower_structure h).cover_refinement

end affine_embedding_data

def affine_embedding_data.construct_structure (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] :
    affine_embedding_data k Y indexed_family_pullback_along_sigma where
  polynomial_nonunit_divisor_exists := A
  dim := (h_next_component k Y indexed_family_pullback_along_sigma).choose
  emb := (h_next_component k Y indexed_family_pullback_along_sigma).choose_spec.choose
  is_closed_immersion_5 := (h_next_component k Y indexed_family_pullback_along_sigma).choose_spec.choose_spec.1
  gen_generic_preservation_2 := (h_next_component k Y indexed_family_pullback_along_sigma).choose_spec.choose_spec.2.1
  emb_comp := (h_next_component k Y indexed_family_pullback_along_sigma).choose_spec.choose_spec.2.2
  smooth_5 := aeval_homogeneous_scaling_span_integrality_transcendence k ((h_next_component k Y indexed_family_pullback_along_sigma).choose)
  tale_covering_5 := h_regular_embedding_2 k ((h_next_component k Y indexed_family_pullback_along_sigma).choose)

def universally_satisfies_condition (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y],
    (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).tower_center_condition

def extract_morphism_family (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (h : universally_satisfies_condition A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence) : smooth_invariant_family_universe.{u} := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _
  exact (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).to_scheme_morphism (h k Y indexed_family_pullback_along_sigma)

end ideal_sheaf_smooth_resolution

end
