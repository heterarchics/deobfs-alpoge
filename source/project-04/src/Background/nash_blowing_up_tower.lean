import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.filtration_nontrivial_index
import Background.ideal_sheaf_comap_support
import Background.affine_space_coordinates
import Background.smooth_invariant_properties
import Background.smooth_base_change_finite_type
import Background.ideal_sheaf_construction
import Background.affine_embedding_tower
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ideal_sheaf_smooth_resolution

structure nash_blowing_up_data (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] : Type (u + 1) where
  ambient_affine_space : Scheme.{u}
  ambient_structure_morphism : ambient_affine_space ⟶ Spec (CommRingCat.of k)
  ambient_affine : AlgebraicGeometry.IsAffine ambient_affine_space
  ambient_smooth : AlgebraicGeometry.Smooth ambient_structure_morphism
  ambient_locally_finite_type : AlgebraicGeometry.LocallyOfFiniteType ambient_structure_morphism
  h_quasi_compact_19 : AlgebraicGeometry.QuasiCompact ambient_structure_morphism
  emb : Y ⟶ ambient_affine_space
  is_closed_immersion_2 : AlgebraicGeometry.IsClosedImmersion emb
  emb_comp : emb ≫ ambient_structure_morphism = indexed_family_pullback_along_sigma
  chain_from_embedding : blowup_sequence ambient_affine_space

namespace nash_blowing_up_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]

instance nash_blowing_up_is_affine (T : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) :
    AlgebraicGeometry.IsAffine T.ambient_affine_space := T.ambient_affine

instance nash_blowing_up_smooth (T : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) :
    AlgebraicGeometry.Smooth T.ambient_structure_morphism := T.ambient_smooth

instance nash_blowing_up_locally_finite_type (T : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) :
    AlgebraicGeometry.LocallyOfFiniteType T.ambient_structure_morphism :=
  T.ambient_locally_finite_type

instance nash_blowing_up_quasi_compact (T : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) :
    AlgebraicGeometry.QuasiCompact T.ambient_structure_morphism := T.h_quasi_compact_19

instance smooth_closed_data_closed_immersion_instance (T : nash_blowing_up_data k Y indexed_family_pullback_along_sigma) :
    AlgebraicGeometry.IsClosedImmersion T.emb := T.is_closed_immersion_2

variable (T : nash_blowing_up_data k Y indexed_family_pullback_along_sigma)

abbrev edge_length : ℕ := T.chain_from_embedding.length

abbrev step_three (i : ℕ) : Scheme.{u} := T.chain_from_embedding.blowup_sequence_term i

abbrev tower_map_nash_blowing_up_tower (i : ℕ) : T.step_three (i + 1) ⟶ T.step_three i := T.chain_from_embedding.blowup_sequence_step i

abbrev center_ideal_data (i : ℕ) : (T.step_three i).IdealSheafData := T.chain_from_embedding.center i

def tower_ideal_seq (i : ℕ) : (T.step_three i).IdealSheafData :=
  Nat.rec (motive := fun j => (T.step_three j).IdealSheafData)
    (Scheme.Hom.ker (T.emb ≫ T.chain_from_embedding.isoZero.inv))
    (fun j ih => ideal_sheaf_data_ker_of_morphism (T.tower_map_nash_blowing_up_tower j) (T.center_ideal_data j) ih) i

@[simp] theorem tower_ideal_seq_zero :
    T.tower_ideal_seq 0 = Scheme.Hom.ker (T.emb ≫ T.chain_from_embedding.isoZero.inv) := rfl

@[simp] theorem tower_ideal_seq_succ (i : ℕ) :
    T.tower_ideal_seq (i + 1) =
      ideal_sheaf_data_ker_of_morphism (T.tower_map_nash_blowing_up_tower i) (T.center_ideal_data i) (T.tower_ideal_seq i) := rfl

abbrev tower_subscheme (i : ℕ) : Scheme.{u} := (T.tower_ideal_seq i).subscheme

abbrev tower_subscheme_inclusion (i : ℕ) : T.tower_subscheme i ⟶ T.step_three i := (T.tower_ideal_seq i).subschemeι

theorem ideal_comap_le_next (i : ℕ) :
    (T.tower_ideal_seq i).comap (T.tower_map_nash_blowing_up_tower i) ≤ T.tower_ideal_seq (i + 1) :=
  comap_le_transform _ _ _

theorem subscheme_lift_exists (i : ℕ) :
    ∃ f : T.tower_subscheme (i + 1) ⟶ T.tower_subscheme i,
      f ≫ T.tower_subscheme_inclusion i = T.tower_subscheme_inclusion (i + 1) ≫ T.tower_map_nash_blowing_up_tower i := by
  have hle : T.tower_ideal_seq i ≤ (T.tower_ideal_seq (i + 1)).map (T.tower_map_nash_blowing_up_tower i) :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (T.ideal_comap_le_next i)
  exact ⟨(T.tower_ideal_seq (i + 1)).subschemeMap (T.tower_ideal_seq i) (T.tower_map_nash_blowing_up_tower i) hle,
    Scheme.IdealSheafData.subschemeMap_subschemeι (T.tower_ideal_seq (i + 1)) (T.tower_ideal_seq i)
      (T.tower_map_nash_blowing_up_tower i) hle⟩

def subscheme_lift (i : ℕ) : T.tower_subscheme (i + 1) ⟶ T.tower_subscheme i := (T.subscheme_lift_exists i).choose

theorem subscheme_lift_commutes (i : ℕ) :
    T.subscheme_lift i ≫ T.tower_subscheme_inclusion i = T.tower_subscheme_inclusion (i + 1) ≫ T.tower_map_nash_blowing_up_tower i :=
  (T.subscheme_lift_exists i).choose_spec

def good_irreducible_components_nash_blowing_up_tower (i : ℕ) : Set (Set ↥(T.tower_subscheme i)) :=
  {C | C ∈ irreducibleComponents ↥(T.tower_subscheme i) ∧
    (T.tower_subscheme_inclusion i).base '' C ⊆ ((T.center_ideal_data i).support : Set ↥(T.step_three i))}

theorem good_irreducible_components_iff_nash_blowing_up_tower (i : ℕ) (C : Set ↥(T.tower_subscheme i)) :
    C ∈ T.good_irreducible_components_nash_blowing_up_tower i ↔
      C ∈ irreducibleComponents ↥(T.tower_subscheme i) ∧
        (T.tower_subscheme_inclusion i).base '' C ⊆ ((T.center_ideal_data i).support : Set ↥(T.step_three i)) := Iff.rfl

def union_of_family (i : ℕ) : Set ↥(T.tower_subscheme i) := ⋃₀ (T.good_irreducible_components_nash_blowing_up_tower i)

theorem union_of_family_eq (i : ℕ) : T.union_of_family i = ⋃₀ (T.good_irreducible_components_nash_blowing_up_tower i) := rfl

theorem union_is_closed (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(T.tower_subscheme i)] :
    IsClosed (T.union_of_family i) := by
  have destructured_hyp : (irreducibleComponents ↥(T.tower_subscheme i)).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hsub : T.good_irreducible_components_nash_blowing_up_tower i ⊆ irreducibleComponents ↥(T.tower_subscheme i) :=
    fun C hC => ((T.good_irreducible_components_iff_nash_blowing_up_tower i C).mp hC).1
  have hfin : (T.good_irreducible_components_nash_blowing_up_tower i).Finite := destructured_hyp.subset hsub
  rw [T.union_of_family_eq i, Set.sUnion_eq_biUnion]
  exact hfin.isClosed_biUnion fun C hC => isClosed_of_mem_irreducibleComponents _ (hsub hC)

def closure_as_closed_set (i : ℕ) : TopologicalSpace.Closeds ↥(T.tower_subscheme i) :=
  ⟨closure (T.union_of_family i), isClosed_closure⟩

theorem closure_equals_union (i : ℕ)
    [TopologicalSpace.NoetherianSpace ↥(T.tower_subscheme i)] :
    (T.closure_as_closed_set i : Set ↥(T.tower_subscheme i)) = T.union_of_family i := by
  show closure (T.union_of_family i) = T.union_of_family i
  exact (T.union_is_closed i).closure_eq

def vanishing_ideal_data (i : ℕ) : (T.tower_subscheme i).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal (T.closure_as_closed_set i)

theorem vanishing_ideal_eq (i : ℕ) :
    T.vanishing_ideal_data i = Scheme.IdealSheafData.vanishingIdeal (T.closure_as_closed_set i) := rfl

abbrev vanishing_subscheme_nash_blowing_up_tower (i : ℕ) : Scheme.{u} := (T.vanishing_ideal_data i).subscheme

abbrev vanishing_subscheme_inclusion_nash_blowing_up_tower (i : ℕ) : T.vanishing_subscheme_nash_blowing_up_tower i ⟶ T.tower_subscheme i := (T.vanishing_ideal_data i).subschemeι

def complement_open_set (i : ℕ) : (T.tower_subscheme i).Opens := (T.closure_as_closed_set i).compl

theorem complement_open_eq (i : ℕ) :
    ((T.complement_open_set i : (T.tower_subscheme i).Opens) : Set ↥(T.tower_subscheme i)) =
      (T.closure_as_closed_set i : Set ↥(T.tower_subscheme i))ᶜ := rfl

def ideal_sheaf_comap (i : ℕ) : (T.tower_subscheme i).IdealSheafData :=
  (T.center_ideal_data i).comap (T.tower_subscheme_inclusion i)

theorem comap_ideal_sheaf_data_eq (i : ℕ) :
    T.ideal_sheaf_comap i = (T.center_ideal_data i).comap (T.tower_subscheme_inclusion i) := rfl

def kernel_ideal_sheaf (i : ℕ) : (T.tower_subscheme i).IdealSheafData :=
  Scheme.Hom.ker
    (((T.ideal_sheaf_comap i).comap (T.complement_open_set i).ι).subschemeι ≫ (T.complement_open_set i).ι)

theorem kernel_ideal_sheaf_eq (i : ℕ) :
    T.kernel_ideal_sheaf i =
      Scheme.Hom.ker
        (((T.ideal_sheaf_comap i).comap (T.complement_open_set i).ι).subschemeι ≫
          (T.complement_open_set i).ι) := rfl

def partial_sup_colimit (i : ℕ) : Scheme.{u} :=
  Nat.rec (motive := fun _ => Scheme.{u}) (⊥_ Scheme.{u})
    (fun j ih => ih ⨿ T.vanishing_subscheme_nash_blowing_up_tower j) i

@[simp] theorem cover_zero_is_empty : T.partial_sup_colimit 0 = ⊥_ Scheme.{u} := rfl

@[simp] theorem cover_succ_is_coproduct (i : ℕ) :
    T.partial_sup_colimit (i + 1) = (T.partial_sup_colimit i ⨿ T.vanishing_subscheme_nash_blowing_up_tower i) := rfl

abbrev tower_step (i : ℕ) : Scheme.{u} := T.tower_subscheme i ⨿ T.partial_sup_colimit i

def cover_map_nash_blowing_up_tower (i : ℕ) : T.tower_step (i + 1) ⟶ T.tower_step i :=
  coprod.desc (T.subscheme_lift i ≫ coprod.inl)
    (coprod.desc (coprod.inr : T.partial_sup_colimit i ⟶ T.tower_step i)
        (T.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ coprod.inl) :
      T.partial_sup_colimit i ⨿ T.vanishing_subscheme_nash_blowing_up_tower i ⟶ T.tower_step i)

theorem tower_map_inl_commutes (i : ℕ) :
    (coprod.inl : T.tower_subscheme (i + 1) ⟶ T.tower_step (i + 1)) ≫ T.cover_map_nash_blowing_up_tower i =
      T.subscheme_lift i ≫ (coprod.inl : T.tower_subscheme i ⟶ T.tower_step i) := by
  exact coprod.inl_desc (T.subscheme_lift i ≫ (coprod.inl : T.tower_subscheme i ⟶ T.tower_step i))
    (coprod.desc (coprod.inr : T.partial_sup_colimit i ⟶ T.tower_step i)
      (T.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ (coprod.inl : T.tower_subscheme i ⟶ T.tower_step i)) :
      T.partial_sup_colimit i ⨿ T.vanishing_subscheme_nash_blowing_up_tower i ⟶ T.tower_step i)

theorem cover_map_right_inl_commutes (i : ℕ) :
    (coprod.inl : T.partial_sup_colimit i ⟶ T.partial_sup_colimit (i + 1)) ≫
        (coprod.inr : T.partial_sup_colimit (i + 1) ⟶ T.tower_step (i + 1)) ≫ T.cover_map_nash_blowing_up_tower i =
      (coprod.inr : T.partial_sup_colimit i ⟶ T.tower_step i) := by
  have h : (coprod.inr : T.partial_sup_colimit (i + 1) ⟶ T.tower_step (i + 1)) ≫ T.cover_map_nash_blowing_up_tower i =
      (coprod.desc (coprod.inr : T.partial_sup_colimit i ⟶ T.tower_step i)
          (T.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ (coprod.inl : T.tower_subscheme i ⟶ T.tower_step i)) :
        T.partial_sup_colimit i ⨿ T.vanishing_subscheme_nash_blowing_up_tower i ⟶ T.tower_step i) :=
    coprod.inr_desc _ _
  exact Eq.trans
    (congrArg
      (fun f : T.partial_sup_colimit (i + 1) ⟶ T.tower_step i =>
        (coprod.inl : T.partial_sup_colimit i ⟶ T.partial_sup_colimit (i + 1)) ≫ f) h)
    (coprod.inl_desc (coprod.inr : T.partial_sup_colimit i ⟶ T.tower_step i)
      (T.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ (coprod.inl : T.tower_subscheme i ⟶ T.tower_step i)))

theorem cover_map_right_inr_commutes (i : ℕ) :
    (coprod.inr : T.vanishing_subscheme_nash_blowing_up_tower i ⟶ T.partial_sup_colimit (i + 1)) ≫
        (coprod.inr : T.partial_sup_colimit (i + 1) ⟶ T.tower_step (i + 1)) ≫ T.cover_map_nash_blowing_up_tower i =
      T.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ (coprod.inl : T.tower_subscheme i ⟶ T.tower_step i) := by
  have h1 : (coprod.inr : T.partial_sup_colimit (i + 1) ⟶ T.tower_step (i + 1)) ≫ T.cover_map_nash_blowing_up_tower i =
      (coprod.desc (coprod.inr : T.partial_sup_colimit i ⟶ T.tower_step i)
          (T.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ (coprod.inl : T.tower_subscheme i ⟶ T.tower_step i)) :
        T.partial_sup_colimit i ⨿ T.vanishing_subscheme_nash_blowing_up_tower i ⟶ T.tower_step i) :=
    coprod.inr_desc _ _
  have h2 : (coprod.inr : T.vanishing_subscheme_nash_blowing_up_tower i ⟶ T.partial_sup_colimit i ⨿ T.vanishing_subscheme_nash_blowing_up_tower i) ≫
      (coprod.desc (coprod.inr : T.partial_sup_colimit i ⟶ T.tower_step i)
          (T.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ (coprod.inl : T.tower_subscheme i ⟶ T.tower_step i)) :
        T.partial_sup_colimit i ⨿ T.vanishing_subscheme_nash_blowing_up_tower i ⟶ T.tower_step i) =
      T.vanishing_subscheme_inclusion_nash_blowing_up_tower i ≫ (coprod.inl : T.tower_subscheme i ⟶ T.tower_step i) :=
    coprod.inr_desc _ _
  exact Eq.trans
    (congrArg
      (fun f : T.partial_sup_colimit (i + 1) ⟶ T.tower_step i =>
        (coprod.inr : T.vanishing_subscheme_nash_blowing_up_tower i ⟶ T.partial_sup_colimit (i + 1)) ≫ f) h1)
    h2

def ideal_sheaf_data_def (i : ℕ) : (T.tower_step i).IdealSheafData :=
  Scheme.Hom.ker
    ((T.kernel_ideal_sheaf i).subschemeι ≫ (coprod.inl : T.tower_subscheme i ⟶ T.tower_step i))

theorem ideal_sheaf_data_unfold (i : ℕ) :
    T.ideal_sheaf_data_def i =
      Scheme.Hom.ker
        ((T.kernel_ideal_sheaf i).subschemeι ≫
          (coprod.inl : T.tower_subscheme i ⟶ T.tower_step i)) := rfl

private theorem closed_immersion_factors_through_kernel_nash_blowing_up_tower {X Z : Scheme.{u}} (g : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion g] :
    ∃ u : (Scheme.Hom.ker g).subscheme ≅ Z, u.hom ≫ g = (Scheme.Hom.ker g).subschemeι :=
  ⟨(asIso g.toImage).symm, by
    rw [Iso.symm_hom, asIso_inv, IsIso.inv_comp_eq, Scheme.Hom.toImage_imageι]⟩

private theorem coproduct_with_initial_iso {A B Z : Scheme.{u}}
    (hB : IsInitial B) (u : A ≅ Z) :
    ∃ e : (A ⨿ B) ≅ Z, (coprod.inl : A ⟶ A ⨿ B) ≫ e.hom = u.hom := by
  refine ⟨⟨coprod.desc u.hom (hB.to Z), u.inv ≫ coprod.inl, ?_, ?_⟩, coprod.inl_desc _ _⟩
  · refine coprod.hom_ext ?_ ?_
    · calc (coprod.inl : A ⟶ A ⨿ B) ≫ (coprod.desc u.hom (hB.to Z) ≫ (u.inv ≫ coprod.inl))
          = ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc u.hom (hB.to Z)) ≫
              (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) := (Category.assoc _ _ _).symm
        _ = u.hom ≫ (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) :=
            congrArg (fun t => t ≫ (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B))) (coprod.inl_desc _ _)
        _ = (u.hom ≫ u.inv) ≫ (coprod.inl : A ⟶ A ⨿ B) := (Category.assoc _ _ _).symm
        _ = 𝟙 A ≫ (coprod.inl : A ⟶ A ⨿ B) :=
            congrArg (fun t => t ≫ (coprod.inl : A ⟶ A ⨿ B)) u.hom_inv_id
        _ = (coprod.inl : A ⟶ A ⨿ B) := Category.id_comp _
        _ = (coprod.inl : A ⟶ A ⨿ B) ≫ 𝟙 (A ⨿ B) := (Category.comp_id _).symm
    · exact hB.hom_ext _ _
  · calc (u.inv ≫ (coprod.inl : A ⟶ A ⨿ B)) ≫ coprod.desc u.hom (hB.to Z)
        = u.inv ≫ ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc u.hom (hB.to Z)) :=
          Category.assoc _ _ _
      _ = u.inv ≫ u.hom := congrArg (fun t => u.inv ≫ t) (coprod.inl_desc _ _)
      _ = 𝟙 Z := u.inv_hom_id

theorem base_case_iso_exists :
    ∃ e : T.tower_step 0 ≅ Y,
      (coprod.inl : T.tower_subscheme 0 ⟶ T.tower_step 0) ≫ e.hom ≫
          (T.emb ≫ T.chain_from_embedding.isoZero.inv) = T.tower_subscheme_inclusion 0 := by
  have : AlgebraicGeometry.IsClosedImmersion (T.emb ≫ T.chain_from_embedding.isoZero.inv) := inferInstance
  obtain ⟨u, hu⟩ := closed_immersion_factors_through_kernel_nash_blowing_up_tower
    (T.emb ≫ T.chain_from_embedding.isoZero.inv)
  have hB : IsInitial (T.partial_sup_colimit 0) := initialIsInitial
  obtain ⟨e, he⟩ :=
    coproduct_with_initial_iso (A := T.tower_subscheme 0) (B := T.partial_sup_colimit 0) (Z := Y) hB u
  refine ⟨e, ?_⟩
  refine Eq.trans ?_ hu
  refine Eq.trans (Category.assoc _ _ _).symm ?_
  exact congrArg (fun t => t ≫ (T.emb ≫ T.chain_from_embedding.isoZero.inv)) he

def base_case_iso_choice : T.tower_step 0 ≅ Y := T.base_case_iso_exists.choose

theorem base_case_commutes :
    (coprod.inl : T.tower_subscheme 0 ⟶ T.tower_step 0) ≫ T.base_case_iso_choice.hom ≫
        (T.emb ≫ T.chain_from_embedding.isoZero.inv) = T.tower_subscheme_inclusion 0 :=
  T.base_case_iso_exists.choose_spec

def tower_functor : ℕᵒᵖ ⥤ Scheme.{u} :=
  (Functor.ofSequence (fun i => (T.cover_map_nash_blowing_up_tower i).op)).leftOp

theorem tower_functor_obj (i : ℕ) : T.tower_functor.obj (Opposite.op i) = T.tower_step i := rfl

theorem tower_functor_map (i : ℕ) :
    T.tower_functor.map (homOfLE (Nat.le_succ i)).op = T.cover_map_nash_blowing_up_tower i := by
  show ((Functor.ofSequence (fun j => (T.cover_map_nash_blowing_up_tower j).op)).map
      (homOfLE (Nat.le_succ i))).unop = T.cover_map_nash_blowing_up_tower i
  rw [Functor.ofSequence_map_homOfLE_succ]
  rfl

def tower_center_condition : Prop :=
  ∀ i, i < T.edge_length → normalized_blowup (T.tower_functor.map (homOfLE (Nat.le_succ i)).op) (T.ideal_sheaf_data_def i)

def mk_tower_structure (h : T.tower_center_condition) : blowup_sequence Y where
  length := T.edge_length
  is_scalar_tower_map := T.tower_functor
  isoZero := T.base_case_iso_choice
  center := T.ideal_sheaf_data_def
  blowup_map := h

@[simp] theorem tower_structure_length (h : T.tower_center_condition) : (T.mk_tower_structure h).length = T.edge_length := rfl

@[simp] theorem some_field_eq_base (h : T.tower_center_condition) : (T.mk_tower_structure h).is_scalar_tower_map = T.tower_functor := rfl

theorem iso_zero_eq_base (h : T.tower_center_condition) : (T.mk_tower_structure h).isoZero = T.base_case_iso_choice := rfl

@[simp] theorem center_eq_base (h : T.tower_center_condition) (i : ℕ) :
    (T.mk_tower_structure h).center i = T.ideal_sheaf_data_def i := rfl

def to_scheme_morphism (h : T.tower_center_condition) : blowup_sequence Y := (T.mk_tower_structure h).cover_refinement

end nash_blowing_up_data

private theorem finite_type_affine_space (k : Type u) [Field k] (n : ℕ) :
    AlgebraicGeometry.LocallyOfFiniteType (affine_space_projection k (ULift.{u} (Fin n))) := by
  unfold affine_space_projection
  infer_instance

private theorem quasi_compact_affine_space (k : Type u) [Field k] (n : ℕ) :
    AlgebraicGeometry.QuasiCompact (affine_space_projection k (ULift.{u} (Fin n))) := by
  unfold affine_space_projection
  infer_instance

namespace affine_embedding_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]

def extend_data_with_ambient (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) : nash_blowing_up_data k Y indexed_family_pullback_along_sigma where
  ambient_affine_space := S.ambient_affine_space
  ambient_structure_morphism := S.ambient_structure_morphism
  ambient_affine := inferInstance
  ambient_smooth := S.smooth_5
  ambient_locally_finite_type := finite_type_affine_space k S.dim
  h_quasi_compact_19 := quasi_compact_affine_space k S.dim
  emb := S.emb
  is_closed_immersion_2 := S.is_closed_immersion_5
  emb_comp := S.emb_comp
  chain_from_embedding := S.chain_from_embedding

theorem convert_dim_preserved (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) :
    S.extend_data_with_ambient.ambient_affine_space = S.ambient_affine_space := rfl

theorem convert_emb_preserved (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) :
    S.extend_data_with_ambient.emb = S.emb := rfl

theorem convert_field_preserved (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) :
    S.extend_data_with_ambient.chain_from_embedding = S.chain_from_embedding := rfl

theorem convert_preserved_ambient_embedding_tower_2 (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) (i : ℕ) :
    S.extend_data_with_ambient.step_three i = S.step_three i := rfl

theorem convert_preserved_ambient_embedding_tower_3 (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) (i : ℕ) :
    S.extend_data_with_ambient.tower_ideal_seq i = S.tower_ideal_seq i := rfl

theorem subobject_property_equiv (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) :
    S.extend_data_with_ambient.tower_center_condition ↔ S.tower_center_condition := Iff.rfl

theorem morphism_preserved_under_equiv (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) (h : S.tower_center_condition) :
    S.extend_data_with_ambient.mk_tower_structure ((subobject_property_equiv S).mpr h) = S.mk_tower_structure h := rfl

theorem second_morphism_preserved_under_equiv (S : affine_embedding_data k Y indexed_family_pullback_along_sigma) (h : S.tower_center_condition) :
    S.extend_data_with_ambient.to_scheme_morphism ((subobject_property_equiv S).mpr h) = S.to_scheme_morphism h := by
  show (S.extend_data_with_ambient.mk_tower_structure ((subobject_property_equiv S).mpr h)).cover_refinement
      = (S.mk_tower_structure h).cover_refinement
  exact congrArg blowup_sequence.cover_refinement (morphism_preserved_under_equiv S h)

end affine_embedding_data

namespace smooth_closed_immersion_data

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]

def extend_data_with_ambient (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u}) : nash_blowing_up_data k Y indexed_family_pullback_along_sigma where
  ambient_affine_space := D.ambient_affine_space
  ambient_structure_morphism := D.ambient_structure_morphism
  ambient_affine := D.ambient_affine
  ambient_smooth := D.ambient_smooth
  ambient_locally_finite_type := D.ambient_locally_finite_type
  h_quasi_compact_19 := D.h_quasi_compact_19
  emb := D.emb
  is_closed_immersion_2 := D.is_closed_immersion_2
  emb_comp := D.comp_eq
  chain_from_embedding :=
    (A k D.ambient_affine_space D.ambient_structure_morphism (Scheme.Hom.ker D.emb) D.gen_preservation
      ([] : List D.ambient_affine_space.IdealSheafData) D.tale_covering_cond).toblowup_sequence

theorem convert_dim_preserved (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u}) :
    (D.extend_data_with_ambient A).ambient_affine_space = D.ambient_affine_space := rfl

theorem convert_emb_preserved (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u}) :
    (D.extend_data_with_ambient A).emb = D.emb := rfl

theorem convert_field_preserved (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) (A : smooth_ideal_sheaf_data_family.{u}) :
    (D.extend_data_with_ambient A).chain_from_embedding =
      (A k D.ambient_affine_space D.ambient_structure_morphism (Scheme.Hom.ker D.emb) D.gen_preservation
        ([] : List D.ambient_affine_space.IdealSheafData) D.tale_covering_cond).toblowup_sequence := rfl

end smooth_closed_immersion_data

def property_holds_for_all_data (A : smooth_ideal_sheaf_data_family.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma),
    (D.extend_data_with_ambient A).tower_center_condition

def extract_morphism_from_property (A : smooth_ideal_sheaf_data_family.{u}) (h : property_holds_for_all_data A) : resolution_algorithm_type.{u} := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _ D
  exact (D.extend_data_with_ambient A).to_scheme_morphism (h k Y indexed_family_pullback_along_sigma D)

theorem extracted_morphism_computation (A : smooth_ideal_sheaf_data_family.{u}) (h : property_holds_for_all_data A)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma) :
    extract_morphism_from_property A h k Y indexed_family_pullback_along_sigma D = (D.extend_data_with_ambient A).to_scheme_morphism (h k Y indexed_family_pullback_along_sigma D) := rfl

def construct_data_from_choices (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] :
    smooth_closed_immersion_data k Y indexed_family_pullback_along_sigma where
  ambient_affine_space := affine_space k (ULift.{u} (Fin (h_next_component k Y indexed_family_pullback_along_sigma).choose))
  ambient_structure_morphism := affine_space_projection k (ULift.{u} (Fin (h_next_component k Y indexed_family_pullback_along_sigma).choose))
  emb := (h_next_component k Y indexed_family_pullback_along_sigma).choose_spec.choose
  ambient_affine := inferInstance
  ambient_smooth := aeval_homogeneous_scaling_span_integrality_transcendence k ((h_next_component k Y indexed_family_pullback_along_sigma).choose)
  ambient_locally_finite_type :=
    finite_type_affine_space k ((h_next_component k Y indexed_family_pullback_along_sigma).choose)
  h_quasi_compact_19 :=
    quasi_compact_affine_space k ((h_next_component k Y indexed_family_pullback_along_sigma).choose)
  is_closed_immersion_2 := (h_next_component k Y indexed_family_pullback_along_sigma).choose_spec.choose_spec.1
  gen_preservation := (h_next_component k Y indexed_family_pullback_along_sigma).choose_spec.choose_spec.2.1
  comp_eq := (h_next_component k Y indexed_family_pullback_along_sigma).choose_spec.choose_spec.2.2
  tale_covering_cond := h_regular_embedding_2 k ((h_next_component k Y indexed_family_pullback_along_sigma).choose)

theorem constructed_data_extension_agrees (A : smooth_ideal_sheaf_data_family.{u}) (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) [AlgebraicGeometry.IsAffine Y]
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma] :
    (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).extend_data_with_ambient A =
      (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).extend_data_with_ambient := rfl

def wrap_construction_as_family (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) :
    divisor_data_constructor_type.{u} := by
  intro k _ _ Y indexed_family_pullback_along_sigma _ _ _ _
  exact construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma

theorem family_unfolds_to_construction (h_next_component : affine_closed_immersion_into_affine_line.{u})
    (h_regular_embedding_2 : affine_space_smooth_property.{u}) (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    wrap_construction_as_family h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma = construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma := rfl

theorem extracted_morphism_equals_canonical (A : smooth_ideal_sheaf_data_family.{u}) (h : property_holds_for_all_data A)
    (h_next_component : affine_closed_immersion_into_affine_line.{u}) (h_regular_embedding_2 : affine_space_smooth_property.{u})
    (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (hw : universally_satisfies_condition A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (indexed_family_pullback_along_sigma : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType indexed_family_pullback_along_sigma]
    [AlgebraicGeometry.QuasiCompact indexed_family_pullback_along_sigma] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] :
    extract_morphism_from_property A h k Y indexed_family_pullback_along_sigma (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma) =
      extract_morphism_family A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence hw k Y indexed_family_pullback_along_sigma := by
  have hT := constructed_data_extension_agrees A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma
  have key : ∀ (T₁ T₂ : nash_blowing_up_data k Y indexed_family_pullback_along_sigma), T₁ = T₂ →
      ∀ (h₁ : T₁.tower_center_condition) (h₂ : T₂.tower_center_condition),
        T₁.to_scheme_morphism h₁ = T₂.to_scheme_morphism h₂ := by
    rintro T₁ T₂ rfl h₁ h₂
    rfl
  calc extract_morphism_from_property A h k Y indexed_family_pullback_along_sigma (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma)
      = ((construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).extend_data_with_ambient A).to_scheme_morphism
          (h k Y indexed_family_pullback_along_sigma (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma)) :=
        extracted_morphism_computation A h k Y indexed_family_pullback_along_sigma (construct_data_from_choices h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma)
    _ = ((affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).extend_data_with_ambient).to_scheme_morphism
          ((affine_embedding_data.subobject_property_equiv
            (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma)).mpr (hw k Y indexed_family_pullback_along_sigma)) :=
        key _ _ hT _ _
    _ = (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma).to_scheme_morphism (hw k Y indexed_family_pullback_along_sigma) :=
        affine_embedding_data.second_morphism_preserved_under_equiv (affine_embedding_data.construct_structure A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence k Y indexed_family_pullback_along_sigma)
          (hw k Y indexed_family_pullback_along_sigma)
    _ = extract_morphism_family A h_next_component h_regular_embedding_2 aeval_homogeneous_scaling_span_integrality_transcendence hw k Y indexed_family_pullback_along_sigma := rfl

end ideal_sheaf_smooth_resolution

end
