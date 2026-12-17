import Mathlib
import Background.ideal_sheaf_lifting
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.scheme_iso_restriction
import Background.ideal_sheaf_conditions_2
import Background.iso_comap_blowup
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace comap_subscheme_iso

abbrev iso_preimage_open {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) : X.Opens :=
  (Opens.map e.hom.base).obj U

private theorem ker_subscheme_le_comap_ker {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    Scheme.Hom.ker I.subschemeι
      ≤ Scheme.Hom.ker ((I.comap f.hom).subschemeι ≫ f.hom) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.ker_subschemeι]
  exact Scheme.IdealSheafData.le_map_comap I f.hom

private theorem ker_comap_subscheme_le_ker_inv {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    Scheme.Hom.ker (I.comap f.hom).subschemeι
      ≤ Scheme.Hom.ker (I.subschemeι ≫ f.inv) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.ker_subschemeι]
  have h : (I.comap f.hom).comap f.inv = I := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  have h2 := Scheme.IdealSheafData.le_map_comap (I.comap f.hom) f.inv
  rw [h] at h2
  exact h2

private theorem exists_iso_of_comap_subscheme {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    ∃ g : (I.comap f.hom).subscheme ≅ I.subscheme,
      g.hom ≫ I.subschemeι = (I.comap f.hom).subschemeι ≫ f.hom := by
  have hc := IsClosedImmersion.lift_fac I.subschemeι
    ((I.comap f.hom).subschemeι ≫ f.hom) (ker_subscheme_le_comap_ker f I)
  have hd := IsClosedImmersion.lift_fac (I.comap f.hom).subschemeι
    (I.subschemeι ≫ f.inv) (ker_comap_subscheme_le_ker_inv f I)
  set c := IsClosedImmersion.lift I.subschemeι ((I.comap f.hom).subschemeι ≫ f.hom)
    (ker_subscheme_le_comap_ker f I)
  set d := IsClosedImmersion.lift (I.comap f.hom).subschemeι (I.subschemeι ≫ f.inv)
    (ker_comap_subscheme_le_ker_inv f I)
  refine ⟨⟨c, d, ?_, ?_⟩, hc⟩
  · rw [← cancel_mono (I.comap f.hom).subschemeι, Category.assoc, hd, ← Category.assoc, hc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono I.subschemeι, Category.assoc, hc, ← Category.assoc, hd,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

def comap_subscheme_iso_2 {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap f.hom).subscheme ≅ I.subscheme :=
  (exists_iso_of_comap_subscheme f I).choose

@[reassoc]
theorem comap_subscheme_nat_iso {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData) :
    (comap_subscheme_iso_2 f I).hom ≫ I.subschemeι = (I.comap f.hom).subschemeι ≫ f.hom :=
  (exists_iso_of_comap_subscheme f I).choose_spec

@[reassoc]
theorem open_comap_nat_iso {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (iso_preimage_open e U).ι ≫ e.hom = (scheme_iso_open_iso e U).hom ≫ U.ι := by
  rw [scheme_iso_open_iso_hom_eq, Scheme.Hom.resLE_comp_ι]

@[reassoc]
theorem subscheme_open_compatibility_iso {W W' : Scheme.{u}} (e : W' ≅ W) (U : W.Opens)
    (H : U.toScheme.IdealSheafData) :
    (H.comap (scheme_iso_open_iso e U).hom).subschemeι ≫ (iso_preimage_open e U).ι ≫ e.hom
      = (comap_subscheme_iso_2 (scheme_iso_open_iso e U) H).hom ≫ H.subschemeι ≫ U.ι := by
  rw [open_comap_nat_iso, ← Category.assoc, ← comap_subscheme_nat_iso, Category.assoc]

private theorem comap_support_eq_preimage_comap_subscheme_iso {X Y : Scheme.{u}} (g : X ≅ Y) (J : Y.IdealSheafData) :
    ((J.comap g.hom).support : Set ↥X) = ⇑g.hom.base ⁻¹' (J.support : Set ↥Y) := by
  have h := nth_level_comap_preimage g J 1
  rw [ideal_sheaf_vanishing_one_eq_support, ideal_sheaf_vanishing_one_eq_support] at h
  exact h

private theorem comap_support_monotone {X Y : Scheme.{u}} (g : X ≅ Y)
    {A B : Y.IdealSheafData} (h : (A.support : Set ↥Y) ⊆ (B.support : Set ↥Y)) :
    ((A.comap g.hom).support : Set ↥X) ⊆ ((B.comap g.hom).support : Set ↥X) := by
  rw [comap_support_eq_preimage_comap_subscheme_iso, comap_support_eq_preimage_comap_subscheme_iso]
  exact Set.preimage_mono h

private theorem base_preimage_compose {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (S : Set ↥Z) :
    ⇑(f ≫ g).base ⁻¹' S = ⇑f.base ⁻¹' (⇑g.base ⁻¹' S) := by
  ext x
  simp

private theorem irreducible_component_open_embedding {α β : Type u} [TopologicalSpace α]
    [TopologicalSpace β] (h : α ≃ₜ β) {T : Set α} (hT : T ∈ irreducibleComponents α) :
    ⇑h '' T ∈ irreducibleComponents β := by
  have h_zero_locus_prop : IsIrreducible (⇑h '' T) := hT.1.image _ h.continuous.continuousOn
  refine ⟨h_zero_locus_prop, ?_⟩
  intro S hS hsub
  have h2 : ⇑h.symm '' S = ⇑h ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa using hz
    · intro hy
      exact ⟨h y, hy, by simp⟩
  have hpre : IsIrreducible (⇑h ⁻¹' S) := by
    rw [← h2]
    exact hS.image _ h.symm.continuous.continuousOn
  have sub_mem_span : T ⊆ ⇑h ⁻¹' S := fun y hy => hsub ⟨y, hy, rfl⟩
  have h3 : ⇑h ⁻¹' S ⊆ T := hT.2 hpre sub_mem_span
  intro y hy
  refine ⟨h.symm y, h3 ?_, by simp⟩
  simpa using hy

private theorem comap_open_compatibility_iso {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) :
    (A.comap e.hom).comap (iso_preimage_open e V).ι = (A.comap V.ι).comap (scheme_iso_open_iso e V).hom := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, open_comap_nat_iso]

private theorem comap_subscheme_compatibility_iso {X Y : Scheme.{u}} (r : X ≅ Y) (B : Y.IdealSheafData)
    (A : Y.IdealSheafData) :
    (A.comap r.hom).comap (B.comap r.hom).subschemeι
      = (A.comap B.subschemeι).comap (comap_subscheme_iso_2 r B).hom := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
    comap_subscheme_nat_iso]

private theorem comap_support_subset_iso {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) (B : V.toScheme.IdealSheafData)
    (h : ((A.comap V.ι).support : Set ↥V.toScheme) ⊆ (B.support : Set ↥V.toScheme)) :
    (((A.comap e.hom).comap (iso_preimage_open e V).ι).support :
        Set ↥(iso_preimage_open e V).toScheme)
      ⊆ ((B.comap (scheme_iso_open_iso e V).hom).support : Set ↥(iso_preimage_open e V).toScheme) := by
  rw [comap_open_compatibility_iso]
  exact comap_support_monotone (scheme_iso_open_iso e V) h

private theorem comap_isopen_preserved_iso {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (A : Y.IdealSheafData) (B : V.toScheme.IdealSheafData)
    (h : IsOpen (⇑B.subschemeι.base ⁻¹' ((A.comap V.ι).support : Set ↥V.toScheme))) :
    IsOpen (⇑(B.comap (scheme_iso_open_iso e V).hom).subschemeι.base ⁻¹'
      (((A.comap e.hom).comap (iso_preimage_open e V).ι).support :
        Set ↥(iso_preimage_open e V).toScheme)) := by
  rw [comap_open_compatibility_iso, comap_support_eq_preimage_comap_subscheme_iso (scheme_iso_open_iso e V) (A.comap V.ι), ← base_preimage_compose,
    ← comap_subscheme_nat_iso, base_preimage_compose]
  exact h.preimage (comap_subscheme_iso_2 (scheme_iso_open_iso e V) B).hom.continuous

private theorem base_preimage_compatibility_iso {X Y : Scheme.{u}} (e : X ≅ Y) (V : Y.Opens)
    (B : V.toScheme.IdealSheafData) (Mem : Set ↥Y) :
    ⇑((B.comap (scheme_iso_open_iso e V).hom).subschemeι ≫ (iso_preimage_open e V).ι).base ⁻¹'
        (⇑e.hom.base ⁻¹' Mem)
      = ⇑(comap_subscheme_iso_2 (scheme_iso_open_iso e V) B).hom.base ⁻¹'
        (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem) := by
  rw [← base_preimage_compose, ← base_preimage_compose, Category.assoc, subscheme_open_compatibility_iso]

private theorem option_map_none_iff_none {X Y : Scheme.{u}} (g : X ≅ Y)
    {o : Option Y.IdealSheafData} (h : o.map (fun J => J.comap g.hom) = Option.none) :
    o = Option.none := by
  cases o with
  | none => rfl
  | some a => simp at h

private theorem option_map_some_exists {X Y : Scheme.{u}} (g : X ≅ Y)
    {o : Option Y.IdealSheafData} {b : X.IdealSheafData}
    (h : o.map (fun J => J.comap g.hom) = Option.some b) :
    ∃ a, o = Option.some a ∧ a.comap g.hom = b := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl, by simpa using h⟩

private theorem local_comap_transfer_iso {W W' : Scheme.{u}} (e : W' ≅ W) (N : W.IdealSheafData)
    (Mem : Set ↥W) (V : W.Opens) (B : V.toScheme.IdealSheafData)
    (geometric_sum_divisibility : B.subscheme.IdealSheafData)
    (h : ∀ x : ↥B.subscheme, (B.subschemeι ≫ V.ι).base x ∉ Mem →
      ∃ O : B.subscheme.Opens, x ∈ O ∧
        geometric_sum_divisibility.comap O.ι = ((N.comap V.ι).comap B.subschemeι).comap O.ι)
    (x : ↥(B.comap (scheme_iso_open_iso e V).hom).subscheme)
    (hx : ((B.comap (scheme_iso_open_iso e V).hom).subschemeι ≫ (iso_preimage_open e V).ι).base x
      ∉ ⇑e.hom.base ⁻¹' Mem) :
    ∃ O : (B.comap (scheme_iso_open_iso e V).hom).subscheme.Opens, x ∈ O ∧
      (geometric_sum_divisibility.comap (comap_subscheme_iso_2 (scheme_iso_open_iso e V) B).hom).comap O.ι =
        (((N.comap e.hom).comap (iso_preimage_open e V).ι).comap
          (B.comap (scheme_iso_open_iso e V).hom).subschemeι).comap O.ι := by
  have hx' : (B.subschemeι ≫ V.ι).base
      ((comap_subscheme_iso_2 (scheme_iso_open_iso e V) B).hom.base x) ∉ Mem := by
    intro hmem
    apply hx
    have pair_in_set : x ∈ ⇑(comap_subscheme_iso_2 (scheme_iso_open_iso e V) B).hom.base ⁻¹'
        (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem) := hmem
    rw [← base_preimage_compatibility_iso e V B Mem] at pair_in_set
    exact pair_in_set
  obtain ⟨O, h_x_ne_zero, hO⟩ := h ((comap_subscheme_iso_2 (scheme_iso_open_iso e V) B).hom.base x) hx'
  refine ⟨iso_preimage_open (comap_subscheme_iso_2 (scheme_iso_open_iso e V) B) O, h_x_ne_zero, ?_⟩
  rw [comap_open_compatibility_iso, comap_open_compatibility_iso, comap_subscheme_compatibility_iso, comap_open_compatibility_iso, hO]

private theorem inductive_step_transfer_iso {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (e : W' ≅ W) (Z : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (V : W.Opens) (B : V.toScheme.IdealSheafData)
    (geometric_sum_divisibility : B.subscheme.IdealSheafData)
    (h : ∀ (T : Scheme.{u}) (f : T ≅ B.subscheme),
      ideal_sheaf_relation T (f.hom ≫ B.subschemeι ≫ V.ι ≫ p) (geometric_sum_divisibility.comap f.hom) μ
        (⇑f.hom.base ⁻¹' (⇑(B.subschemeι ≫ V.ι).base ⁻¹' Mem))
        (((Z.comap V.ι).comap B.subschemeι).comap f.hom)) :
    ideal_sheaf_relation (B.comap (scheme_iso_open_iso e V).hom).subscheme
      ((B.comap (scheme_iso_open_iso e V).hom).subschemeι ≫ (iso_preimage_open e V).ι ≫ e.hom ≫ p)
      (geometric_sum_divisibility.comap (comap_subscheme_iso_2 (scheme_iso_open_iso e V) B).hom) μ
      (⇑((B.comap (scheme_iso_open_iso e V).hom).subschemeι ≫ (iso_preimage_open e V).ι).base ⁻¹'
        (⇑e.hom.base ⁻¹' Mem))
      (((Z.comap e.hom).comap (iso_preimage_open e V).ι).comap
        (B.comap (scheme_iso_open_iso e V).hom).subschemeι) := by
  have ht := h (B.comap (scheme_iso_open_iso e V).hom).subscheme (comap_subscheme_iso_2 (scheme_iso_open_iso e V) B)
  rw [← subscheme_open_compatibility_iso_assoc, ← base_preimage_compatibility_iso, ← comap_subscheme_compatibility_iso,
    ← comap_open_compatibility_iso] at ht
  exact ht

theorem ideal_sheaf_data_invariant_under_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (D : Y.IdealSheafData)
    (h : ideal_sheaf_smooth_over_field q D) : ideal_sheaf_smooth_over_field (e.hom ≫ q) (D.comap e.hom) := by
  rw [ideal_sheaf_smooth_over_field_iff] at h ⊢
  exact ⟨h.1.preserved_under_iso_comap e, smooth_preserved_under_iso q e D h.2⟩

theorem ideal_sheaf_data_invariant_under_iso_open {k : Type u} [Field k] {W W' : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (e : W' ≅ W) (U : W.Opens)
    (H : U.toScheme.IdealSheafData) (h : ideal_sheaf_smooth_over_field (U.ι ≫ p) H) :
    ideal_sheaf_smooth_over_field ((iso_preimage_open e U).ι ≫ e.hom ≫ p) (H.comap (scheme_iso_open_iso e U).hom) := by
  have h' := ideal_sheaf_data_invariant_under_iso (U.ι ≫ p) (scheme_iso_open_iso e U) H h
  rwa [← Category.assoc, ← open_comap_nat_iso, Category.assoc] at h'

theorem property_invariant_under_iso_comap {X Y : Scheme.{u}} (f : X ≅ Y) (I : Y.IdealSheafData)
    (h : gen_generic_preservation I) : gen_generic_preservation (I.comap f.hom) := by
  rw [ideal_sheaf_avoids_irreducible_components_iff] at h ⊢
  intro T hT hsub
  refine h (⇑f.hom.base '' T) ?_ ?_
  · exact irreducible_component_open_embedding (Scheme.homeoOfIso f) hT
  · rintro y ⟨x, hx, rfl⟩
    have hx' : x ∈ ((I.comap f.hom).support : Set ↥X) := hsub hx
    rw [comap_support_eq_preimage_comap_subscheme_iso f I] at hx'
    exact hx'

end comap_subscheme_iso

theorem inductive_hypothesis_main_statement : inductive_hypothesis_statement_ideal_sheaf_smooth_resolution.{u} := by
  intro k inst W p N μ Mem Z U hU H hH nat_le_mul_height h_restricted_prod J h_j_eq_none h_ideal_sheaf_7 ideal_sheaf_data_3 ideal_sheaf_support h_extra_3 W' e
  have hsupp : ∀ z' : ↥W', z' ∈ (Z.comap e.hom).support → e.hom.base z' ∈ Z.support := by
    intro z' hz'
    have h1 : z' ∈ ((Z.comap e.hom).support : Set ↥W') := hz'
    rw [comap_subscheme_iso.comap_support_eq_preimage_comap_subscheme_iso e Z] at h1
    exact h1
  refine ideal_sheaf_relation_aux.find_preimage_divisor
    (fun z' hz' => comap_subscheme_iso.iso_preimage_open e (U (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => hU (e.hom.base z') (hsupp z' hz'))
    (fun z' hz' => (H (e.hom.base z') (hsupp z' hz')).comap
      (scheme_iso_open_iso e (U (e.hom.base z') (hsupp z' hz'))).hom)
    (fun z' hz' => comap_subscheme_iso.ideal_sheaf_data_invariant_under_iso_open p e
      (U (e.hom.base z') (hsupp z' hz')) (H (e.hom.base z') (hsupp z' hz'))
      (hH (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => comap_subscheme_iso.comap_support_subset_iso e
      (U (e.hom.base z') (hsupp z' hz')) N (H (e.hom.base z') (hsupp z' hz'))
      (nat_le_mul_height (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => comap_subscheme_iso.comap_support_subset_iso e
      (U (e.hom.base z') (hsupp z' hz')) Z (H (e.hom.base z') (hsupp z' hz'))
      (h_restricted_prod (e.hom.base z') (hsupp z' hz')))
    (fun z' hz' => (J (e.hom.base z') (hsupp z' hz')).map
      (fun geometric_sum_divisibility => geometric_sum_divisibility.comap (comap_subscheme_iso.comap_subscheme_iso_2
        (scheme_iso_open_iso e (U (e.hom.base z') (hsupp z' hz')))
        (H (e.hom.base z') (hsupp z' hz'))).hom))
    ?_ ?_ ?_ ?_
  · intro z' hz' hnone
    refine comap_subscheme_iso.comap_isopen_preserved_iso e (U (e.hom.base z') (hsupp z' hz')) Z
      (H (e.hom.base z') (hsupp z' hz'))
      (h_j_eq_none (e.hom.base z') (hsupp z' hz') ?_)
    exact comap_subscheme_iso.option_map_none_iff_none _ hnone
  · intro z' hz' h_extra_cond heq
    obtain ⟨geometric_sum_divisibility, j_eq_inv_mul, rfl⟩ := comap_subscheme_iso.option_map_some_exists _ heq
    exact comap_subscheme_iso.property_invariant_under_iso_comap _ geometric_sum_divisibility
      (h_ideal_sheaf_7 (e.hom.base z') (hsupp z' hz') geometric_sum_divisibility j_eq_inv_mul)
  · intro z' hz' h_extra_cond heq x hx
    obtain ⟨geometric_sum_divisibility, j_eq_inv_mul, rfl⟩ := comap_subscheme_iso.option_map_some_exists _ heq
    exact comap_subscheme_iso.local_comap_transfer_iso e N Mem (U (e.hom.base z') (hsupp z' hz'))
      (H (e.hom.base z') (hsupp z' hz')) geometric_sum_divisibility
      (ideal_sheaf_data_3 (e.hom.base z') (hsupp z' hz') geometric_sum_divisibility j_eq_inv_mul) x hx
  · intro z' hz' h_extra_cond heq
    obtain ⟨geometric_sum_divisibility, j_eq_inv_mul, rfl⟩ := comap_subscheme_iso.option_map_some_exists _ heq
    exact comap_subscheme_iso.inductive_step_transfer_iso p e Z μ Mem (U (e.hom.base z') (hsupp z' hz'))
      (H (e.hom.base z') (hsupp z' hz')) geometric_sum_divisibility
      (h_extra_3 (e.hom.base z') (hsupp z' hz') geometric_sum_divisibility j_eq_inv_mul)

theorem ideal_sheaf_relation.predicate_invariant_under_iso_ideal_sheaf_smooth_resolution_3 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : ideal_sheaf_relation W p I m Mem Z) :
    ideal_sheaf_relation W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  ideal_sheaf_relation.preserved_under_iso_comap inductive_hypothesis_main_statement e h

theorem ideal_sheaf_relation_aux.predicate_invariant_under_iso_ideal_sheaf_smooth_resolution_3 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : ideal_sheaf_relation_aux W p N μ Mem Z) :
    ideal_sheaf_relation_aux W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  ideal_sheaf_relation_aux.preserved_under_iso_comap inductive_hypothesis_main_statement e h

theorem ideal_sheaf_relation.predicate_invariant_under_iso_eq_ideal_sheaf_smooth_resolution_3 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {p' : W' ⟶ Spec (CommRingCat.of k)}
    {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (e : W' ≅ W) (hp : p' = e.hom ≫ p) (h : ideal_sheaf_relation W p I m Mem Z) :
    ideal_sheaf_relation W' p' (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  ideal_sheaf_relation.isomorphism_rewrite_ideal_sheaf_smooth_resolution_3 inductive_hypothesis_main_statement e hp h

theorem ideal_sheaf_relation_aux.predicate_invariant_under_iso_eq_ideal_sheaf_smooth_resolution_3 {k : Type u} [Field k] {W W' : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {p' : W' ⟶ Spec (CommRingCat.of k)}
    {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W} {Z : W.IdealSheafData}
    (e : W' ≅ W) (hp : p' = e.hom ≫ p) (h : ideal_sheaf_relation_aux W p N μ Mem Z) :
    ideal_sheaf_relation_aux W' p' (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  ideal_sheaf_relation_aux.isomorphism_rewrite_ideal_sheaf_smooth_resolution_3 inductive_hypothesis_main_statement e hp h

end ideal_sheaf_smooth_resolution

end
