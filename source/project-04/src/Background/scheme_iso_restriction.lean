import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_conditions_2
import Background.iso_comap_blowup
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem scheme_iso_restriction_is_iso {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    IsIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := by
  rw [Scheme.Hom.resLE_eq_morphismRestrict]
  infer_instance

def scheme_iso_open_iso {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    Scheme.Opens.toScheme ((Opens.map e.hom.base).obj U) ≅ Scheme.Opens.toScheme U :=
  letI := scheme_iso_restriction_is_iso e U
  asIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl)

@[simp]
theorem scheme_iso_open_iso_hom_eq {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (scheme_iso_open_iso e U).hom = e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl :=
  rfl

def inductive_hypothesis_statement_ideal_sheaf_smooth_resolution : Prop :=
  ∀ (k : Type u) [Field k] (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k))
      (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData)
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (support_in_u : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
      (_hH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ideal_sheaf_smooth_over_field ((U z hz).ι ≫ p) (H z hz))
      (support_condition : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (h_support_val : ∀ (z : ↥W) (hz : z ∈ Z.support),
        ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
      (h_none_implies : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = Option.none →
        IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
          ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)))
      (h_sheaf_data_2 : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some geometric_sum_divisibility → gen_generic_preservation geometric_sum_divisibility)
      (h_sheaf_data : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some geometric_sum_divisibility →
          ∀ x : ↥(H z hz).subscheme,
            ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
              ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
                geometric_sum_divisibility.comap V.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V.ι)
      (term_crlull : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some geometric_sum_divisibility →
          ideal_sheaf_relation (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) geometric_sum_divisibility μ
            (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
            ((Z.comap (U z hz).ι).comap (H z hz).subschemeι))
      (h_subscheme_ideal_data : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : (H z hz).subscheme.IdealSheafData),
        J z hz = Option.some geometric_sum_divisibility →
          ∀ (X : Scheme.{u}) (f : X ≅ (H z hz).subscheme),
            ideal_sheaf_relation X (f.hom ≫ (H z hz).subschemeι ≫ (U z hz).ι ≫ p) (geometric_sum_divisibility.comap f.hom) μ
              (⇑f.hom.base ⁻¹' (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem))
              (((Z.comap (U z hz).ι).comap (H z hz).subschemeι).comap f.hom))
      (W' : Scheme.{u}) (e : W' ≅ W),
    ideal_sheaf_relation_aux W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom)

private theorem comap_support_eq_preimage_comap_subscheme_iso {X Y : Scheme.{u}} (e : X ≅ Y) (Z : Y.IdealSheafData) :
    ((Z.comap e.hom).support : Set ↥X) = ⇑e.hom.base ⁻¹' (Z.support : Set ↥Y) := by
  ext x
  simp

private theorem base_preimage_compose {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (S : Set ↥C) :
    ⇑f.base ⁻¹' (⇑g.base ⁻¹' S) = ⇑(f ≫ g).base ⁻¹' S := by
  ext x
  simp

private theorem iso_open_map_naturality {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    (scheme_iso_open_iso e U).hom ≫ U.ι = Scheme.Opens.ι ((Opens.map e.hom.base).obj U) ≫ e.hom := by
  rw [scheme_iso_open_iso_hom_eq, Scheme.Hom.resLE_comp_ι]

private theorem iso_open_map_naturality_with_morphism {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (U : Y.Opens) :
    (scheme_iso_open_iso e U).hom ≫ (U.ι ≫ q) =
      Scheme.Opens.ι ((Opens.map e.hom.base).obj U) ≫ (e.hom ≫ q) := by
  rw [← Category.assoc, iso_open_map_naturality, Category.assoc]

private theorem ideal_sheaf_comap_open_commute {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) (I : Y.IdealSheafData) :
    (I.comap U.ι).comap (scheme_iso_open_iso e U).hom =
      (I.comap e.hom).comap (Scheme.Opens.ι ((Opens.map e.hom.base).obj U)) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, iso_open_map_naturality]

private theorem iso_open_base_preimage_commute {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) (Mem : Set ↥Y) :
    ⇑(scheme_iso_open_iso e U).hom.base ⁻¹' (⇑U.ι.base ⁻¹' Mem) =
      ⇑(Scheme.Opens.ι ((Opens.map e.hom.base).obj U)).base ⁻¹' (⇑e.hom.base ⁻¹' Mem) := by
  rw [base_preimage_compose, base_preimage_compose, iso_open_map_naturality]

private theorem respects_equality_ideal_sheaf_smooth_resolution_6 {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {I I' : W.IdealSheafData} {m : ℕ}
    {Mem mem_set_x : Set ↥W} {Z Z' : W.IdealSheafData} (hp : p = p') (hI : I = I')
    (theta_spanning : Mem = mem_set_x) (morphism_evaluation_at_points : Z = Z') (h : ideal_sheaf_relation W p I m Mem Z) :
    ideal_sheaf_relation W p' I' m mem_set_x Z' := by
  subst hp
  subst hI
  subst theta_spanning
  subst morphism_evaluation_at_points
  exact h

private theorem respects_equality_ideal_sheaf_smooth_resolution_7 {k : Type u} [Field k] {W : Scheme.{u}}
    {p p' : W ⟶ Spec (CommRingCat.of k)} {N N' : W.IdealSheafData} {μ : ℕ}
    {Mem mem_set_x : Set ↥W} {Z Z' : W.IdealSheafData} (hp : p = p') (hN : N = N')
    (theta_spanning : Mem = mem_set_x) (morphism_evaluation_at_points : Z = Z') (h : ideal_sheaf_relation_aux W p N μ Mem Z) :
    ideal_sheaf_relation_aux W p' N' μ mem_set_x Z' := by
  subst hp
  subst hN
  subst theta_spanning
  subst morphism_evaluation_at_points
  exact h

private theorem pullback_support_subset_ideal_sheaf_smooth_resolution_2 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) (W' : Scheme.{u}) (e : W' ≅ W) :
    ideal_sheaf_relation W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine ideal_sheaf_relation.mk_3 ?_
  rw [comap_support_eq_preimage_comap_subscheme_iso e Z]
  exact Set.preimage_mono h

private theorem pullback_degree_ge_two_ideal_sheaf_smooth_resolution_2 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) (W' : Scheme.{u}) (e : W' ≅ W) :
    ideal_sheaf_relation W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  ideal_sheaf_relation.cubic_growth_dominance hm

private theorem pullback_factorization {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : (M.support : Set ↥W) ⊆ Mem) (h_mu_bound_2 : m ≤ μ)
    (morphism_evaluation_at_points : (Z.support : Set ↥W) ⊆ ideal_sheaf_vanishing_set N μ) (h_ideal_sheaf_rel : ideal_sheaf_relation_aux W p N μ Mem Z)
    (ih : ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      ideal_sheaf_relation_aux W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    ideal_sheaf_relation W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine ideal_sheaf_relation.ideal_sheaf_rel (M.comap e.hom) (N.comap e.hom) μ ?_ ?_ h_mu_bound_2 ?_ (ih W' e)
  · rw [hI, Scheme.IdealSheafData.comap_mul]
  · rw [comap_support_eq_preimage_comap_subscheme_iso e M]
    exact Set.preimage_mono hM
  · rw [comap_support_eq_preimage_comap_subscheme_iso e Z, nth_level_comap_preimage e N μ]
    exact Set.preimage_mono morphism_evaluation_at_points

private theorem pullback_open_cover_ideal_sheaf_smooth_resolution_2 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (h_ideal_sheaf_rel : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ideal_sheaf_relation (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (X : Scheme.{u}) (f : X ≅ (U z hz).toScheme),
      ideal_sheaf_relation X (f.hom ≫ ((U z hz).ι ≫ p)) ((I.comap (U z hz).ι).comap f.hom) m
        (⇑f.hom.base ⁻¹' (⇑(U z hz).ι.base ⁻¹' Mem)) ((Z.comap (U z hz).ι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    ideal_sheaf_relation W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine ideal_sheaf_relation.localize
    (fun z' hz' =>
      (Opens.map e.hom.base).obj
        (U (e.hom.base z') (by rwa [Scheme.IdealSheafData.comap_support_iff] at hz')))
    (fun z' hz' => ?_) ?_
  · exact hU (e.hom.base z') (by rwa [Scheme.IdealSheafData.comap_support_iff] at hz')
  · intro z' hz'
    have hz : e.hom.base z' ∈ Z.support := by
      rwa [Scheme.IdealSheafData.comap_support_iff] at hz'
    exact respects_equality_ideal_sheaf_smooth_resolution_6 (iso_open_map_naturality_with_morphism p e (U (e.hom.base z') hz))
      (ideal_sheaf_comap_open_commute e (U (e.hom.base z') hz) I)
      (iso_open_base_preimage_commute e (U (e.hom.base z') hz) Mem)
      (ideal_sheaf_comap_open_commute e (U (e.hom.base z') hz) Z)
      (ih (e.hom.base z') hz _ (scheme_iso_open_iso e (U (e.hom.base z') hz)))

private theorem pullback_support_subset_ideal_sheaf_smooth_resolution_3 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) (W' : Scheme.{u}) (e : W' ≅ W) :
    ideal_sheaf_relation_aux W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine ideal_sheaf_relation_aux.mk_3 ?_
  rw [comap_support_eq_preimage_comap_subscheme_iso e Z]
  exact Set.preimage_mono h

private theorem pullback_degree_ge_two_ideal_sheaf_smooth_resolution_3 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h_mu_bound_2 : 2 ≤ μ) (W' : Scheme.{u}) (e : W' ≅ W) :
    ideal_sheaf_relation_aux W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  ideal_sheaf_relation_aux.cubic_growth_dominance h_mu_bound_2

private theorem pullback_open_cover_ideal_sheaf_smooth_resolution_3 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (h_ideal_sheaf_rel : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ideal_sheaf_relation_aux (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (X : Scheme.{u}) (f : X ≅ (U z hz).toScheme),
      ideal_sheaf_relation_aux X (f.hom ≫ ((U z hz).ι ≫ p)) ((N.comap (U z hz).ι).comap f.hom) μ
        (⇑f.hom.base ⁻¹' (⇑(U z hz).ι.base ⁻¹' Mem)) ((Z.comap (U z hz).ι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    ideal_sheaf_relation_aux W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  refine ideal_sheaf_relation_aux.ideal_sheaf_relation_aux_intro
    (fun z' hz' =>
      (Opens.map e.hom.base).obj
        (U (e.hom.base z') (by rwa [Scheme.IdealSheafData.comap_support_iff] at hz')))
    (fun z' hz' => ?_) ?_
  · exact hU (e.hom.base z') (by rwa [Scheme.IdealSheafData.comap_support_iff] at hz')
  · intro z' hz'
    have hz : e.hom.base z' ∈ Z.support := by
      rwa [Scheme.IdealSheafData.comap_support_iff] at hz'
    exact respects_equality_ideal_sheaf_smooth_resolution_7 (iso_open_map_naturality_with_morphism p e (U (e.hom.base z') hz))
      (ideal_sheaf_comap_open_commute e (U (e.hom.base z') hz) N)
      (iso_open_base_preimage_commute e (U (e.hom.base z') hz) Mem)
      (ideal_sheaf_comap_open_commute e (U (e.hom.base z') hz) Z)
      (ih (e.hom.base z') hz _ (scheme_iso_open_iso e (U (e.hom.base z') hz)))

private theorem pullback_subscheme_decomposition (hT : inductive_hypothesis_statement_ideal_sheaf_smooth_resolution.{u}) {k : Type u} [Field k]
    (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData)
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), ideal_sheaf_smooth_over_field ((U z hz).ι ≫ p) (H z hz))
    (nat_le_mul_height : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
        ((H z hz).support : Set ↥(U z hz).toScheme))
    (h_restricted_prod : ∀ (z : ↥W) (hz : z ∈ Z.support),
      ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme) ⊆
        ((H z hz).support : Set ↥(U z hz).toScheme))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
    (h_j_eq_none : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = Option.none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        ((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)))
    (h_ideal_sheaf_7 : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some geometric_sum_divisibility → gen_generic_preservation geometric_sum_divisibility)
    (ideal_sheaf_data_3 : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some geometric_sum_divisibility →
        ∀ x : ↥(H z hz).subscheme,
          ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
            ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
              geometric_sum_divisibility.comap V.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V.ι)
    (ideal_sheaf_support : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some geometric_sum_divisibility →
        ideal_sheaf_relation (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) geometric_sum_divisibility μ
          (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
          ((Z.comap (U z hz).ι).comap (H z hz).subschemeι))
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : (H z hz).subscheme.IdealSheafData),
      J z hz = Option.some geometric_sum_divisibility →
        ∀ (X : Scheme.{u}) (f : X ≅ (H z hz).subscheme),
          ideal_sheaf_relation X (f.hom ≫ (H z hz).subschemeι ≫ (U z hz).ι ≫ p) (geometric_sum_divisibility.comap f.hom) μ
            (⇑f.hom.base ⁻¹' (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem))
            (((Z.comap (U z hz).ι).comap (H z hz).subschemeι).comap f.hom))
    (W' : Scheme.{u}) (e : W' ≅ W) :
    ideal_sheaf_relation_aux W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  hT k W p N μ Mem Z U hU H hH nat_le_mul_height h_restricted_prod J h_j_eq_none h_ideal_sheaf_7 ideal_sheaf_data_3 ideal_sheaf_support ih W' e

private theorem relation_isomorphism_invariance_ideal_sheaf_smooth_resolution_2 (hT : inductive_hypothesis_statement_ideal_sheaf_smooth_resolution.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) (h : ideal_sheaf_relation W p I m Mem Z) :
    ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      ideal_sheaf_relation W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  @ideal_sheaf_relation.rec k _
    (fun W p I m Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      ideal_sheaf_relation W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun W p N μ Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      ideal_sheaf_relation_aux W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun {W p I m Mem Z} h => pullback_support_subset_ideal_sheaf_smooth_resolution_2 W p I m Mem Z h)
    (fun {W p I m Mem Z} hm => pullback_degree_ge_two_ideal_sheaf_smooth_resolution_2 W p I m Mem Z hm)
    (fun {W p I m Mem Z} M N μ hI hM h_mu_bound_2 morphism_evaluation_at_points h_analytic_at_10 h_inductive_step_6 =>
      pullback_factorization W p I m Mem Z M N μ hI hM h_mu_bound_2 morphism_evaluation_at_points h_analytic_at_10 h_inductive_step_6)
    (fun {W p I m Mem Z} U hU h_analytic_at_10 h_inductive_step_6 =>
      pullback_open_cover_ideal_sheaf_smooth_resolution_2 W p I m Mem Z U hU h_analytic_at_10 h_inductive_step_6)
    (fun {W p N μ Mem Z} h => pullback_support_subset_ideal_sheaf_smooth_resolution_3 W p N μ Mem Z h)
    (fun {W p N μ Mem Z} h_mu_bound_2 => pullback_degree_ge_two_ideal_sheaf_smooth_resolution_3 W p N μ Mem Z h_mu_bound_2)
    (fun {W p N μ Mem Z} U hU h_analytic_at_10 h_inductive_step_6 =>
      pullback_open_cover_ideal_sheaf_smooth_resolution_3 W p N μ Mem Z U hU h_analytic_at_10 h_inductive_step_6)
    (fun {W p N μ Mem Z} U hU H hH nat_le_mul_height h_restricted_prod J h_j_eq_none h_ideal_sheaf_7 ideal_sheaf_data_3 ideal_sheaf_support h_inductive_step_6 =>
      pullback_subscheme_decomposition hT W p N μ Mem Z U hU H hH nat_le_mul_height h_restricted_prod J h_j_eq_none h_ideal_sheaf_7 ideal_sheaf_data_3
        ideal_sheaf_support h_inductive_step_6)
    W p I m Mem Z h

private theorem relation_isomorphism_invariance_ideal_sheaf_smooth_resolution_3 (hT : inductive_hypothesis_statement_ideal_sheaf_smooth_resolution.{u}) {k : Type u} [Field k]
    (W : Scheme.{u}) (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (Z : W.IdealSheafData) (h : ideal_sheaf_relation_aux W p N μ Mem Z) :
    ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      ideal_sheaf_relation_aux W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  @ideal_sheaf_relation_aux.rec k _
    (fun W p I m Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      ideal_sheaf_relation W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun W p N μ Mem Z _ => ∀ (W' : Scheme.{u}) (e : W' ≅ W),
      ideal_sheaf_relation_aux W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom))
    (fun {W p I m Mem Z} h => pullback_support_subset_ideal_sheaf_smooth_resolution_2 W p I m Mem Z h)
    (fun {W p I m Mem Z} hm => pullback_degree_ge_two_ideal_sheaf_smooth_resolution_2 W p I m Mem Z hm)
    (fun {W p I m Mem Z} M N μ hI hM h_mu_bound_2 morphism_evaluation_at_points h_analytic_at_10 h_inductive_step_6 =>
      pullback_factorization W p I m Mem Z M N μ hI hM h_mu_bound_2 morphism_evaluation_at_points h_analytic_at_10 h_inductive_step_6)
    (fun {W p I m Mem Z} U hU h_analytic_at_10 h_inductive_step_6 =>
      pullback_open_cover_ideal_sheaf_smooth_resolution_2 W p I m Mem Z U hU h_analytic_at_10 h_inductive_step_6)
    (fun {W p N μ Mem Z} h => pullback_support_subset_ideal_sheaf_smooth_resolution_3 W p N μ Mem Z h)
    (fun {W p N μ Mem Z} h_mu_bound_2 => pullback_degree_ge_two_ideal_sheaf_smooth_resolution_3 W p N μ Mem Z h_mu_bound_2)
    (fun {W p N μ Mem Z} U hU h_analytic_at_10 h_inductive_step_6 =>
      pullback_open_cover_ideal_sheaf_smooth_resolution_3 W p N μ Mem Z U hU h_analytic_at_10 h_inductive_step_6)
    (fun {W p N μ Mem Z} U hU H hH nat_le_mul_height h_restricted_prod J h_j_eq_none h_ideal_sheaf_7 ideal_sheaf_data_3 ideal_sheaf_support h_inductive_step_6 =>
      pullback_subscheme_decomposition hT W p N μ Mem Z U hU H hH nat_le_mul_height h_restricted_prod J h_j_eq_none h_ideal_sheaf_7 ideal_sheaf_data_3
        ideal_sheaf_support h_inductive_step_6)
    W p N μ Mem Z h

theorem ideal_sheaf_relation.preserved_under_iso_comap (hT : inductive_hypothesis_statement_ideal_sheaf_smooth_resolution.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : ideal_sheaf_relation W p I m Mem Z) :
    ideal_sheaf_relation W' (e.hom ≫ p) (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  relation_isomorphism_invariance_ideal_sheaf_smooth_resolution_2 hT W p I m Mem Z h W' e

theorem ideal_sheaf_relation_aux.preserved_under_iso_comap (hT : inductive_hypothesis_statement_ideal_sheaf_smooth_resolution.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (h : ideal_sheaf_relation_aux W p N μ Mem Z) :
    ideal_sheaf_relation_aux W' (e.hom ≫ p) (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) :=
  relation_isomorphism_invariance_ideal_sheaf_smooth_resolution_3 hT W p N μ Mem Z h W' e

theorem ideal_sheaf_relation.isomorphism_rewrite_ideal_sheaf_smooth_resolution_3 (hT : inductive_hypothesis_statement_ideal_sheaf_smooth_resolution.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {p' : W' ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (hp : p' = e.hom ≫ p)
    (h : ideal_sheaf_relation W p I m Mem Z) :
    ideal_sheaf_relation W' p' (I.comap e.hom) m (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  subst hp
  exact ideal_sheaf_relation.preserved_under_iso_comap hT e h

theorem ideal_sheaf_relation_aux.isomorphism_rewrite_ideal_sheaf_smooth_resolution_3 (hT : inductive_hypothesis_statement_ideal_sheaf_smooth_resolution.{u}) {k : Type u} [Field k]
    {W W' : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)}
    {p' : W' ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (e : W' ≅ W) (hp : p' = e.hom ≫ p)
    (h : ideal_sheaf_relation_aux W p N μ Mem Z) :
    ideal_sheaf_relation_aux W' p' (N.comap e.hom) μ (⇑e.hom.base ⁻¹' Mem) (Z.comap e.hom) := by
  subst hp
  exact ideal_sheaf_relation_aux.preserved_under_iso_comap hT e h

end ideal_sheaf_smooth_resolution

end
