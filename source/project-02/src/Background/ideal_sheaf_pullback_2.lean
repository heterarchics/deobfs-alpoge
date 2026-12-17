import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.koszul_transition_maps
import Background.scheme_tower_limits
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.ideal_sheaf_local_span
import Background.ideal_sheaf_list_equiv
import Background.ideal_sheaf_tower_3
import Background.smooth_chain_reindex
import Background.surjectivity_divisor_map
import Background.etale_ideal_chain_extension
import Background.etale_ideal_sheaf_pushforward
import Background.divisor_cover_construction
import Background.ideal_sheaf_vanishing_transfer
import Background.ideal_sheaf_support_3
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.thomassen_char_ideal_support
import Background.specialization_ideal_sheaf
import Background.scheme_cover_open_immersion
import Background.resolution_singularity_inductive
import Background.ideal_sheaf_pullback_4
import Background.boundary_compatibility_filtration
import Background.ideal_sheaf_construction
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace fiber_pullback_ideal_sheaf

def ring_hom_coe (T : torsion_data.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (divisor_cover_construction.remove_top_boundary T).base →+* L := f

def ring_hom_coe_local (A : torsion_data.{u}) (frame_derivative_formula : A.good_hypotheses) (L : Type u) [Field L]
    (f : A.base →+* L) : (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base →+* L := f

theorem localization_map_factorization (T : torsion_data.{u}) (frame_derivative_formula : T.good_hypotheses) :
    (atlas_tower_lift_construction.atlas_chart_object T frame_derivative_formula).stratum_inclusion = atlas_tower_lift_construction.atlas_transition_morphism T frame_derivative_formula ≫ T.stratum_inclusion :=
  atlas_tower_lift_construction.atlas_chart_structure_map T frame_derivative_formula

theorem pullback_fst_surjective_fiber_pullback_ideal_sheaf (T : torsion_data.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) :
    AlgebraicGeometry.Surjective (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective)
    (CategoryTheory.IsPullback.of_hasPullback T.stratum_inclusion (spec_map_of_field_hom T.base L f)).flip
    (ideal_sheaf_smooth_resolution.spec_map_field_hom_surjective T.base L f)

theorem empty_support_transfer (T : torsion_data.{u}) (L : Type u) [Field L]
    (f : T.base →+* L)
    (add_order_eq_n : ∀ y : ↥(T.base_change_along_field_ext L f).scheme,
      ideal_sheaf_order (T.base_change_along_field_ext L f).ideal y
        = ideal_sheaf_order T.ideal ((pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) y))
    (hemp : ideal_sheaf_vanishing_set T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    ideal_sheaf_vanishing_set (T.base_change_along_field_ext L f).ideal T.mult = (∅ : Set ↥(T.base_change_along_field_ext L f).scheme) := by
  apply Set.subset_empty_iff.mp
  intro y hy
  have h1 := (ideal_sheaf_vanishing_set_mem (T.base_change_along_field_ext L f).ideal T.mult y).1 hy
  rw [add_order_eq_n y] at h1
  have h2 : (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) y ∈ ideal_sheaf_vanishing_set T.ideal T.mult :=
    (ideal_sheaf_vanishing_set_mem T.ideal T.mult _).2 h1
  rw [hemp] at h2
  simp at h2

def fiber_index_prop : Prop :=
  ∀ (T : torsion_data.{u}) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
    T.good_hypotheses → (T.base_change_along_field_ext L f).good_hypotheses

def ideal_pullback_compat : Prop :=
  ∀ (T : torsion_data.{u}) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
    T.good_hypotheses → ∀ y : ↥(T.base_change_along_field_ext L f).scheme,
      ideal_sheaf_order (T.base_change_along_field_ext L f).ideal y
        = ideal_sheaf_order T.ideal ((pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) y)

def ideal_sheaf_data_pullback_preservation : Prop :=
  ∀ (S : torsion_data.{u}) (L : Type u) [Field L] [CharZero L] (f : S.base →+* L),
    S.good_hypotheses → (S.base_change_along_field_ext L f).good_hypotheses →
    ∀ H : S.scheme.IdealSheafData,
      (∀ [AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion],
        ideal_sheaf_local_covering_condition S.base S.stratum_inclusion S.ideal S.mult H) →
      tale_covering_condition S.stratum_inclusion [H] →
      ((∀ [AlgebraicGeometry.LocallyOfFiniteType (S.base_change_along_field_ext L f).stratum_inclusion],
          ideal_sheaf_local_covering_condition (S.base_change_along_field_ext L f).base (S.base_change_along_field_ext L f).stratum_inclusion
            (S.base_change_along_field_ext L f).ideal (S.base_change_along_field_ext L f).mult
            (H.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f)))) ∧
        tale_covering_condition (S.base_change_along_field_ext L f).stratum_inclusion
          [H.comap (pullback.fst S.stratum_inclusion (spec_map_of_field_hom S.base L f))])

private theorem scheme_morphism_factorization {X Y Z W V : Scheme.{u}}
    (p : X ⟶ Y) (q : Y ⟶ W) (b : Y ⟶ Z) (c : Z ⟶ W) (r : X ⟶ V) (s : V ⟶ W)
    (hq : q = b ≫ c) (h : p ≫ q = r ≫ s) :
    (p ≫ b) ≫ c = r ≫ s := by
  rw [Category.assoc, ← hq]
  exact h

theorem pullback_triangle_identity (A : torsion_data.{u}) (frame_derivative_formula : A.good_hypotheses) (L : Type u) [Field L]
    (f : A.base →+* L) :
    (pullback.fst (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
          (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f))
        ≫ atlas_tower_lift_construction.atlas_transition_morphism A frame_derivative_formula) ≫ A.stratum_inclusion
      = pullback.snd (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
          (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f))
        ≫ spec_map_of_field_hom A.base L f :=
  scheme_morphism_factorization
    (pullback.fst (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
      (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f)))
    (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
    (atlas_tower_lift_construction.atlas_transition_morphism A frame_derivative_formula)
    A.stratum_inclusion
    (pullback.snd (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
      (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f)))
    (spec_map_of_field_hom A.base L f)
    (localization_map_factorization A frame_derivative_formula)
    pullback.condition

def fiber_scheme_lift_morphism (A : torsion_data.{u}) (frame_derivative_formula : A.good_hypotheses) (L : Type u) [Field L]
    (f : A.base →+* L) :
    ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).scheme ⟶
      (A.base_change_along_field_ext L f).scheme :=
  pullback.lift
    (pullback.fst (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
        (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f))
      ≫ atlas_tower_lift_construction.atlas_transition_morphism A frame_derivative_formula)
    (pullback.snd (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
      (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f)))
    (pullback_triangle_identity A frame_derivative_formula L f)

abbrev double_fiber_pullback (A : torsion_data.{u}) (frame_derivative_formula : A.good_hypotheses) (L : Type u) [Field L]
    (f : A.base →+* L) (hv' : (A.base_change_along_field_ext L f).good_hypotheses) : Scheme.{u} :=
  pullback (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f)

private theorem decide_eq_true_iff_2 (p : Prop) (i : Decidable p) :
    (@decide p i = true) ↔ p := by
  cases i with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h => exact ⟨fun hb => Bool.noConfusion hb, fun hp => absurd hp h⟩

private theorem not_decide_eq_true_iff (p : Prop) (i : Decidable p) :
    ((!(@decide p i)) = true) ↔ ¬ p := by
  cases i with
  | isTrue h => exact ⟨fun hb => Bool.noConfusion hb, fun hn => absurd h hn⟩
  | isFalse h => exact ⟨fun _ => h, fun _ => rfl⟩

private theorem filter_nontrivial_ideals {X : Scheme.{u}}
    {q : X.IdealSheafData → Bool} (hq : ∀ D : X.IdealSheafData, q D = true ↔ D ≠ ⊤)
    (E : List X.IdealSheafData) :
    torsion_data.filter_non_top E = List.filter q E := by
  unfold torsion_data.filter_non_top
  refine congrArg (fun r => List.filter r E) (funext fun D => ?_)
  refine Bool.eq_iff_iff.mpr ?_
  rw [hq D]
  exact not_decide_eq_true_iff _ _

private theorem filter_commutes_with_map_comap {X Y : Scheme.{u}} (g : X ⟶ Y)
    (p : Y.IdealSheafData → Bool) (q : X.IdealSheafData → Bool)
    (hpq : ∀ D : Y.IdealSheafData, q (D.comap g) = p D) (E : List Y.IdealSheafData) :
    List.filter q (List.map (fun D => D.comap g) E)
      = List.map (fun D => D.comap g) (List.filter p E) := by
  induction E with
  | nil => simp
  | cons D E ih =>
      cases hD : p D
      · simp [hpq D, hD, ih]
      · simp [hpq D, hD, ih]

private theorem surjective_comap_filter_identity {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.Surjective g]
    {p : Y.IdealSheafData → Bool} {q : X.IdealSheafData → Bool}
    {E : List Y.IdealSheafData} {E' : List X.IdealSheafData}
    (hp : ∀ D : Y.IdealSheafData, p D = true ↔ D ≠ ⊤)
    (hq : ∀ D : X.IdealSheafData, q D = true ↔ D ≠ ⊤)
    (h_idempotent : torsion_data.filter_non_top (List.map (fun D => D.comap g) E)
      = torsion_data.filter_non_top E') :
    List.filter q E' = List.map (fun D => D.comap g) (List.filter p E) := by
  have hpq : ∀ D : Y.IdealSheafData, q (D.comap g) = p D := by
    intro D
    refine Bool.eq_iff_iff.mpr ?_
    rw [hq, hp]
    exact comap_ideal_sheaf_surjective_neq_top g D
  have h1 : List.filter q (List.map (fun D => D.comap g) E) = List.filter q E' := by
    rw [← filter_nontrivial_ideals hq (List.map (fun D => D.comap g) E),
      ← filter_nontrivial_ideals hq E']
    exact h_idempotent
  rw [← h1]
  exact filter_commutes_with_map_comap g p q hpq E

theorem boundary_evaluation_fiber_compat (T : torsion_data.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) (E' : List (T.base_change_along_field_ext L f).scheme.IdealSheafData)
    (hE : torsion_data.equivalent_non_top (T.base_change_along_field_ext L f).boundary E') :
    divisor_cover_construction.remove_top_boundary ((T.base_change_along_field_ext L f).set_boundary E')
      = (divisor_cover_construction.remove_top_boundary T).base_change_along_field_ext L (ring_hom_coe T L f) := by
  have hsurj : AlgebraicGeometry.Surjective
      (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) :=
    pullback_fst_surjective_fiber_pullback_ideal_sheaf T L f
  have hb : (divisor_cover_construction.remove_top_boundary ((T.base_change_along_field_ext L f).set_boundary E')).boundary
      = List.map (fun D => D.comap (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)))
          (divisor_cover_construction.remove_top_boundary T).boundary := by
    rw [divisor_cover_construction.remove_top_boundary_boundary_eq, divisor_cover_construction.remove_top_boundary_boundary_eq,
      torsion_data.extend_boundary_eq]
    refine surjective_comap_filter_identity
      (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) ?_ ?_ ?_
    · intro _
      exact decide_eq_true_iff_2 _ _
    · intro _
      exact decide_eq_true_iff_2 _ _
    · have h := (torsion_data.equivalent_non_top_iff ((T.base_change_along_field_ext L f).boundary) E').mp hE
      rw [torsion_data.base_change_boundary_eq] at h
      exact h
  exact congrArg (fun E : List (T.base_change_along_field_ext L f).scheme.IdealSheafData =>
    (T.base_change_along_field_ext L f).set_boundary E) hb

private theorem comap_composable_fiber_pullback_ideal_sheaf {Q S Y X : Scheme.{u}} (q : Q ⟶ S) (c : S ⟶ Y) (p : Y ⟶ X)
    (I : X.IdealSheafData) : ((I.comap p).comap c).comap q = I.comap (q ≫ c ≫ p) := by
  simp [Scheme.IdealSheafData.comap_comp]

private theorem map_comap_list_composition {Q S Y X : Scheme.{u}} (q : Q ⟶ S) (c : S ⟶ Y) (p : Y ⟶ X)
    (E : List X.IdealSheafData) :
    List.map (fun D => D.comap q)
        (List.map (fun D => D.comap c) (List.map (fun D => D.comap p) E))
      = List.map (fun D => D.comap (q ≫ c ≫ p)) E := by
  induction E with
  | nil => rfl
  | cons D true_side_finset ih => simp only [List.map_cons, comap_composable_fiber_pullback_ideal_sheaf, ih]

private theorem comap_equal_under_factorization {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (I : X.IdealSheafData) (I₁ : S₁.IdealSheafData) (I₂ : S₂.IdealSheafData)
    (h₁ : I₁ = (I.comap p₁).comap c₁) (h₂ : I₂ = (I.comap p₂).comap c₂)
    (hk : q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂) :
    I₁.comap q₁ = I₂.comap q₂ := by
  subst h₁
  subst h₂
  rw [comap_composable_fiber_pullback_ideal_sheaf, comap_composable_fiber_pullback_ideal_sheaf, hk]

private theorem list_map_comap_equal_under_factorization {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (E : List X.IdealSheafData) (E₁ : List S₁.IdealSheafData) (E₂ : List S₂.IdealSheafData)
    (h₁ : E₁ = List.map (fun D => D.comap c₁) (List.map (fun D => D.comap p₁) E))
    (h₂ : E₂ = List.map (fun D => D.comap c₂) (List.map (fun D => D.comap p₂) E))
    (hk : q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂) :
    List.map (fun D => D.comap q₁) E₁ = List.map (fun D => D.comap q₂) E₂ := by
  subst h₁
  subst h₂
  rw [map_comap_list_composition, map_comap_list_composition, hk]

private theorem commuting_square_composition {Q S₁ S₂ Y W : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y) (c₂ : S₂ ⟶ Y) (sY : Y ⟶ W)
    (s₁ : S₁ ⟶ W) (s₂ : S₂ ⟶ W)
    (h₁ : s₁ = c₁ ≫ sY) (h₂ : c₂ ≫ sY = s₂) (hpc : q₁ ≫ c₁ = q₂ ≫ c₂) :
    q₁ ≫ s₁ = q₂ ≫ s₂ := by
  subst h₁
  subst h₂
  rw [← Category.assoc, hpc, Category.assoc]

private theorem commuting_square_factorization {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (cc : S₂ ⟶ Y₁)
    (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (hpc : q₁ ≫ c₁ = q₂ ≫ cc) (hcf : cc ≫ p₁ = c₂ ≫ p₂) :
    q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂ := by
  rw [← Category.assoc, hpc, Category.assoc, hcf]

private theorem torsion_data_mk_well_defined (k : Type u) [Field k] (Y : Scheme.{u})
    (q q' : Y ⟶ Spec (CommRingCat.of k)) (I I' : Y.IdealSheafData) (m : ℕ)
    (E E' : List Y.IdealSheafData) (hq : q = q') (hI : I = I') (hE : E = E') :
    torsion_data.mk k Y q I m E = torsion_data.mk k Y q' I' m E' := by
  subst hq
  subst hI
  subst hE
  rfl

theorem pullback_fst_snd_swap_identity (hderiv : derivative_comap_commutes.{u})
    (A : torsion_data.{u}) (frame_derivative_formula : A.good_hypotheses) (L : Type u) [Field L] [CharZero L]
    (f : A.base →+* L) (hv' : (A.base_change_along_field_ext L f).good_hypotheses) :
    (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').pullback_structure
        (double_fiber_pullback A frame_derivative_formula L f hv')
        (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
            (fiber_scheme_lift_morphism A frame_derivative_formula L f)
          ≫ (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').stratum_inclusion)
        (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
          (fiber_scheme_lift_morphism A frame_derivative_formula L f))
      = ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).pullback_structure
        (double_fiber_pullback A frame_derivative_formula L f hv')
        (pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
            (fiber_scheme_lift_morphism A frame_derivative_formula L f)
          ≫ ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L
              (ring_hom_coe_local A frame_derivative_formula L f)).stratum_inclusion)
        (pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
          (fiber_scheme_lift_morphism A frame_derivative_formula L f)) := by
  have hcf : fiber_scheme_lift_morphism A frame_derivative_formula L f ≫ pullback.fst A.stratum_inclusion (spec_map_of_field_hom A.base L f)
      = pullback.fst (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
          (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f))
        ≫ atlas_tower_lift_construction.atlas_transition_morphism A frame_derivative_formula := by
    unfold fiber_scheme_lift_morphism
    exact pullback.lift_fst _ _ _
  have hcs : fiber_scheme_lift_morphism A frame_derivative_formula L f ≫ (A.base_change_along_field_ext L f).stratum_inclusion
      = ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).stratum_inclusion := by
    simp only [torsion_data.base_change_morphism_eq]
    unfold fiber_scheme_lift_morphism
    exact pullback.lift_snd _ _ _
  have hT : atlas_tower_lift_construction.ideal_sup_weighted_product (A.base_change_along_field_ext L f) hv'
      = (atlas_tower_lift_construction.ideal_sup_weighted_product A frame_derivative_formula).comap
        (pullback.fst A.stratum_inclusion (spec_map_of_field_hom A.base L f)) := by
    have : CharZero A.base := frame_derivative_formula.charZero
    have : AlgebraicGeometry.Smooth A.stratum_inclusion := frame_derivative_formula.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType A.stratum_inclusion := frame_derivative_formula.locally_finite_type_13
    have : AlgebraicGeometry.Smooth (pullback.snd A.stratum_inclusion (spec_map_of_field_hom A.base L f)) :=
      hv'.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd A.stratum_inclusion (spec_map_of_field_hom A.base L f)) := hv'.locally_finite_type_13
    exact derivative_comap_from_hypothesis hderiv A.base L f A.stratum_inclusion
      (pullback.snd A.stratum_inclusion (spec_map_of_field_hom A.base L f))
      (pullback.fst A.stratum_inclusion (spec_map_of_field_hom A.base L f))
      (IsPullback.of_hasPullback A.stratum_inclusion (spec_map_of_field_hom A.base L f)) A.ideal A.mult
  have v_le_bound_expr :
      pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f)
          ≫ atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv'
            ≫ pullback.fst A.stratum_inclusion (spec_map_of_field_hom A.base L f)
        = pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
            (fiber_scheme_lift_morphism A frame_derivative_formula L f)
          ≫ pullback.fst (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
              (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f))
            ≫ atlas_tower_lift_construction.atlas_transition_morphism A frame_derivative_formula :=
    commuting_square_factorization _ _ _ _ (fiber_scheme_lift_morphism A frame_derivative_formula L f) _ _ pullback.condition hcf
  have hI1 : (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').ideal
      = ((atlas_tower_lift_construction.ideal_sup_weighted_product A frame_derivative_formula).comap
          (pullback.fst A.stratum_inclusion (spec_map_of_field_hom A.base L f))).comap
        (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') := by
    rw [atlas_tower_lift_construction.pullback_ideal_eq_comap_atlas_tower_lift_construction, hT]
    exact rfl
  have hI2 : ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).ideal
      = ((atlas_tower_lift_construction.ideal_sup_weighted_product A frame_derivative_formula).comap (atlas_tower_lift_construction.atlas_transition_morphism A frame_derivative_formula)).comap
        (pullback.fst (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
          (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f))) := by
    rw [torsion_data.base_change_ideal_eq, atlas_tower_lift_construction.pullback_ideal_eq_comap_atlas_tower_lift_construction]
    exact rfl
  have fourier_parity : (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').boundary
      = List.map (fun D => D.comap (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv'))
        (List.map (fun D => D.comap (pullback.fst A.stratum_inclusion (spec_map_of_field_hom A.base L f)))
          A.boundary) := by
    rw [atlas_tower_lift_construction.pullback_boundary_eq_map_comap_atlas_tower_lift_construction, torsion_data.base_change_boundary_eq]
    exact rfl
  have implies_euclidean_plane : ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).boundary
      = List.map (fun D => D.comap
            (pullback.fst (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
              (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f))))
        (List.map (fun D => D.comap (atlas_tower_lift_construction.atlas_transition_morphism A frame_derivative_formula)) A.boundary) := by
    rw [torsion_data.base_change_boundary_eq, atlas_tower_lift_construction.pullback_boundary_eq_map_comap_atlas_tower_lift_construction]
    exact rfl
  have aeval_homogeneous_scaling_span_integrality_transcendence :
      pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f)
          ≫ (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').stratum_inclusion
        = pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
            (fiber_scheme_lift_morphism A frame_derivative_formula L f)
          ≫ ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L
              (ring_hom_coe_local A frame_derivative_formula L f)).stratum_inclusion :=
    commuting_square_composition _ _ _ _ _ _ _
      (atlas_tower_lift_construction.atlas_chart_structure_map (A.base_change_along_field_ext L f) hv') hcs pullback.condition
  have sum_elim_bounded_approximation_arrays :
      (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').ideal.comap
          (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
            (fiber_scheme_lift_morphism A frame_derivative_formula L f))
        = ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).ideal.comap
          (pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
            (fiber_scheme_lift_morphism A frame_derivative_formula L f)) :=
    comap_equal_under_factorization _ _ _ _ _ _ _ _ _ hI1 hI2 v_le_bound_expr
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure :
      List.map
          (fun D => D.comap (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
            (fiber_scheme_lift_morphism A frame_derivative_formula L f)))
          (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').boundary
        = List.map
          (fun D => D.comap (pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
            (fiber_scheme_lift_morphism A frame_derivative_formula L f)))
          ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).boundary :=
    list_map_comap_equal_under_factorization _ _ _ _ _ _ _ _ _ fourier_parity implies_euclidean_plane v_le_bound_expr
  exact torsion_data_mk_well_defined L (double_fiber_pullback A frame_derivative_formula L f hv') _ _ _ _
    (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').mult _ _ aeval_homogeneous_scaling_span_integrality_transcendence sum_elim_bounded_approximation_arrays homogeneous_poly_eval_bound_galois_valuation_analytic_structure

private theorem flat_of_pullback_right_flat_fiber_pullback_ideal_sheaf {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Flat b) : AlgebraicGeometry.Flat fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq.flip hb

private theorem surjective_of_pullback_right_surjective_fiber_pullback_ideal_sheaf {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Surjective b) : AlgebraicGeometry.Surjective fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) sq.flip hb

private theorem smooth_of_pullback_right_smooth {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Smooth b) : AlgebraicGeometry.Smooth fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth) sq.flip hb

private theorem is_pullback_eq_of_eq {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd prod_snd_instance : W ⟶ Y}
    {a a' : X ⟶ Z} {b : Y ⟶ Z} (h : CategoryTheory.IsPullback fst snd a b)
    (hs : prod_snd_instance = snd) (ha : a = a') : CategoryTheory.IsPullback fst prod_snd_instance a' b := by
  subst hs
  subst ha
  exact h

private theorem pullback_square_from_torsion_data (A : torsion_data.{u}) (frame_derivative_formula : A.good_hypotheses)
    (L : Type u) [Field L] (f : A.base →+* L) :
    CategoryTheory.IsPullback
      (pullback.fst (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
        (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f)))
      (fiber_scheme_lift_morphism A frame_derivative_formula L f)
      (atlas_tower_lift_construction.atlas_transition_morphism A frame_derivative_formula)
      (pullback.fst A.stratum_inclusion (spec_map_of_field_hom A.base L f)) := by
  have hfst : fiber_scheme_lift_morphism A frame_derivative_formula L f ≫ pullback.fst A.stratum_inclusion (spec_map_of_field_hom A.base L f)
      = pullback.fst (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
          (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f))
        ≫ atlas_tower_lift_construction.atlas_transition_morphism A frame_derivative_formula := pullback.lift_fst _ _ _
  have hsnd : fiber_scheme_lift_morphism A frame_derivative_formula L f ≫ pullback.snd A.stratum_inclusion (spec_map_of_field_hom A.base L f)
      = pullback.snd (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
          (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f)) :=
    pullback.lift_snd _ _ _
  refine CategoryTheory.IsPullback.of_bot ?_ hfst.symm
    (CategoryTheory.IsPullback.of_hasPullback A.stratum_inclusion (spec_map_of_field_hom A.base L f))
  exact is_pullback_eq_of_eq
    (CategoryTheory.IsPullback.of_hasPullback (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
      (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f)))
    hsnd (localization_map_factorization A frame_derivative_formula)

private theorem ideal_sheaf_modification_preserves_validity (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (H : S.scheme.IdealSheafData) (h_regular_embedding_2 : tale_covering_condition S.stratum_inclusion [H]) :
    (S.set_boundary [H]).good_hypotheses :=
  ⟨hV.charZero, hV.locally_finite_type_13, hV.generic_preservation_2, hV.one_le_mult,
    hV.quasi_compact_hyp, hV.smooth, h_regular_embedding_2⟩

private theorem flat_surjective_composition_transfer
    {automorphic_forms_lie_algebra box_bound_no_Q h_scheme_box scheme_var_2 scheme_box_bound scheme_box : Scheme.{u}}
    (hh : box_bound_no_Q ⟶ automorphic_forms_lie_algebra) (g : h_scheme_box ⟶ automorphic_forms_lie_algebra) (g' : scheme_var_2 ⟶ box_bound_no_Q) (p : scheme_box_bound ⟶ box_bound_no_Q) (analytic_apply_shift : scheme_box_bound ⟶ h_scheme_box)
    (q₁ : scheme_box ⟶ scheme_var_2) (q₂ : scheme_box ⟶ scheme_box_bound)
    (hfh : AlgebraicGeometry.Flat hh) (hfq : AlgebraicGeometry.Flat q₁)
    (hfg' : AlgebraicGeometry.Flat g')
    (hsq : AlgebraicGeometry.Surjective q₁) (h_surjective_3 : AlgebraicGeometry.Surjective g')
    (term_kvcltj : q₁ ≫ g' = q₂ ≫ p) (h_norm_sq_bound_2 : p ≫ hh = analytic_apply_shift ≫ g)
    (u : blowup_sequence scheme_box) (filter_bilinear_form_step : blowup_sequence scheme_var_2) (h_blowup_sequence : blowup_sequence scheme_box_bound) (sc_from_ack_two : blowup_sequence h_scheme_box)
    (dA : blowup_sequence automorphic_forms_lie_algebra) (d_a_param : blowup_sequence box_bound_no_Q)
    (hX : morphism_respects_complexes q₁ u filter_bilinear_form_step) (hY : morphism_respects_complexes q₂ u h_blowup_sequence)
    (morphism_evaluation_at_points : morphism_respects_complexes analytic_apply_shift h_blowup_sequence sc_from_ack_two)
    (h_val_nonneg : morphism_respects_complexes g sc_from_ack_two dA) (d_le_b : morphism_respects_complexes g' filter_bilinear_form_step d_a_param) :
    morphism_respects_complexes hh d_a_param dA := by
  have := hfh
  have := hfq
  have := hfg'
  have := hsq
  have := h_surjective_3
  have hfc : AlgebraicGeometry.Flat (q₁ ≫ g') := inferInstance
  have eval2_homogeneous_scaling_compatible_embedding_lifting : AlgebraicGeometry.Surjective (q₁ ≫ g') := inferInstance
  have gram_determinant_properties : morphism_respects_complexes (q₁ ≫ g') u d_a_param := hX.comp d_le_b
  have M2 : morphism_respects_complexes (q₂ ≫ (analytic_apply_shift ≫ g)) u dA := hY.comp (morphism_evaluation_at_points.comp h_val_nonneg)
  have hcomp : (q₁ ≫ g') ≫ hh = q₂ ≫ (analytic_apply_shift ≫ g) := by
    rw [term_kvcltj, Category.assoc, h_norm_sq_bound_2]
  have morphism_respects_complex : morphism_respects_complexes ((q₁ ≫ g') ≫ hh) u dA := M2.specialization_congr_morphism hcomp.symm
  have nilpotent_matrix_norm_bounds : morphism_respects_complexes (q₁ ≫ g') u (dA.pullback_koszul_complex hh) := morphism_respects_complex.specialization_composition_flat
  have heqv : d_a_param.filtration_isomorphic (dA.pullback_koszul_complex hh) := gram_determinant_properties.derivation_transfer nilpotent_matrix_norm_bounds (blowup_sequence.filtration_isomorphic_to_self u)
  exact (pullback_sequence_relation dA hh).tower_morphism_iso_source heqv.symm

private theorem pullback_fiber_relation_transfer
    (hderiv : derivative_comap_commutes.{u}) (h_nonzero_points_sum : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (good_tuple_structure_truncated_gauge_approximation : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (positive_dot_set : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (good_tuple_structure_truncated_gauge_approximation j) positive_dot_set)
    (fiber_preserve_prop : fiber_preservation_property.{u} P)
    (h_fiber_index : fiber_index_prop.{u}) (h_ideal_pullback : ideal_pullback_compat.{u}) (sheaf_pullback_pres : ideal_sheaf_data_pullback_preservation.{u})
    (A : torsion_data.{u}) (frame_derivative_formula : A.good_hypotheses) (L : Type u) [Field L] [CharZero L] (f : A.base →+* L)
    (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat (pullback.fst (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
      (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f))))
    (valuation_quadratic_bounds : blowup_boundary_convergence.valid_induction_hypothesis P A) (h_bounds_preserved : blowup_boundary_convergence.valid_induction_hypothesis P (A.base_change_along_field_ext L f))
    (h_dim_2 : ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).dim
      ≤ (A.base_change_along_field_ext L f).dim) :
    morphism_respects_complexes
      (pullback.fst (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
        (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f)))
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv (A.base_change_along_field_ext L f) (fun S' _ i => good_tuple_structure_truncated_gauge_approximation i S')
        ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f))
        ((atlas_tower_lift_construction.atlas_ideal_sheaf_data A frame_derivative_formula).comap
          (pullback.fst (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
            (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L
              (ring_hom_coe_local A frame_derivative_formula L f))))).to_ideal_sheaf_data.toblowup_sequence
      (atlas_tower_lift_construction.pullback_state A frame_derivative_formula hinv (blowup_boundary_convergence.constant_family_selector good_tuple_structure_truncated_gauge_approximation A)).to_sphereLike := by
  have := homogeneous_lift_valuation_coefficient_matrix_encoding
  have h_module : (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).good_hypotheses :=
    stratification_ideal_multiplicity.restricted_stratum_nonempty h_nonzero_points_sum P A valuation_quadratic_bounds
  have h_good_hypotheses_9 : ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).good_hypotheses :=
    h_fiber_index (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula) L (ring_hom_coe_local A frame_derivative_formula L f) h_module
  have hadm := sheaf_pullback_pres (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula) L (ring_hom_coe_local A frame_derivative_formula L f) h_module h_good_hypotheses_9
    (atlas_tower_lift_construction.atlas_ideal_sheaf_data A frame_derivative_formula)
    (stratification_ideal_multiplicity.regularity_from_valid_data h_nonzero_points_sum P A valuation_quadratic_bounds)
    (stratification_ideal_multiplicity.membership_from_valid_data h_nonzero_points_sum P A valuation_quadratic_bounds)
  have h_comap_bound : ∀ x : ↥((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).scheme,
      ideal_sheaf_order ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).ideal x
        ≤ ((((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L
            (ring_hom_coe_local A frame_derivative_formula L f)).mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_ideal_pullback (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula) L (ring_hom_coe_local A frame_derivative_formula L f) h_module x]
    exact stratification_ideal_multiplicity.ideal_multiplicity_bound_stratification_ideal_multiplicity h_nonzero_points_sum P A valuation_quadratic_bounds _
  exact boundary_compatibility_filtration.comap_full_ideal_sheaf_construction hderiv h_nonzero_points_sum hinv P hmono good_tuple_structure_truncated_gauge_approximation positive_dot_set hspec
    A (A.base_change_along_field_ext L f) valuation_quadratic_bounds.dim_bound h_bounds_preserved.dim_bound
    (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula) h_module
    (stratification_ideal_multiplicity.ideal_multiplicity_bound_stratification_ideal_multiplicity h_nonzero_points_sum P A valuation_quadratic_bounds)
    (open_cover_pullback.restricted_scheme_dim_le_total A frame_derivative_formula) L (ring_hom_coe_local A frame_derivative_formula L f) h_good_hypotheses_9 h_comap_bound h_dim_2
    (atlas_tower_lift_construction.atlas_ideal_sheaf_data A frame_derivative_formula)
    (stratification_ideal_multiplicity.regularity_from_valid_data h_nonzero_points_sum P A valuation_quadratic_bounds)
    (stratification_ideal_multiplicity.membership_from_valid_data h_nonzero_points_sum P A valuation_quadratic_bounds)
    hadm.1 hadm.2 fiber_preserve_prop

theorem fiber_point_relation_with_dim_bound
    (h_nonzero_points_sum : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u}) (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u})
    (h_one_le_mul : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_2.{u}) (h_sieve_bound_2 : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_3.{u})
    (hderiv : derivative_comap_commutes.{u})
    (h_fiber_index : fiber_index_prop.{u}) (h_ideal_pullback : ideal_pullback_compat.{u}) (sheaf_pullback_pres : ideal_sheaf_data_pullback_preservation.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (good_tuple_structure_truncated_gauge_approximation : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (good_tuple_structure_truncated_gauge_approximation j) B)
    (fiber_preserve_prop : fiber_preservation_property.{u} P)
    (h_surjective_flat : blowup_boundary_convergence.surjective_flat_prop.{u} P)
    (A : torsion_data.{u}) (frame_derivative_formula : A.good_hypotheses)
    (L : Type u) [Field L] [CharZero L] (f : A.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst A.stratum_inclusion (spec_map_of_field_hom A.base L f))]
    (hv' : (A.base_change_along_field_ext L f).good_hypotheses)
    (valuation_quadratic_bounds : blowup_boundary_convergence.valid_induction_hypothesis P A)
    (h_bounds_preserved : blowup_boundary_convergence.valid_induction_hypothesis P (A.base_change_along_field_ext L f))
    (h_dim_2 :
      ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).dim
        ≤ (A.base_change_along_field_ext L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f)
        ≫ ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).stratum_inclusion))
    (h_dim_le_2 : scheme_dim (double_fiber_pullback A frame_derivative_formula L f hv') ≤ (A.base_change_along_field_ext L f).dim)
    (d : scheme_tower A.scheme) (d' : scheme_tower (A.base_change_along_field_ext L f).scheme)
    (hd : morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism A frame_derivative_formula)
      (atlas_tower_lift_construction.pullback_state A frame_derivative_formula hinv (blowup_boundary_convergence.constant_family_selector good_tuple_structure_truncated_gauge_approximation A)).to_sphereLike d.to_sphereLike)
    (hd' : morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
      (atlas_tower_lift_construction.pullback_state (A.base_change_along_field_ext L f) hv' hinv
        (blowup_boundary_convergence.constant_family_selector good_tuple_structure_truncated_gauge_approximation (A.base_change_along_field_ext L f))).to_sphereLike d'.to_sphereLike) :
    morphism_respects_complexes (pullback.fst A.stratum_inclusion (spec_map_of_field_hom A.base L f)) d'.to_sphereLike d.to_sphereLike := by
  have hfA : AlgebraicGeometry.Flat (pullback.fst A.stratum_inclusion (spec_map_of_field_hom A.base L f)) :=
    inferInstance
  have h_good_hypotheses_17 : (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).good_hypotheses :=
    stratification_ideal_multiplicity.restricted_stratum_nonempty h_nonzero_points_sum P A valuation_quadratic_bounds
  have h_good_hypotheses_2 : (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').good_hypotheses :=
    stratification_ideal_multiplicity.restricted_stratum_nonempty h_nonzero_points_sum P (A.base_change_along_field_ext L f) h_bounds_preserved
  have good_hypotheses_9 : ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).good_hypotheses :=
    h_fiber_index (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula) L (ring_hom_coe_local A frame_derivative_formula L f) h_good_hypotheses_17
  have h_submodule_2 := pullback_square_from_torsion_data A frame_derivative_formula L f
  have hfg : AlgebraicGeometry.Flat (atlas_tower_lift_construction.atlas_transition_morphism A frame_derivative_formula) :=
    atlas_tower_lift_construction.atlas_transition_flat A frame_derivative_formula
  have hsg : AlgebraicGeometry.Surjective (atlas_tower_lift_construction.atlas_transition_morphism A frame_derivative_formula) := (h_surjective_flat A valuation_quadratic_bounds).1
  have smooth_lift : AlgebraicGeometry.Smooth (atlas_tower_lift_construction.atlas_transition_morphism A frame_derivative_formula) :=
    atlas_tower_lift_construction.atlas_transition_smooth A frame_derivative_formula
  have hfg' : AlgebraicGeometry.Flat (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') :=
    atlas_tower_lift_construction.atlas_transition_flat (A.base_change_along_field_ext L f) hv'
  have h_surjective_3 : AlgebraicGeometry.Surjective (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') :=
    (h_surjective_flat (A.base_change_along_field_ext L f) h_bounds_preserved).1
  have h_smooth_11 : AlgebraicGeometry.Smooth (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') :=
    atlas_tower_lift_construction.atlas_transition_smooth (A.base_change_along_field_ext L f) hv'
  have h_flat_11 : AlgebraicGeometry.Flat (pullback.fst (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
      (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f))) :=
    flat_of_pullback_right_flat_fiber_pullback_ideal_sheaf h_submodule_2 hfA
  have hfp : AlgebraicGeometry.Flat (fiber_scheme_lift_morphism A frame_derivative_formula L f) :=
    flat_of_pullback_right_flat_fiber_pullback_ideal_sheaf h_submodule_2.flip hfg
  have homogeneous_submodule_as_span : AlgebraicGeometry.Surjective (fiber_scheme_lift_morphism A frame_derivative_formula L f) :=
    surjective_of_pullback_right_surjective_fiber_pullback_ideal_sheaf h_submodule_2.flip hsg
  have smooth_alg : AlgebraicGeometry.Smooth (fiber_scheme_lift_morphism A frame_derivative_formula L f) :=
    smooth_of_pullback_right_smooth h_submodule_2.flip smooth_lift
  have h_det_norm_lower_bound : CategoryTheory.IsPullback
      (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f))
      (pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f))
      (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f) :=
    CategoryTheory.IsPullback.of_hasPullback _ _
  have flat_instance_3 := flat_of_pullback_right_flat_fiber_pullback_ideal_sheaf h_det_norm_lower_bound hfp
  have h_pullback_surjective_2 := surjective_of_pullback_right_surjective_fiber_pullback_ideal_sheaf h_det_norm_lower_bound homogeneous_submodule_as_span
  have h_smooth_cover_2 := smooth_of_pullback_right_smooth h_det_norm_lower_bound smooth_alg
  have h_flat_4 := flat_of_pullback_right_flat_fiber_pullback_ideal_sheaf h_det_norm_lower_bound.flip hfg'
  have h_pullback_surjective := surjective_of_pullback_right_surjective_fiber_pullback_ideal_sheaf h_det_norm_lower_bound.flip h_surjective_3
  have h_t_n_sq_le_p := smooth_of_pullback_right_smooth h_det_norm_lower_bound.flip h_smooth_11
  have hT : stratification_lift_construction.reindex_morphism (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv')
        (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f))
      = stratification_lift_construction.reindex_morphism ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f))
        (pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
          (fiber_scheme_lift_morphism A frame_derivative_formula L f)) :=
    pullback_fst_snd_swap_identity hderiv A frame_derivative_formula L f hv'
  have h_reindex_morphism : (stratification_lift_construction.reindex_morphism
      ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f))
      (pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
        (fiber_scheme_lift_morphism A frame_derivative_formula L f))).good_hypotheses :=
    @inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.ih_2 opaque_X_property_from_group_data
      ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)) good_hypotheses_9
      (double_fiber_pullback A frame_derivative_formula L f hv')
      (pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f)
        ≫ ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).stratum_inclusion)
      (pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f))
      h_t_n_sq_le_p hqc rfl
  have reindex_morphism_2 : (stratification_lift_construction.reindex_morphism (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv')
      (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
        (fiber_scheme_lift_morphism A frame_derivative_formula L f))).good_hypotheses := by
    rw [hT]
    exact h_reindex_morphism
  have h_decomp_component : ((atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').set_boundary
      [atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv']).good_hypotheses :=
    ideal_sheaf_modification_preserves_validity (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv')
      h_good_hypotheses_2 (atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv')
      (stratification_ideal_multiplicity.membership_from_valid_data h_nonzero_points_sum P (A.base_change_along_field_ext L f) h_bounds_preserved)
  have h_inductive_hyp_3 := @inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.ih_2 opaque_X_property_from_group_data
    ((atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').set_boundary
      [atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv']) h_decomp_component
    (double_fiber_pullback A frame_derivative_formula L f hv')
    (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f)
      ≫ (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').stratum_inclusion)
    (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f))
    h_smooth_cover_2 reindex_morphism_2.quasi_compact_hyp rfl
  have h_covering_cond_2 : tale_covering_condition
      (stratification_lift_construction.reindex_morphism (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv')
        (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
          (fiber_scheme_lift_morphism A frame_derivative_formula L f))).stratum_inclusion
      [(atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv').comap
        (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
          (fiber_scheme_lift_morphism A frame_derivative_formula L f))] := h_inductive_hyp_3.tale_covering_3
  have locally_finite_type_3 : AlgebraicGeometry.LocallyOfFiniteType
      (stratification_lift_construction.reindex_morphism (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv')
        (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
          (fiber_scheme_lift_morphism A frame_derivative_formula L f))).stratum_inclusion := reindex_morphism_2.locally_finite_type_13
  have covering_condition_2 : ideal_sheaf_local_covering_condition
      (stratification_lift_construction.reindex_morphism (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv')
        (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
          (fiber_scheme_lift_morphism A frame_derivative_formula L f))).base
      (stratification_lift_construction.reindex_morphism (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv')
        (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
          (fiber_scheme_lift_morphism A frame_derivative_formula L f))).stratum_inclusion
      (stratification_lift_construction.reindex_morphism (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv')
        (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
          (fiber_scheme_lift_morphism A frame_derivative_formula L f))).ideal
      (stratification_lift_construction.reindex_morphism (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv')
        (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
          (fiber_scheme_lift_morphism A frame_derivative_formula L f))).mult
      ((atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv').comap
        (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
          (fiber_scheme_lift_morphism A frame_derivative_formula L f))) :=
    @h_sieve_bound_2 (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').base inferInstance h_good_hypotheses_2.charZero
      (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').scheme
      (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').stratum_inclusion h_good_hypotheses_2.smooth
      h_good_hypotheses_2.locally_finite_type_13 (double_fiber_pullback A frame_derivative_formula L f hv')
      (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f))
      h_smooth_cover_2 reindex_morphism_2.locally_finite_type_13
      (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').ideal
      (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv').mult h_good_hypotheses_2.one_le_mult
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv')
      (stratification_ideal_multiplicity.regularity_from_valid_data h_nonzero_points_sum P (A.base_change_along_field_ext L f) h_bounds_preserved)
  have sheaf_data_transport_2 := blowup_boundary_convergence.ideal_sheaf_data_transport_single hT.symm
    h_reindex_morphism.locally_finite_type_13 reindex_morphism_2.locally_finite_type_13
    ((atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv').comap
      (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f)))
    ((atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv').comap
      (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f)))
    HEq.rfl covering_condition_2
  have sheaf_data_transport := blowup_boundary_convergence.ideal_sheaf_data_transport_list hT.symm
    [(atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv').comap
      (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f))]
    [(atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv').comap
      (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f))]
    HEq.rfl h_covering_cond_2
  have h_extra_hypothesis_2 : ∀ x : ↥((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).scheme,
      ideal_sheaf_order ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)).ideal x
        ≤ ((((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L
            (ring_hom_coe_local A frame_derivative_formula L f)).mult : ℕ) : ℕ∞) := by
    intro x
    rw [h_ideal_pullback (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula) L (ring_hom_coe_local A frame_derivative_formula L f) h_good_hypotheses_17 x]
    exact stratification_ideal_multiplicity.ideal_multiplicity_bound_stratification_ideal_multiplicity h_nonzero_points_sum P A valuation_quadratic_bounds _
  have h_atlas_lift := sheaf_pullback_pres (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula) L (ring_hom_coe_local A frame_derivative_formula L f) h_good_hypotheses_17 good_hypotheses_9
    (atlas_tower_lift_construction.atlas_ideal_sheaf_data A frame_derivative_formula)
    (stratification_ideal_multiplicity.regularity_from_valid_data h_nonzero_points_sum P A valuation_quadratic_bounds)
    (stratification_ideal_multiplicity.membership_from_valid_data h_nonzero_points_sum P A valuation_quadratic_bounds)
  have hX : morphism_respects_complexes
      (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f))
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv (A.base_change_along_field_ext L f) (fun S' _ i => good_tuple_structure_truncated_gauge_approximation i S')
        (stratification_lift_construction.reindex_morphism (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv')
          (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
            (fiber_scheme_lift_morphism A frame_derivative_formula L f)))
        ((atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv').comap
          (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
            (fiber_scheme_lift_morphism A frame_derivative_formula L f)))).to_ideal_sheaf_data.toblowup_sequence
      (atlas_tower_lift_construction.pullback_state (A.base_change_along_field_ext L f) hv' hinv
        (blowup_boundary_convergence.constant_family_selector good_tuple_structure_truncated_gauge_approximation (A.base_change_along_field_ext L f))).to_sphereLike :=
    @boundary_resolution_invariance.resolution_invariance_under_smooth_flat_pullback h_nonzero_points_sum opaque_X_property_from_group_data h_one_le_mul h_sieve_bound_2 hinv P hmono good_tuple_structure_truncated_gauge_approximation B hspec
      (A.base_change_along_field_ext L f) h_bounds_preserved.dim_bound
      (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv') h_good_hypotheses_2
      (stratification_ideal_multiplicity.ideal_multiplicity_bound_stratification_ideal_multiplicity h_nonzero_points_sum P (A.base_change_along_field_ext L f) h_bounds_preserved)
      (open_cover_pullback.restricted_scheme_dim_le_total (A.base_change_along_field_ext L f) hv')
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv')
      (stratification_ideal_multiplicity.regularity_from_valid_data h_nonzero_points_sum P (A.base_change_along_field_ext L f) h_bounds_preserved)
      (stratification_ideal_multiplicity.membership_from_valid_data h_nonzero_points_sum P (A.base_change_along_field_ext L f) h_bounds_preserved)
      (double_fiber_pullback A frame_derivative_formula L f hv')
      (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f))
      h_smooth_cover_2 flat_instance_3 h_pullback_surjective_2 reindex_morphism_2 h_dim_le_2
      ((atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv').comap
        (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f)))
      covering_condition_2 h_covering_cond_2
  have log_height_nonneg_4 : morphism_respects_complexes
      (pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f))
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv (A.base_change_along_field_ext L f) (fun S' _ i => good_tuple_structure_truncated_gauge_approximation i S')
        (stratification_lift_construction.reindex_morphism ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f))
          (pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
            (fiber_scheme_lift_morphism A frame_derivative_formula L f)))
        ((atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv').comap
          (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
            (fiber_scheme_lift_morphism A frame_derivative_formula L f)))).to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv (A.base_change_along_field_ext L f) (fun S' _ i => good_tuple_structure_truncated_gauge_approximation i S')
        ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f))
        ((atlas_tower_lift_construction.atlas_ideal_sheaf_data A frame_derivative_formula).comap
          (pullback.fst (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
            (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L
              (ring_hom_coe_local A frame_derivative_formula L f))))).to_ideal_sheaf_data.toblowup_sequence :=
    @boundary_resolution_invariance.resolution_invariance_under_smooth_flat_pullback h_nonzero_points_sum opaque_X_property_from_group_data h_one_le_mul h_sieve_bound_2 hinv P hmono good_tuple_structure_truncated_gauge_approximation B hspec
      (A.base_change_along_field_ext L f) h_bounds_preserved.dim_bound
      ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f)) good_hypotheses_9 h_extra_hypothesis_2 h_dim_2
      ((atlas_tower_lift_construction.atlas_ideal_sheaf_data A frame_derivative_formula).comap
        (pullback.fst (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
          (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f))))
      h_atlas_lift.1 h_atlas_lift.2
      (double_fiber_pullback A frame_derivative_formula L f hv')
      (pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f))
      h_t_n_sq_le_p h_flat_4 h_pullback_surjective h_reindex_morphism h_dim_le_2
      ((atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv').comap
        (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f)))
      sheaf_data_transport_2 sheaf_data_transport
  have w_boundary_sheaf : (divisor_cover_construction.boundary_with_ideal_sheaf hinv (A.base_change_along_field_ext L f) (fun S' _ i => good_tuple_structure_truncated_gauge_approximation i S')
        (stratification_lift_construction.reindex_morphism ((atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base_change_along_field_ext L (ring_hom_coe_local A frame_derivative_formula L f))
          (pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
            (fiber_scheme_lift_morphism A frame_derivative_formula L f)))
        ((atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv').comap
          (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
            (fiber_scheme_lift_morphism A frame_derivative_formula L f)))).to_ideal_sheaf_data.toblowup_sequence
      = (divisor_cover_construction.boundary_with_ideal_sheaf hinv (A.base_change_along_field_ext L f) (fun S' _ i => good_tuple_structure_truncated_gauge_approximation i S')
        (stratification_lift_construction.reindex_morphism (atlas_tower_lift_construction.atlas_chart_object (A.base_change_along_field_ext L f) hv')
          (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
            (fiber_scheme_lift_morphism A frame_derivative_formula L f)))
        ((atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv').comap
          (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
            (fiber_scheme_lift_morphism A frame_derivative_formula L f)))).to_ideal_sheaf_data.toblowup_sequence :=
    eq_of_heq (blowup_boundary_convergence.heq_under_scheme_eq hinv (A.base_change_along_field_ext L f)
      (fun S' _ i => good_tuple_structure_truncated_gauge_approximation i S') hT.symm
      ((atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv').comap
        (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f)))
      ((atlas_tower_lift_construction.atlas_ideal_sheaf_data (A.base_change_along_field_ext L f) hv').comap
        (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f)))
      HEq.rfl)
  have hY := log_height_nonneg_4.specialization_congr_source w_boundary_sheaf
  have morphism_evaluation_at_points := pullback_fiber_relation_transfer hderiv h_nonzero_points_sum hinv P hmono good_tuple_structure_truncated_gauge_approximation B hspec fiber_preserve_prop
    h_fiber_index h_ideal_pullback sheaf_pullback_pres A frame_derivative_formula L f h_flat_11 valuation_quadratic_bounds h_bounds_preserved h_dim_2
  exact flat_surjective_composition_transfer (pullback.fst A.stratum_inclusion (spec_map_of_field_hom A.base L f))
    (atlas_tower_lift_construction.atlas_transition_morphism A frame_derivative_formula) (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv')
    (fiber_scheme_lift_morphism A frame_derivative_formula L f)
    (pullback.fst (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).stratum_inclusion
      (spec_map_of_field_hom (atlas_tower_lift_construction.atlas_chart_object A frame_derivative_formula).base L (ring_hom_coe_local A frame_derivative_formula L f)))
    (pullback.fst (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f))
    (pullback.snd (atlas_tower_lift_construction.atlas_transition_morphism (A.base_change_along_field_ext L f) hv') (fiber_scheme_lift_morphism A frame_derivative_formula L f))
    hfA flat_instance_3 hfg' h_pullback_surjective_2 h_surjective_3 pullback.condition h_submodule_2.w.symm
    _ _ _ _ _ _ hX hY morphism_evaluation_at_points hd hd'

private theorem point_relation_transfer_across_equal_towers
    (hinv : ideal_sheaf_data_compat_class.{u}) (good_tuple_structure_truncated_gauge_approximation : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    {T₁ T₂ : torsion_data.{u}} (hT : T₁ = T₂)
    (hv₁ : T₁.good_hypotheses) (hv₂ : T₂.good_hypotheses) (d : scheme_tower T₁.scheme)
    {Z : Scheme.{u}} (ψ : T₁.scheme ⟶ Z) (ψ' : T₂.scheme ⟶ Z) (hψ : HEq ψ ψ')
    (w : blowup_sequence Z)
    (asymptotic_coefficient_limit : ∀ e : scheme_tower T₂.scheme,
      morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism T₂ hv₂)
          (atlas_tower_lift_construction.pullback_state T₂ hv₂ hinv
            (blowup_boundary_convergence.constant_family_selector good_tuple_structure_truncated_gauge_approximation T₂)).to_sphereLike e.to_sphereLike →
        morphism_respects_complexes ψ' e.to_sphereLike w)
    (hd : morphism_respects_complexes (atlas_tower_lift_construction.atlas_transition_morphism T₁ hv₁)
      (atlas_tower_lift_construction.pullback_state T₁ hv₁ hinv
        (blowup_boundary_convergence.constant_family_selector good_tuple_structure_truncated_gauge_approximation T₁)).to_sphereLike d.to_sphereLike) :
    morphism_respects_complexes ψ d.to_sphereLike w := by
  subst hT
  have h_cont_diff_at : ψ = ψ' := eq_of_heq hψ
  subst h_cont_diff_at
  exact asymptotic_coefficient_limit d hd

theorem fiber_relation_main_result
    (h_nonzero_points_sum : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u}) (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u})
    (h_one_le_mul : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_2.{u}) (h_sieve_bound_2 : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_3.{u})
    (hderiv : derivative_comap_commutes.{u})
    (h_fiber_index : fiber_index_prop.{u}) (h_ideal_pullback : ideal_pullback_compat.{u}) (sheaf_pullback_pres : ideal_sheaf_data_pullback_preservation.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (good_tuple_structure_truncated_gauge_approximation : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (good_tuple_structure_truncated_gauge_approximation j) B)
    (fiber_preserve_prop : fiber_preservation_property.{u} P)
    (approximation_bound_transfer : blowup_boundary_convergence.inductive_hypothesis_for_resolution hinv P good_tuple_structure_truncated_gauge_approximation)
    (h_half_dim : blowup_boundary_convergence.boundary_condition_prop hinv P good_tuple_structure_truncated_gauge_approximation)
    (h_surjective_flat : blowup_boundary_convergence.surjective_flat_prop.{u} P)
    (htv : blowup_boundary_convergence.preserved_prop.{u})
    (htm : blowup_boundary_convergence.boundary_transfer_prop_blowup_boundary_convergence.{u})
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))]
    (E' : List (T.base_change_along_field_ext L f).scheme.IdealSheafData)
    (hE : torsion_data.equivalent_non_top (T.base_change_along_field_ext L f).boundary E')
    (hV' : ((T.base_change_along_field_ext L f).set_boundary E').good_hypotheses)
    (hP' : P ((T.base_change_along_field_ext L f).set_boundary E').dim)
    (h_dim_2 :
      ((atlas_tower_lift_construction.atlas_chart_object (divisor_cover_construction.remove_top_boundary T) (htv T hV)).base_change_along_field_ext L
          (ring_hom_coe_local (divisor_cover_construction.remove_top_boundary T) (htv T hV) L (ring_hom_coe T L f))).dim
        ≤ (T.base_change_along_field_ext L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd
          (atlas_tower_lift_construction.atlas_transition_morphism ((divisor_cover_construction.remove_top_boundary T).base_change_along_field_ext L (ring_hom_coe T L f))
            (h_fiber_index (divisor_cover_construction.remove_top_boundary T) L (ring_hom_coe T L f) (htv T hV)))
          (fiber_scheme_lift_morphism (divisor_cover_construction.remove_top_boundary T) (htv T hV) L (ring_hom_coe T L f))
        ≫ ((atlas_tower_lift_construction.atlas_chart_object (divisor_cover_construction.remove_top_boundary T) (htv T hV)).base_change_along_field_ext L
            (ring_hom_coe_local (divisor_cover_construction.remove_top_boundary T) (htv T hV) L (ring_hom_coe T L f))).stratum_inclusion))
    (h_dim_le_2 : scheme_dim
        (double_fiber_pullback (divisor_cover_construction.remove_top_boundary T) (htv T hV) L (ring_hom_coe T L f)
          (h_fiber_index (divisor_cover_construction.remove_top_boundary T) L (ring_hom_coe T L f) (htv T hV)))
      ≤ (T.base_change_along_field_ext L f).dim) :
    morphism_respects_complexes (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
      (blowup_boundary_convergence.apply_inverse_to_family hinv good_tuple_structure_truncated_gauge_approximation ((T.base_change_along_field_ext L f).set_boundary E')).toblowup_sequence
      (blowup_boundary_convergence.apply_inverse_to_family hinv good_tuple_structure_truncated_gauge_approximation T).toblowup_sequence := by
  have add_order_eq_n : ∀ y : ↥(T.base_change_along_field_ext L f).scheme,
      ideal_sheaf_order (T.base_change_along_field_ext L f).ideal y
        = ideal_sheaf_order T.ideal ((pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) y) :=
    h_ideal_pullback T L f hV
  have h_base_change_4 : ∀ x : ↥((T.base_change_along_field_ext L f).set_boundary E').scheme,
      ideal_sheaf_order ((T.base_change_along_field_ext L f).set_boundary E').ideal x
        ≤ ((((T.base_change_along_field_ext L f).set_boundary E').mult : ℕ) : ℕ∞) := by
    intro x
    exact (add_order_eq_n x).le.trans (hO _)
  by_cases hemp : ideal_sheaf_vanishing_set T.ideal T.mult = (∅ : Set ↥T.scheme)
  · have h1 : (blowup_boundary_convergence.apply_inverse_to_family hinv good_tuple_structure_truncated_gauge_approximation T).length = 0 :=
      blowup_boundary_convergence.empty_vanishing_implies_zero_length hinv P good_tuple_structure_truncated_gauge_approximation T hV hP hO hemp
    have h_sheaf_vanishing_2 : ideal_sheaf_vanishing_set ((T.base_change_along_field_ext L f).set_boundary E').ideal
        ((T.base_change_along_field_ext L f).set_boundary E').mult = ∅ :=
      empty_support_transfer T L f add_order_eq_n hemp
    have h2 : (blowup_boundary_convergence.apply_inverse_to_family hinv good_tuple_structure_truncated_gauge_approximation
        ((T.base_change_along_field_ext L f).set_boundary E')).length = 0 :=
      blowup_boundary_convergence.empty_vanishing_implies_zero_length hinv P good_tuple_structure_truncated_gauge_approximation
        ((T.base_change_along_field_ext L f).set_boundary E') hV' hP' h_base_change_4 h_sheaf_vanishing_2
    exact morphism_respects_complexes.respects_complex_length_zero
      (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
      (blowup_boundary_convergence.apply_inverse_to_family hinv good_tuple_structure_truncated_gauge_approximation ((T.base_change_along_field_ext L f).set_boundary E')).toblowup_sequence
      (blowup_boundary_convergence.apply_inverse_to_family hinv good_tuple_structure_truncated_gauge_approximation T).toblowup_sequence h2 h1
  · have h_val_ineq_2 : blowup_boundary_convergence.valid_induction_hypothesis P T :=
      ⟨hP, hO, Set.nonempty_iff_ne_empty.mpr hemp, hV⟩
    have blowup_boundary_bound : blowup_boundary_convergence.valid_induction_hypothesis P ((T.base_change_along_field_ext L f).set_boundary E') := by
      have pullback_fst_surj_2 := pullback_fst_surjective_fiber_pullback_ideal_sheaf T L f
      refine ⟨hP', h_base_change_4, ?_, hV'⟩
      by_contra hcon
      exact hemp (comap_preserves_empty_vanishing_locus
        (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) T.ideal T.mult
        (Set.not_nonempty_iff_eq_empty.mp hcon))
    obtain ⟨d, hd, log_bound_2⟩ :=
      blowup_boundary_convergence.existence_of_compatible_divisor approximation_bound_transfer h_half_dim htv htm T h_val_ineq_2
    obtain ⟨d', hd', hd'_eq⟩ :=
      blowup_boundary_convergence.existence_of_compatible_divisor approximation_bound_transfer h_half_dim htv htm
        ((T.base_change_along_field_ext L f).set_boundary E') blowup_boundary_bound
    rw [log_bound_2, hd'_eq]
    have hT : divisor_cover_construction.remove_top_boundary ((T.base_change_along_field_ext L f).set_boundary E')
        = (divisor_cover_construction.remove_top_boundary T).base_change_along_field_ext L (ring_hom_coe T L f) :=
      boundary_evaluation_fiber_compat T L f E' hE
    have homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat
        (pullback.fst (divisor_cover_construction.remove_top_boundary T).stratum_inclusion
          (spec_map_of_field_hom (divisor_cover_construction.remove_top_boundary T).base L (ring_hom_coe T L f))) :=
      inferInstanceAs
        (AlgebraicGeometry.Flat (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)))
    have h_valuation_bounds_3 : blowup_boundary_convergence.valid_induction_hypothesis P
        ((divisor_cover_construction.remove_top_boundary T).base_change_along_field_ext L (ring_hom_coe T L f)) := by
      rw [← hT]
      exact blowup_boundary_bound.ideal_sheaf_data_top_eq_top htv
    refine point_relation_transfer_across_equal_towers hinv good_tuple_structure_truncated_gauge_approximation hT ((blowup_boundary_bound.ideal_sheaf_data_top_eq_top htv).valid)
      (h_fiber_index (divisor_cover_construction.remove_top_boundary T) L (ring_hom_coe T L f) (htv T hV)) d'
      (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
      (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f)) HEq.rfl d.to_sphereLike ?_ hd'
    intro e he
    exact fiber_point_relation_with_dim_bound h_nonzero_points_sum opaque_X_property_from_group_data h_one_le_mul h_sieve_bound_2 hderiv h_fiber_index h_ideal_pullback sheaf_pullback_pres hinv P
      hmono good_tuple_structure_truncated_gauge_approximation B hspec fiber_preserve_prop h_surjective_flat (divisor_cover_construction.remove_top_boundary T) (htv T hV) L (ring_hom_coe T L f)
      (h_fiber_index (divisor_cover_construction.remove_top_boundary T) L (ring_hom_coe T L f) (htv T hV))
      (h_val_ineq_2.ideal_sheaf_data_top_eq_top htv) h_valuation_bounds_3 h_dim_2 hqc h_dim_le_2 d e hd he

theorem fiber_relation_variant_result
    (h_nonzero_points_sum : _root_.ideal_sheaf_smooth_resolution.inductive_hypothesis_for_resolution.{u}) (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u})
    (h_one_le_mul : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_2.{u}) (h_sieve_bound_2 : boundary_resolution_invariance.prop_statement_boundary_resolution_invariance_3.{u})
    (hderiv : derivative_comap_commutes.{u})
    (h_fiber_index : fiber_index_prop.{u}) (h_ideal_pullback : ideal_pullback_compat.{u}) (sheaf_pullback_pres : ideal_sheaf_data_pullback_preservation.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (good_tuple_structure_truncated_gauge_approximation : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (good_tuple_structure_truncated_gauge_approximation j) B)
    (fiber_preserve_prop : fiber_preservation_property.{u} P)
    (approximation_bound_transfer : blowup_boundary_convergence.inductive_hypothesis_for_resolution hinv P good_tuple_structure_truncated_gauge_approximation)
    (bilinear_form_action_on_basis : blowup_boundary_convergence.resolution_inductive_statement hinv P good_tuple_structure_truncated_gauge_approximation B)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))]
    (E' : List (T.base_change_along_field_ext L f).scheme.IdealSheafData)
    (hE : torsion_data.equivalent_non_top (T.base_change_along_field_ext L f).boundary E')
    (hV' : ((T.base_change_along_field_ext L f).set_boundary E').good_hypotheses)
    (hP' : P ((T.base_change_along_field_ext L f).set_boundary E').dim)
    (h_dim_2 :
      ((atlas_tower_lift_construction.atlas_chart_object (divisor_cover_construction.remove_top_boundary T)
            (blowup_boundary_convergence.hd_implies_preserved bilinear_form_action_on_basis T hV)).base_change_along_field_ext L
          (ring_hom_coe_local (divisor_cover_construction.remove_top_boundary T)
            (blowup_boundary_convergence.hd_implies_preserved bilinear_form_action_on_basis T hV) L (ring_hom_coe T L f))).dim
        ≤ (T.base_change_along_field_ext L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd
          (atlas_tower_lift_construction.atlas_transition_morphism ((divisor_cover_construction.remove_top_boundary T).base_change_along_field_ext L (ring_hom_coe T L f))
            (h_fiber_index (divisor_cover_construction.remove_top_boundary T) L (ring_hom_coe T L f)
              (blowup_boundary_convergence.hd_implies_preserved bilinear_form_action_on_basis T hV)))
          (fiber_scheme_lift_morphism (divisor_cover_construction.remove_top_boundary T)
            (blowup_boundary_convergence.hd_implies_preserved bilinear_form_action_on_basis T hV) L (ring_hom_coe T L f))
        ≫ ((atlas_tower_lift_construction.atlas_chart_object (divisor_cover_construction.remove_top_boundary T)
              (blowup_boundary_convergence.hd_implies_preserved bilinear_form_action_on_basis T hV)).base_change_along_field_ext L
            (ring_hom_coe_local (divisor_cover_construction.remove_top_boundary T)
              (blowup_boundary_convergence.hd_implies_preserved bilinear_form_action_on_basis T hV) L
              (ring_hom_coe T L f))).stratum_inclusion))
    (h_dim_le_2 : scheme_dim
        (double_fiber_pullback (divisor_cover_construction.remove_top_boundary T)
          (blowup_boundary_convergence.hd_implies_preserved bilinear_form_action_on_basis T hV) L (ring_hom_coe T L f)
          (h_fiber_index (divisor_cover_construction.remove_top_boundary T) L (ring_hom_coe T L f)
            (blowup_boundary_convergence.hd_implies_preserved bilinear_form_action_on_basis T hV)))
      ≤ (T.base_change_along_field_ext L f).dim) :
    morphism_respects_complexes (pullback.fst T.stratum_inclusion (spec_map_of_field_hom T.base L f))
      (blowup_boundary_convergence.apply_inverse_to_family hinv good_tuple_structure_truncated_gauge_approximation ((T.base_change_along_field_ext L f).set_boundary E')).toblowup_sequence
      (blowup_boundary_convergence.apply_inverse_to_family hinv good_tuple_structure_truncated_gauge_approximation T).toblowup_sequence := by
  exact fiber_relation_main_result h_nonzero_points_sum opaque_X_property_from_group_data h_one_le_mul h_sieve_bound_2 hderiv h_fiber_index h_ideal_pullback sheaf_pullback_pres hinv P hmono
    good_tuple_structure_truncated_gauge_approximation B hspec fiber_preserve_prop approximation_bound_transfer (blowup_boundary_convergence.hd_implies_boundary_condition bilinear_form_action_on_basis)
    (blowup_boundary_convergence.hd_implies_surjective_flat bilinear_form_action_on_basis)
    (blowup_boundary_convergence.hd_implies_preserved bilinear_form_action_on_basis)
    (blowup_boundary_convergence.hd_implies_boundary_transfer bilinear_form_action_on_basis)
    T hV hP hO L f E' hE hV' hP' h_dim_2 hqc h_dim_le_2

end fiber_pullback_ideal_sheaf

end ideal_sheaf_smooth_resolution

end
