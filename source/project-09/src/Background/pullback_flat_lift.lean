import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.cosimplicial_transitions
import Background.flat_ideal_sheaf_pullback
import Background.ideal_sheaf_pullback_5
import Background.ideal_sheaf_localization
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace ideal_sheaf_smooth_resolution

abbrev pullback_fst_component {W Y : Scheme.{u}} (g : W ⟶ Y) (t : blowup_sequence W) (i : ℕ) : Scheme.{u} :=
  pullback (pullback.fst g g) (t.stratum_inclusion i)

abbrev pullback_snd_component {W Y : Scheme.{u}} (g : W ⟶ Y) (t : blowup_sequence W) (i : ℕ) : Scheme.{u} :=
  pullback (pullback.snd g g) (t.stratum_inclusion i)

private theorem flat_of_pullback_flat_snd {A B C D : Scheme.{u}} {p : A ⟶ B} {q : A ⟶ C}
    {f : B ⟶ D} {h : C ⟶ D} (H : IsPullback p q f h) [AlgebraicGeometry.Flat h] :
    AlgebraicGeometry.Flat p :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Flat) H.flip inferInstance

private theorem is_pullback_iso_left {P P' A B C : Scheme.{u}} {pf : P' ⟶ A} {substitution_hom : P' ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (H : IsPullback pf substitution_hom f g) (e : P ≅ P') :
    IsPullback (e.hom ≫ pf) (e.hom ≫ substitution_hom) f g := by
  have E : IsPullback e.hom (e.hom ≫ substitution_hom) substitution_hom (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  have h := E.paste_horiz H
  rwa [Category.id_comp] at h

theorem center_map_comap_eq_center {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : blowup_sequence W) (n : ℕ) {X : Scheme.{u}} (π : X ⟶ Y)
    (γ : t.blowup_sequence_term n ⟶ X) [AlgebraicGeometry.Flat γ] [AlgebraicGeometry.QuasiCompact γ]
    (hsq : IsPullback γ (t.stratum_inclusion n) π g)
    (e : pullback_fst_component g t n ≅ pullback_snd_component g t n)
    (cover_by_balls : ((t.center n).comap (pullback.snd (pullback.snd g g) (t.stratum_inclusion n))).comap e.hom
      = (t.center n).comap (pullback.snd (pullback.fst g g) (t.stratum_inclusion n)))
    (hbase : e.hom ≫ pullback.fst (pullback.snd g g) (t.stratum_inclusion n)
      = pullback.fst (pullback.fst g g) (t.stratum_inclusion n))
    (eq_composite : e.hom ≫ pullback.snd (pullback.snd g g) (t.stratum_inclusion n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.stratum_inclusion n) ≫ γ) :
    ((t.center n).map γ).comap γ = t.center n := by
  have h_is_pullback : IsPullback (e.hom ≫ pullback.snd (pullback.snd g g) (t.stratum_inclusion n))
      (pullback.fst (pullback.fst g g) (t.stratum_inclusion n)) (t.stratum_inclusion n) (pullback.snd g g) := by
    have h := is_pullback_iso_left
      (IsPullback.of_hasPullback (pullback.snd g g) (t.stratum_inclusion n)).flip e
    rwa [hbase] at h
  have growth_param_conditions := h_is_pullback.paste_vert (IsPullback.of_hasPullback g g).flip
  have h_nilpotent_2 : pullback.fst (pullback.fst g g) (t.stratum_inclusion n) ≫ pullback.fst g g
      = pullback.snd (pullback.fst g g) (t.stratum_inclusion n) ≫ t.stratum_inclusion n := pullback.condition
  rw [h_nilpotent_2, ← hsq.w] at growth_param_conditions
  have comm : (e.hom ≫ pullback.snd (pullback.snd g g) (t.stratum_inclusion n)) ≫ γ
      = pullback.snd (pullback.fst g g) (t.stratum_inclusion n) ≫ γ := by
    rw [Category.assoc]
    exact eq_composite
  have key : IsPullback (e.hom ≫ pullback.snd (pullback.snd g g) (t.stratum_inclusion n))
      (pullback.snd (pullback.fst g g) (t.stratum_inclusion n)) γ γ :=
    IsPullback.of_bot growth_param_conditions comm hsq
  refine ideal_map_comap_self_pullback_identity γ key (t.center n) ?_
  rw [Scheme.IdealSheafData.comap_comp]
  exact cover_by_balls

theorem exists_lift_next_level {W X : Scheme.{u}} {t : blowup_sequence W} {n : ℕ}
    (hn : n < t.length) {γ : t.blowup_sequence_term n ⟶ X} (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    ∃ q : t.blowup_sequence_term (n + 1) ⟶ ideal_sheaf_blowup ((t.center n).map γ),
      q ≫ ideal_sheaf_blowup.proj ((t.center n).map γ) = t.blowup_sequence_step n ≫ γ ∧
        IsPullback q (t.blowup_sequence_step n) (ideal_sheaf_blowup.proj ((t.center n).map γ)) γ := by
  have := homogeneous_lift_valuation_coefficient_matrix_encoding
  have h' : normalized_blowup (t.blowup_sequence_step n) (((t.center n).map γ).comap γ) := by
    rw [hc]
    exact t.cosimplicial_object_succ_center_commutative n hn
  exact (ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property ((t.center n).map γ)).flat_pullback_factorization γ h'

def lift_next_level {W X : Scheme.{u}} {t : blowup_sequence W} {n : ℕ}
    (hn : n < t.length) {γ : t.blowup_sequence_term n ⟶ X} (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    t.blowup_sequence_term (n + 1) ⟶ ideal_sheaf_blowup ((t.center n).map γ) :=
  (exists_lift_next_level hn homogeneous_lift_valuation_coefficient_matrix_encoding hc).choose

theorem lift_composes_correctly {W X : Scheme.{u}} {t : blowup_sequence W} {n : ℕ}
    (hn : n < t.length) {γ : t.blowup_sequence_term n ⟶ X} (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    lift_next_level hn homogeneous_lift_valuation_coefficient_matrix_encoding hc ≫ ideal_sheaf_blowup.proj ((t.center n).map γ) = t.blowup_sequence_step n ≫ γ :=
  (exists_lift_next_level hn homogeneous_lift_valuation_coefficient_matrix_encoding hc).choose_spec.1

theorem lift_forms_pullback {W X : Scheme.{u}} {t : blowup_sequence W} {n : ℕ}
    (hn : n < t.length) {γ : t.blowup_sequence_term n ⟶ X} (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n) :
    IsPullback (lift_next_level hn homogeneous_lift_valuation_coefficient_matrix_encoding hc) (t.blowup_sequence_step n)
      (ideal_sheaf_blowup.proj ((t.center n).map γ)) γ :=
  (exists_lift_next_level hn homogeneous_lift_valuation_coefficient_matrix_encoding hc).choose_spec.2

theorem lift_pullback_over_base {W Y X : Scheme.{u}} (g : W ⟶ Y) (t : blowup_sequence W)
    {n : ℕ} (hn : n < t.length) (π : X ⟶ Y) {γ : t.blowup_sequence_term n ⟶ X}
    (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat γ) (hc : ((t.center n).map γ).comap γ = t.center n)
    (hsq : IsPullback γ (t.stratum_inclusion n) π g) :
    IsPullback (lift_next_level hn homogeneous_lift_valuation_coefficient_matrix_encoding hc) (t.stratum_inclusion (n + 1))
      (ideal_sheaf_blowup.proj ((t.center n).map γ) ≫ π) g := by
  have h := (lift_forms_pullback hn homogeneous_lift_valuation_coefficient_matrix_encoding hc).paste_vert hsq
  rwa [← t.cosimplicial_object_succ_zeroth_map n] at h

theorem compatibility_of_isomorphisms_with_lift {W Y X : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : blowup_sequence W) {n : ℕ} (hn : n < t.length) (π : X ⟶ Y)
    {γ : t.blowup_sequence_term n ⟶ X} (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat γ)
    (hc : ((t.center n).map γ).comap γ = t.center n)
    (h_pullback_2 : IsPullback γ (t.stratum_inclusion n) π g)
    (e : pullback_fst_component g t n ≅ pullback_snd_component g t n)
    (e' : pullback_fst_component g t (n + 1) ≅ pullback_snd_component g t (n + 1))
    (hee : e'.hom ≫ t.pullback_stratum_map (pullback.snd g g) (Nat.le_succ n)
      = t.pullback_stratum_map (pullback.fst g g) (Nat.le_succ n) ≫ e.hom)
    (eq_composite : e.hom ≫ pullback.snd (pullback.snd g g) (t.stratum_inclusion n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.stratum_inclusion n) ≫ γ) :
    e'.hom ≫ pullback.snd (pullback.snd g g) (t.stratum_inclusion (n + 1)) ≫ lift_next_level hn homogeneous_lift_valuation_coefficient_matrix_encoding hc
      = pullback.snd (pullback.fst g g) (t.stratum_inclusion (n + 1)) ≫ lift_next_level hn homogeneous_lift_valuation_coefficient_matrix_encoding hc := by
  have := homogeneous_lift_valuation_coefficient_matrix_encoding
  have hfst : AlgebraicGeometry.Flat (pullback.fst g g) :=
    flat_of_pullback_flat_snd (IsPullback.of_hasPullback g g)
  have hdc : AlgebraicGeometry.Flat (lift_next_level hn homogeneous_lift_valuation_coefficient_matrix_encoding hc) :=
    flat_of_pullback_flat_snd (lift_forms_pullback hn homogeneous_lift_valuation_coefficient_matrix_encoding hc)
  have h_pullback_comp : pullback.snd (pullback.fst g g) (t.stratum_inclusion (n + 1)) ≫ t.blowup_sequence_step n
      = t.pullback_stratum_map (pullback.fst g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.fst g g) (t.stratum_inclusion n) :=
    (t.cosimplicial_object_pullback_snd_compat (pullback.fst g g) (Nat.le_succ n)).symm
  have h_pullback_4 : pullback.snd (pullback.snd g g) (t.stratum_inclusion (n + 1)) ≫ t.blowup_sequence_step n
      = t.pullback_stratum_map (pullback.snd g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.snd g g) (t.stratum_inclusion n) :=
    (t.cosimplicial_object_pullback_snd_compat (pullback.snd g g) (Nat.le_succ n)).symm
  have h_composite_eq : pullback.snd (pullback.fst g g) (t.stratum_inclusion (n + 1)) ≫ t.blowup_sequence_step n ≫ γ
      = t.pullback_stratum_map (pullback.fst g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.fst g g) (t.stratum_inclusion n) ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, h_pullback_comp]
  have h_composition : pullback.snd (pullback.snd g g) (t.stratum_inclusion (n + 1)) ≫ t.blowup_sequence_step n ≫ γ
      = t.pullback_stratum_map (pullback.snd g g) (Nat.le_succ n)
        ≫ pullback.snd (pullback.snd g g) (t.stratum_inclusion n) ≫ γ := by
    rw [← Category.assoc, ← Category.assoc, h_pullback_4]
  have hk : locally_principal_ideal (((t.center n).map γ).comap
      (pullback.snd (pullback.fst g g) (t.stratum_inclusion (n + 1)) ≫
        lift_next_level hn homogeneous_lift_valuation_coefficient_matrix_encoding hc ≫ ideal_sheaf_blowup.proj ((t.center n).map γ))) := by
    rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    exact locally_principal_ideal.flat_preserves_gen_generic
      (locally_principal_ideal.flat_preserves_gen_generic (ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property ((t.center n).map γ)).1
        (lift_next_level hn homogeneous_lift_valuation_coefficient_matrix_encoding hc)) _
  refine normalized_blowup.lifting_uniqueness_ideal_sheaf_smooth_resolution (ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property ((t.center n).map γ)) hk ?_ ?_
  · simp only [Category.assoc]
    rw [lift_composes_correctly hn homogeneous_lift_valuation_coefficient_matrix_encoding hc, h_composition, h_composite_eq, ← Category.assoc, hee,
      Category.assoc, eq_composite]
  · rw [Category.assoc]

structure blowup_square_data {W Y : Scheme.{u}} (g : W ⟶ Y) (t : blowup_sequence W) (n : ℕ)
    {X : Scheme.{u}} (π : X ⟶ Y) (γ : t.blowup_sequence_term n ⟶ X)
    (e' : pullback_fst_component g t (n + 1) ≅ pullback_snd_component g t (n + 1)) where
  total : Scheme.{u}
  total_to_y : total ⟶ Y
  down : total ⟶ X
  ideal_sheaf_data_def : X.IdealSheafData
  lift_morphism : t.blowup_sequence_term (n + 1) ⟶ total
  h_comap_eq_center : ideal_sheaf_data_def.comap γ = t.center n
  normalized_blowup_5 : normalized_blowup down ideal_sheaf_data_def
  one_sided_inverse_symmetry : lift_morphism ≫ down = t.blowup_sequence_step n ≫ γ
  is_pullback : IsPullback lift_morphism (t.blowup_sequence_step n) down γ
  h_is_pullback_5 : IsPullback lift_morphism (t.stratum_inclusion (n + 1)) total_to_y g
  blowup_field :
    e'.hom ≫ pullback.snd (pullback.snd g g) (t.stratum_inclusion (n + 1)) ≫ lift_morphism
      = pullback.snd (pullback.fst g g) (t.stratum_inclusion (n + 1)) ≫ lift_morphism
  term_wneqti : total_to_y = down ≫ π

def blowup_square_main_step {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : blowup_sequence W) {n : ℕ} (hn : n < t.length)
    {X : Scheme.{u}} (π : X ⟶ Y) (γ : t.blowup_sequence_term n ⟶ X)
    (hsq : IsPullback γ (t.stratum_inclusion n) π g)
    (e : pullback_fst_component g t n ≅ pullback_snd_component g t n)
    (e' : pullback_fst_component g t (n + 1) ≅ pullback_snd_component g t (n + 1))
    (hee : e'.hom ≫ t.pullback_stratum_map (pullback.snd g g) (Nat.le_succ n)
      = t.pullback_stratum_map (pullback.fst g g) (Nat.le_succ n) ≫ e.hom)
    (cover_by_balls : ((t.center n).comap (pullback.snd (pullback.snd g g) (t.stratum_inclusion n))).comap e.hom
      = (t.center n).comap (pullback.snd (pullback.fst g g) (t.stratum_inclusion n)))
    (hbase : e.hom ≫ pullback.fst (pullback.snd g g) (t.stratum_inclusion n)
      = pullback.fst (pullback.fst g g) (t.stratum_inclusion n))
    (eq_composite : e.hom ≫ pullback.snd (pullback.snd g g) (t.stratum_inclusion n) ≫ γ
      = pullback.snd (pullback.fst g g) (t.stratum_inclusion n) ≫ γ) :
    blowup_square_data g t n π γ e' :=
  haveI hfl : AlgebraicGeometry.Flat γ := flat_of_pullback_flat_snd hsq
  haveI quasi_compact_inst : AlgebraicGeometry.QuasiCompact γ := quasi_compact_pullback_desc hsq.flip
  have hc : ((t.center n).map γ).comap γ = t.center n :=
    center_map_comap_eq_center g t n π γ hsq e cover_by_balls hbase eq_composite
  { total := ideal_sheaf_blowup ((t.center n).map γ)
    total_to_y := ideal_sheaf_blowup.proj ((t.center n).map γ) ≫ π
    down := ideal_sheaf_blowup.proj ((t.center n).map γ)
    ideal_sheaf_data_def := (t.center n).map γ
    lift_morphism := lift_next_level hn hfl hc
    h_comap_eq_center := hc
    normalized_blowup_5 := ideal_sheaf_blowup.ideal_sheaf_blowup_proj_property ((t.center n).map γ)
    one_sided_inverse_symmetry := lift_composes_correctly hn hfl hc
    is_pullback := lift_forms_pullback hn hfl hc
    h_is_pullback_5 := lift_pullback_over_base g t hn π hfl hc hsq
    blowup_field := compatibility_of_isomorphisms_with_lift g t hn π hfl hc hsq e e' hee eq_composite
    term_wneqti := rfl }

end ideal_sheaf_smooth_resolution
