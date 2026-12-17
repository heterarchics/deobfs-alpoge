import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.filtration_nontrivial_index
import Background.cosimplicial_transitions
import Background.ideal_sheaf_support_5
import Background.single_step_resolution
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

namespace ideal_sheaf_smooth_resolution

def weak_morphism_implication {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : blowup_sequence X')
    (s : blowup_sequence X) : Prop :=
  ∃ (r : ℕ → ℕ) (e : ∀ i, i ≤ s'.length → (s'.blowup_sequence_term i ≅ pullback φ (s.stratum_inclusion (r i)))),
    (∀ i < s'.length, r i < s.length) ∧
    (∀ i j : ℕ, j ≤ s'.length → i < j → r i < r j) ∧
    r s'.length = s.length ∧
    (∀ i < s.length, (¬ ∃ j < s'.length, r j = i) →
      ¬ ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.stratum_inclusion i))).support) ∧
    (∀ (i : ℕ) (hi : i ≤ s'.length),
      (e i hi).hom ≫ pullback.fst φ (s.stratum_inclusion (r i)) = s'.stratum_inclusion i) ∧
    (∀ (i : ℕ) (hi : i < s'.length) (hr : r i ≤ r (i + 1)),
      s'.blowup_sequence_step i ≫ (e i (Nat.le_of_lt hi)).hom =
        (e (i + 1) (Nat.succ_le_of_lt hi)).hom ≫ s.pullback_stratum_map φ hr) ∧
    (∀ (i : ℕ) (hi : i < s'.length),
      s'.center i =
        (s.center (r i)).comap
          ((e i (Nat.le_of_lt hi)).hom ≫ pullback.snd φ (s.stratum_inclusion (r i))))

private theorem ideal_sheaf_nontrivial_iff_support_nonempty {X : Scheme.{u}} (I : X.IdealSheafData) :
    I ≠ ⊤ ↔ ∃ x, x ∈ I.support := by
  have hiff : I.support = ⊥ ↔ I = ⊤ := by simp
  constructor
  · intro kernel_nonzero
    by_contra hx
    refine kernel_nonzero (hiff.mp (SetLike.ext fun y => ⟨fun hy => ?_, fun hy => (hy : False).elim⟩))
    exact absurd (⟨y, hy⟩ : ∃ x, x ∈ I.support) hx
  · rintro ⟨x, hx⟩ hI
    rw [hiff.mpr hI] at hx
    exact hx

private theorem comap_iso_preserves_not_top {X Y : Scheme.{u}} (E : X ≅ Y) (J : Y.IdealSheafData)
    (h : J ≠ ⊤) : J.comap E.hom ≠ ⊤ := by
  intro hc
  apply h
  have left_kernel_of_one_minus_eps : J = (J.comap E.hom).comap E.inv := by
    rw [← Scheme.IdealSheafData.comap_comp, E.inv_hom_id, Scheme.IdealSheafData.comap_id]
  rw [left_kernel_of_one_minus_eps, hc, Scheme.IdealSheafData.comap_top]

private theorem scheme_morphism_substitution {A B C : Scheme.{u}} (u : A ⟶ B) {f g : B ⟶ C} (hfg : f = g)
    {k : A ⟶ C} (hk : u ≫ g = k) : u ≫ f = k := by
  rw [hfg]
  exact hk

private theorem scheme_morphism_assoc_rewrite {A B C D : Scheme.{u}} {u : A ⟶ B} {v : B ⟶ C} {w : A ⟶ C}
    (h : u ≫ v = w) (k : C ⟶ D) : u ≫ v ≫ k = w ≫ k := by
  rw [← Category.assoc, h]

private theorem comap_congr_morphism {A B : Scheme.{u}} {u v : A ⟶ B} (h : u = v) (I : B.IdealSheafData) :
    I.comap u = I.comap v := by
  rw [h]

private theorem comap_congr_ideal {A B : Scheme.{u}} (u : A ⟶ B) {I J : B.IdealSheafData}
    (h : I = J) : I.comap u = J.comap u := by
  rw [h]

private noncomputable def pullback_map_of_iso {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) : pullback φ f ⟶ pullback φ g :=
  pullback.lift (pullback.fst φ f) (pullback.snd φ f ≫ θ.hom)
    (by rw [Category.assoc, hθ]; exact pullback.condition)

private theorem pullback_map_of_iso_fst {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    pullback_map_of_iso φ f g θ hθ ≫ pullback.fst φ g = pullback.fst φ f :=
  pullback.lift_fst _ _ _

private theorem pullback_map_of_iso_snd {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    pullback_map_of_iso φ f g θ hθ ≫ pullback.snd φ g = pullback.snd φ f ≫ θ.hom :=
  pullback.lift_snd _ _ _

private noncomputable def pullback_iso_of_iso {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) : pullback φ f ≅ pullback φ g where
  hom := pullback_map_of_iso φ f g θ hθ
  inv := pullback_map_of_iso φ g f θ.symm (by rw [← hθ, Iso.symm_hom, Iso.inv_hom_id_assoc])
  hom_inv_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback_map_of_iso_fst, pullback_map_of_iso_fst, Category.id_comp]
    · rw [Category.assoc, pullback_map_of_iso_snd, ← Category.assoc, pullback_map_of_iso_snd, Category.assoc, Iso.symm_hom,
        θ.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback_map_of_iso_fst, pullback_map_of_iso_fst, Category.id_comp]
    · rw [Category.assoc, pullback_map_of_iso_snd, ← Category.assoc, pullback_map_of_iso_snd, Category.assoc, Iso.symm_hom,
        θ.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem pullback_iso_of_iso_hom_fst {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    (pullback_iso_of_iso φ f g θ hθ).hom ≫ pullback.fst φ g = pullback.fst φ f :=
  pullback_map_of_iso_fst φ f g θ hθ

private theorem pullback_iso_of_iso_hom_snd {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    (pullback_iso_of_iso φ f g θ hθ).hom ≫ pullback.snd φ g = pullback.snd φ f ≫ θ.hom :=
  pullback_map_of_iso_snd φ f g θ hθ

private theorem pullback_iso_transport {X X' A Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X) (g : Z' ⟶ X)
    (u : A ≅ pullback φ f) (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) :
    ∃ v : A ≅ pullback φ g,
      v.hom ≫ pullback.fst φ g = u.hom ≫ pullback.fst φ f ∧
      v.hom ≫ pullback.snd φ g = u.hom ≫ pullback.snd φ f ≫ θ.hom := by
  refine ⟨u ≪≫ pullback_iso_of_iso φ f g θ hθ, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, pullback_iso_of_iso_hom_fst]
  · rw [Iso.trans_hom, Category.assoc, pullback_iso_of_iso_hom_snd]

private theorem comap_ne_top_iff_of_pullback_iso {X X' Z Z' : Scheme.{u}} (φ : X' ⟶ X) (f : Z ⟶ X)
    (g : Z' ⟶ X) (θ : Z ≅ Z') (hθ : θ.hom ≫ g = f) (I : Z.IdealSheafData)
    (J : Z'.IdealSheafData) (hIJ : J.comap θ.hom = I) :
    (I.comap (pullback.snd φ f) ≠ ⊤) ↔ (J.comap (pullback.snd φ g) ≠ ⊤) := by
  have v_le_bound_expr : (J.comap (pullback.snd φ g)).comap (pullback_iso_of_iso φ f g θ hθ).hom
      = I.comap (pullback.snd φ f) := by
    rw [← Scheme.IdealSheafData.comap_comp, pullback_iso_of_iso_hom_snd, Scheme.IdealSheafData.comap_comp, hIJ]
  constructor
  · intro h hc
    apply h
    rw [← v_le_bound_expr, hc, Scheme.IdealSheafData.comap_top]
  · intro h
    rw [← v_le_bound_expr]
    exact comap_iso_preserves_not_top (pullback_iso_of_iso φ f g θ hθ) _ h

private theorem comap_ne_top_index_equiv {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : blowup_sequence X)
    (i : ℕ) :
    ((s.center (s.filtration_iterated_first_nontrivial i)).comap (pullback.snd φ (s.stratum_inclusion (s.filtration_iterated_first_nontrivial i))) ≠ ⊤) ↔
      ((s.cover_refinement.center i).comap (pullback.snd φ (s.cover_refinement.stratum_inclusion i)) ≠ ⊤) :=
  comap_ne_top_iff_of_pullback_iso φ (s.stratum_inclusion (s.filtration_iterated_first_nontrivial i)) (s.cover_refinement.stratum_inclusion i) (Iso.refl _)
    ((Category.id_comp (s.cover_refinement.stratum_inclusion i)).trans (s.underlying_map_comp_index i))
    (s.center (s.filtration_iterated_first_nontrivial i)) (s.cover_refinement.center i) (Scheme.IdealSheafData.comap_id _)

private theorem system_morphism_congr {X : Scheme.{u}} (s : blowup_sequence X) {a b : ℕ} (hab : a = b) :
    (eqToIso (congrArg s.blowup_sequence_term hab)).hom ≫ s.stratum_inclusion b = s.stratum_inclusion a := by
  subst hab
  simp

private theorem system_center_congr {X : Scheme.{u}} (s : blowup_sequence X) {a b : ℕ} (hab : a = b) :
    (s.center b).comap (eqToIso (congrArg s.blowup_sequence_term hab)).hom = s.center a := by
  subst hab
  simp

private theorem system_transition_congr {X : Scheme.{u}} (s : blowup_sequence X) {p q p' q' : ℕ}
    (hp : p = p') (hq : q = q') (hpq : p ≤ q) (hpq' : p' ≤ q') :
    s.val_tendsto_inf hpq ≫ (eqToIso (congrArg s.blowup_sequence_term hp)).hom
      = (eqToIso (congrArg s.blowup_sequence_term hq)).hom ≫ s.val_tendsto_inf hpq' := by
  subst hp
  subst hq
  simp

private theorem comap_ne_top_transport_index {X X' : Scheme.{u}} (φ : X' ⟶ X) (s : blowup_sequence X)
    {a b : ℕ} (hab : a = b)
    (h : (s.center b).comap (pullback.snd φ (s.stratum_inclusion b)) ≠ ⊤) :
    (s.center a).comap (pullback.snd φ (s.stratum_inclusion a)) ≠ ⊤ := by
  subst hab
  exact h

private theorem system_pullback_map_refl_id {X X' : Scheme.{u}} (s : blowup_sequence X) (φ : X' ⟶ X) {i : ℕ}
    (h : i ≤ i) : s.pullback_stratum_map φ h = 𝟙 (pullback φ (s.stratum_inclusion i)) := by
  refine pullback.hom_ext ?_ ?_
  · rw [s.cosimplicial_object_pullback_fst_compat, Category.id_comp]
  · rw [s.cosimplicial_object_pullback_snd_compat, s.cosimplicial_object_transition_refl_id, Category.comp_id, Category.id_comp]

private theorem transition_map_composition {X X' : Scheme.{u}} (s : blowup_sequence X) (φ : X' ⟶ X)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    s.pullback_stratum_map φ hbc ≫ s.pullback_stratum_map φ hab = s.pullback_stratum_map φ (hab.trans hbc) := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, s.cosimplicial_object_pullback_fst_compat, s.cosimplicial_object_pullback_fst_compat, s.cosimplicial_object_pullback_fst_compat]
  · rw [Category.assoc, s.cosimplicial_object_pullback_snd_compat, ← Category.assoc, s.cosimplicial_object_pullback_snd_compat, Category.assoc,
      s.cosimplicial_object_transition_compose, s.cosimplicial_object_pullback_snd_compat]

private theorem transition_map_composition_postcompose {X X' : Scheme.{u}} (s : blowup_sequence X) (φ : X' ⟶ X)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) {W : Scheme.{u}}
    (k : pullback φ (s.stratum_inclusion a) ⟶ W) :
    s.pullback_stratum_map φ hbc ≫ s.pullback_stratum_map φ hab ≫ k
      = s.pullback_stratum_map φ (hab.trans hbc) ≫ k := by
  rw [← Category.assoc, transition_map_composition]

private theorem transition_map_snd_pullback_commute {X X' : Scheme.{u}} (s : blowup_sequence X) (φ : X' ⟶ X)
    {i i' : ℕ} (h : i ≤ i') {W : Scheme.{u}} (k : s.blowup_sequence_term i ⟶ W) :
    s.pullback_stratum_map φ h ≫ pullback.snd φ (s.stratum_inclusion i) ≫ k
      = pullback.snd φ (s.stratum_inclusion i') ≫ s.val_tendsto_inf h ≫ k := by
  rw [← Category.assoc, s.cosimplicial_object_pullback_snd_compat, Category.assoc]

namespace weak_morphism_implication

theorem weak_morphism_implies_morphism {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : blowup_sequence X'}
    {s : blowup_sequence X} (h : weak_morphism_implication φ s' s) :
    stratification_lift φ s'.cover_refinement s.cover_refinement := by
  obtain ⟨r, e, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := h
  have hle : ∀ j : ℕ, j ≤ s'.first_boundary_ge_length → s'.filtration_iterated_first_nontrivial j ≤ s'.length := fun j hj =>
    s'.index_bound_by_length hj
  have r_monotone : ∀ i i' : ℕ, i ≤ i' → i' ≤ s'.length → r i ≤ r i' := by
    intro i i' hii hi'
    rcases eq_or_lt_of_le hii with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (h2 i i' hi' hlt)
  have h_equiv : ∀ (i i' : ℕ) (hii' : i ≤ i') (hi' : i' ≤ s'.length) {W : Scheme.{u}}
      (k : pullback φ (s.stratum_inclusion (r i)) ⟶ W),
      s'.val_tendsto_inf hii' ≫ (e i (hii'.trans hi')).hom ≫ k
        = (e i' hi').hom ≫ s.pullback_stratum_map φ (r_monotone i i' hii' hi') ≫ k := by
    intro i i' hii'
    induction i', hii' using Nat.le_induction with
    | base =>
      intro hi W k
      rw [s'.cosimplicial_object_transition_refl_id, Category.id_comp, system_pullback_map_refl_id, Category.id_comp]
    | succ m hm ih =>
      intro hi W k
      have hm' : m ≤ s'.length := le_trans (Nat.le_succ m) hi
      have h_m_lt_card : m < s'.length := lt_of_lt_of_le (Nat.lt_succ_self m) hi
      have h_mono_3 : r m ≤ r (m + 1) := r_monotone m (m + 1) (Nat.le_succ m) hi
      have reduce_polynomial_identity_to_S : s'.blowup_sequence_step m ≫ (e m hm').hom
          = (e (m + 1) hi).hom ≫ s.pullback_stratum_map φ h_mono_3 := reduction_coordinate_height_dichotomy m h_m_lt_card h_mono_3
      have h_frobenius_defect_eq : s'.val_tendsto_inf (hm.trans (Nat.le_succ m)) = s'.blowup_sequence_step m ≫ s'.val_tendsto_inf hm := by
        rw [s'.cosimplicial_object_succ_transition]
        exact (s'.cosimplicial_object_transition_compose hm (Nat.le_succ m)).symm
      rw [h_frobenius_defect_eq, Category.assoc, ih hm' k, ← Category.assoc, reduce_polynomial_identity_to_S, Category.assoc,
        transition_map_composition_postcompose]
  have key : ∀ j : ℕ, ∃ k : ℕ, j ≤ s'.first_boundary_ge_length → s.filtration_iterated_first_nontrivial k = r (s'.filtration_iterated_first_nontrivial j) := by
    intro j
    rcases lt_trichotomy j s'.first_boundary_ge_length with hj | hj | hj
    · have ha : s'.filtration_iterated_first_nontrivial j < s'.length := s'.boundary_below_length_before_critical hj
      have hc : s'.center (s'.filtration_iterated_first_nontrivial j) ≠ ⊤ := s'.center_ne_top_below_length hj
      have norm_inv_two_complex_le_one : s.center (r (s'.filtration_iterated_first_nontrivial j)) ≠ ⊤ := by
        intro hcc
        apply hc
        rw [h7 (s'.filtration_iterated_first_nontrivial j) ha, hcc, Scheme.IdealSheafData.comap_top]
      obtain ⟨k, _, transfer_prop_a⟩ := s.sequence_nontrivial_center_has_preimage (h1 _ ha) norm_inv_two_complex_le_one
      exact ⟨k, fun _ => transfer_prop_a⟩
    · refine ⟨s.first_boundary_ge_length, fun _ => ?_⟩
      rw [s.first_boundary_eq_length, hj, s'.first_boundary_eq_length, h3]
    · exact ⟨0, fun hle' => absurd hle' (not_le.mpr hj)⟩
  choose μ hμ using key
  have hθ : ∀ (j : ℕ) (hj : j ≤ s'.first_boundary_ge_length),
      (eqToIso (congrArg s.blowup_sequence_term (hμ j hj).symm)).hom ≫ s.cover_refinement.stratum_inclusion (μ j)
        = s.stratum_inclusion (r (s'.filtration_iterated_first_nontrivial j)) := by
    intro j hj
    exact scheme_morphism_substitution ((eqToIso (congrArg s.blowup_sequence_term (hμ j hj).symm)).hom)
      (s.underlying_map_comp_index (μ j)) (system_morphism_congr s (hμ j hj).symm)
  have h_poly_comb_prop : ∀ (j : ℕ) (hj : j ≤ s'.first_boundary_ge_length),
      ∃ v : s'.cover_refinement.blowup_sequence_term j ≅ pullback φ (s.cover_refinement.stratum_inclusion (μ j)),
        v.hom ≫ pullback.fst φ (s.cover_refinement.stratum_inclusion (μ j))
            = (e (s'.filtration_iterated_first_nontrivial j) (hle j hj)).hom ≫
                pullback.fst φ (s.stratum_inclusion (r (s'.filtration_iterated_first_nontrivial j))) ∧
        v.hom ≫ pullback.snd φ (s.cover_refinement.stratum_inclusion (μ j))
            = (e (s'.filtration_iterated_first_nontrivial j) (hle j hj)).hom ≫
                pullback.snd φ (s.stratum_inclusion (r (s'.filtration_iterated_first_nontrivial j))) ≫
                  (eqToIso (congrArg s.blowup_sequence_term (hμ j hj).symm)).hom := by
    intro j hj
    exact pullback_iso_transport φ (s.stratum_inclusion (r (s'.filtration_iterated_first_nontrivial j))) (s.cover_refinement.stratum_inclusion (μ j))
      (e (s'.filtration_iterated_first_nontrivial j) (hle j hj)) (eqToIso (congrArg s.blowup_sequence_term (hμ j hj).symm)) (hθ j hj)
  choose E h_e_exists_2 choose_second using h_poly_comb_prop
  have boundary_length_bound_2 : ∀ (j : ℕ) (hj : j ≤ s'.first_boundary_ge_length),
      (E j hj).hom ≫ pullback.fst φ (s.cover_refinement.stratum_inclusion (μ j)) = s'.cover_refinement.stratum_inclusion j := by
    intro j hj
    exact ((h_e_exists_2 j hj).trans (h5 (s'.filtration_iterated_first_nontrivial j) (hle j hj))).trans
      (s'.underlying_map_comp_index j).symm
  unfold stratification_lift
  refine ⟨μ, E, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have hh := hμ j (le_of_lt hj)
    have hlt : s.filtration_iterated_first_nontrivial (μ j) < s.filtration_iterated_first_nontrivial s.first_boundary_ge_length := by
      rw [hh, s.first_boundary_eq_length]
      exact h1 (s'.filtration_iterated_first_nontrivial j) (s'.boundary_below_length_before_critical hj)
    exact s.boundary_strict_mono.lt_iff_lt.mp hlt
  · intro j k hk hjk
    have hj1 : j ≤ s'.first_boundary_ge_length := le_of_lt (lt_of_lt_of_le hjk hk)
    have hlt : s.filtration_iterated_first_nontrivial (μ j) < s.filtration_iterated_first_nontrivial (μ k) := by
      rw [hμ j hj1, hμ k hk]
      exact h2 (s'.filtration_iterated_first_nontrivial j) (s'.filtration_iterated_first_nontrivial k) (hle k hk) (s'.boundary_strict_mono hjk)
    exact s.boundary_strict_mono.lt_iff_lt.mp hlt
  · have hh : s.filtration_iterated_first_nontrivial (μ s'.first_boundary_ge_length) = s.filtration_iterated_first_nontrivial s.first_boundary_ge_length := by
      rw [hμ s'.first_boundary_ge_length le_rfl, s'.first_boundary_eq_length, h3, s.first_boundary_eq_length]
    exact s.boundary_strict_mono.injective hh
  · intro i hi
    have hi' : i < s.first_boundary_ge_length := hi
    have ik_le_jk_plus_lk : s.filtration_iterated_first_nontrivial i < s.length := s.boundary_below_length_before_critical hi'
    constructor
    · intro hx
      have kernel_nonzero : (s.center (s.filtration_iterated_first_nontrivial i)).comap
          (pullback.snd φ (s.stratum_inclusion (s.filtration_iterated_first_nontrivial i))) ≠ ⊤ :=
        (comap_ne_top_index_equiv φ s i).mpr ((ideal_sheaf_nontrivial_iff_support_nonempty _).mpr hx)
      obtain ⟨ring_int_embedding, hj0, filtration_iter_match⟩ : ∃ j < s'.length, r j = s.filtration_iterated_first_nontrivial i := by
        by_contra hcon
        exact h4 (s.filtration_iterated_first_nontrivial i) ik_le_jk_plus_lk hcon ((ideal_sheaf_nontrivial_iff_support_nonempty _).mp kernel_nonzero)
      have hK : (s.center (r ring_int_embedding)).comap (pullback.snd φ (s.stratum_inclusion (r ring_int_embedding))) ≠ ⊤ :=
        comap_ne_top_transport_index φ s filtration_iter_match kernel_nonzero
      have center_eq_comap_3 : s'.center ring_int_embedding ≠ ⊤ := by
        rw [h7 ring_int_embedding hj0, Scheme.IdealSheafData.comap_comp]
        exact comap_iso_preserves_not_top (e ring_int_embedding (le_of_lt hj0)) _ hK
      obtain ⟨k, from_membership, transfer_prop_a⟩ := s'.sequence_nontrivial_center_has_preimage hj0 center_eq_comap_3
      refine ⟨k, from_membership, ?_⟩
      apply s.boundary_strict_mono.injective
      rw [hμ k (le_of_lt from_membership), transfer_prop_a]
      exact filtration_iter_match
    · rintro ⟨j, hj, rfl⟩
      refine (ideal_sheaf_nontrivial_iff_support_nonempty _).mp ((comap_ne_top_index_equiv φ s (μ j)).mp ?_)
      refine comap_ne_top_transport_index φ s (hμ j (le_of_lt hj)) ?_
      intro hcc
      refine s'.center_ne_top_below_length hj ?_
      rw [h7 (s'.filtration_iterated_first_nontrivial j) (s'.boundary_below_length_before_critical hj), Scheme.IdealSheafData.comap_comp, hcc,
        Scheme.IdealSheafData.comap_top]
  · exact fun i hi => boundary_length_bound_2 i hi
  · intro j hj hr
    have hj1 : j ≤ s'.first_boundary_ge_length := le_of_lt hj
    have hj2 : j + 1 ≤ s'.first_boundary_ge_length := hj
    have filtration_bound_2 : s'.filtration_iterated_first_nontrivial (j + 1) ≤ s'.length := hle (j + 1) hj2
    have reduce_polynomial_identity_to_S : s'.filtration_iterated_first_nontrivial j ≤ s'.filtration_iterated_first_nontrivial (j + 1) := le_of_lt (s'.boundary_strictly_increasing j)
    have h_r_le_r_prime : r (s'.filtration_iterated_first_nontrivial j) ≤ r (s'.filtration_iterated_first_nontrivial (j + 1)) :=
      r_monotone (s'.filtration_iterated_first_nontrivial j) (s'.filtration_iterated_first_nontrivial (j + 1)) reduce_polynomial_identity_to_S filtration_bound_2
    refine pullback.hom_ext ?_ ?_
    · have hL : (s'.cover_refinement.blowup_sequence_step j ≫ (E j hj1).hom)
          ≫ pullback.fst φ (s.cover_refinement.stratum_inclusion (μ j)) = s'.cover_refinement.stratum_inclusion (j + 1) := by
        rw [Category.assoc, boundary_length_bound_2 j hj1]
        exact (s'.cover_refinement.cosimplicial_object_succ_zeroth_map j).symm
      have hR : ((E (j + 1) hj2).hom ≫ s.cover_refinement.pullback_stratum_map φ hr)
          ≫ pullback.fst φ (s.cover_refinement.stratum_inclusion (μ j)) = s'.cover_refinement.stratum_inclusion (j + 1) := by
        rw [Category.assoc, blowup_sequence.cosimplicial_object_pullback_fst_compat, boundary_length_bound_2 (j + 1) hj2]
      exact hL.trans hR.symm
    · have hL := (Category.assoc (s'.cover_refinement.blowup_sequence_step j) (E j hj1).hom
            (pullback.snd φ (s.cover_refinement.stratum_inclusion (μ j)))).trans
          (((whisker_eq (s'.cover_refinement.blowup_sequence_step j) (choose_second j hj1)).trans
              (eq_whisker (s'.reindex_succ_transition_eq j) _)).trans
            ((h_equiv (s'.filtration_iterated_first_nontrivial j) (s'.filtration_iterated_first_nontrivial (j + 1)) reduce_polynomial_identity_to_S filtration_bound_2 _).trans
              ((whisker_eq _ (transition_map_snd_pullback_commute s φ h_r_le_r_prime _)).trans
                (whisker_eq _ (whisker_eq _
                  (system_transition_congr s (hμ j hj1).symm (hμ (j + 1) hj2).symm h_r_le_r_prime
                    (s.boundary_monotone hr)))))))
      have hR := (Category.assoc (E (j + 1) hj2).hom (s.cover_refinement.pullback_stratum_map φ hr)
            (pullback.snd φ (s.cover_refinement.stratum_inclusion (μ j)))).trans
          ((whisker_eq (E (j + 1) hj2).hom
              (blowup_sequence.cosimplicial_object_pullback_snd_compat s.cover_refinement φ hr)).trans
            ((scheme_morphism_assoc_rewrite (choose_second (j + 1) hj2) (s.cover_refinement.val_tendsto_inf hr)).trans
              ((Category.assoc _ _ _).trans
                ((whisker_eq _ (Category.assoc _ _ _)).trans
                  (whisker_eq _ (whisker_eq _
                    (whisker_eq _ (s.reindex_transition_eq hr))))))))
      exact hL.trans hR.symm
  · intro j hj
    have hj1 : j ≤ s'.first_boundary_ge_length := le_of_lt hj
    have haj : s'.filtration_iterated_first_nontrivial j < s'.length := s'.boundary_below_length_before_critical hj
    refine Eq.trans ?_ (comap_congr_morphism (choose_second j hj1) (s.center (s.filtration_iterated_first_nontrivial (μ j)))).symm
    have hA := (system_center_congr s (hμ j hj1).symm).symm
    have hB := comap_congr_ideal (pullback.snd φ (s.stratum_inclusion (r (s'.filtration_iterated_first_nontrivial j)))) hA
    have hC := comap_congr_ideal (e (s'.filtration_iterated_first_nontrivial j) (hle j hj1)).hom hB
    have hD : (s.center (r (s'.filtration_iterated_first_nontrivial j))).comap
          ((e (s'.filtration_iterated_first_nontrivial j) (hle j hj1)).hom ≫
            pullback.snd φ (s.stratum_inclusion (r (s'.filtration_iterated_first_nontrivial j))))
        = ((s.center (r (s'.filtration_iterated_first_nontrivial j))).comap
            (pullback.snd φ (s.stratum_inclusion (r (s'.filtration_iterated_first_nontrivial j))))).comap
              (e (s'.filtration_iterated_first_nontrivial j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    have implies_euclidean_plane : (s.center (s.filtration_iterated_first_nontrivial (μ j))).comap
          ((e (s'.filtration_iterated_first_nontrivial j) (hle j hj1)).hom ≫
            pullback.snd φ (s.stratum_inclusion (r (s'.filtration_iterated_first_nontrivial j))) ≫
              (eqToIso (congrArg s.blowup_sequence_term (hμ j hj1).symm)).hom)
        = ((s.center (s.filtration_iterated_first_nontrivial (μ j))).comap
            (pullback.snd φ (s.stratum_inclusion (r (s'.filtration_iterated_first_nontrivial j))) ≫
              (eqToIso (congrArg s.blowup_sequence_term (hμ j hj1).symm)).hom)).comap
                (e (s'.filtration_iterated_first_nontrivial j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    have zmod_two_2 : ((s.center (s.filtration_iterated_first_nontrivial (μ j))).comap
          (pullback.snd φ (s.stratum_inclusion (r (s'.filtration_iterated_first_nontrivial j))) ≫
            (eqToIso (congrArg s.blowup_sequence_term (hμ j hj1).symm)).hom)).comap
              (e (s'.filtration_iterated_first_nontrivial j) (hle j hj1)).hom
        = (((s.center (s.filtration_iterated_first_nontrivial (μ j))).comap
            (eqToIso (congrArg s.blowup_sequence_term (hμ j hj1).symm)).hom).comap
              (pullback.snd φ (s.stratum_inclusion (r (s'.filtration_iterated_first_nontrivial j))))).comap
                (e (s'.filtration_iterated_first_nontrivial j) (hle j hj1)).hom := by
      simp [Scheme.IdealSheafData.comap_comp]
    exact (((h7 (s'.filtration_iterated_first_nontrivial j) haj).trans hD).trans hC).trans (implies_euclidean_plane.trans zmod_two_2).symm

end weak_morphism_implication

namespace stratification_lift

theorem morphism_implies_weak_morphism {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : blowup_sequence X'}
    {s : blowup_sequence X} (h : stratification_lift φ s' s) :
    weak_morphism_implication φ s' s := by
  unfold stratification_lift at h
  obtain ⟨r, e, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7⟩ := h
  unfold weak_morphism_implication
  refine ⟨r, e, h1, h2, h3, ?_, h5, reduction_coordinate_height_dichotomy, h7⟩
  intro i hi hno hex
  exact hno ((h4 i hi).mp hex)

end stratification_lift

end ideal_sheaf_smooth_resolution
