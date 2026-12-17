import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.complement_support_schemes
import Background.affine_space_coordinates
import Background.smooth_factorization
import Background.smooth_restriction_pullback
import Background.ideal_sheaf_localization_4
import Background.smooth_invariant_properties
import Background.closed_immersion_retraction
import Background.affine_space_sum_pullback
import Background.affine_space_reindex_iso
import Background.closed_immersion_schemes
import Background.affine_coordinate_extension
import Background.scheme_tower_limits
import Background.coproduct_injection_topology
import Background.closed_immersion_pullback
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def ring_hom_to_global_sections {X : Scheme.{u}} (k : Type u) [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) : k →+* ↑(X.presheaf.obj (Opposite.op ⊤)) :=
  RingHom.comp (Scheme.Hom.appTop p).hom (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

private theorem exists_translation_endomorphism (k : Type u) [Field k] (M : ℕ) (a : k) :
    ∃ f : affine_space_plus_one k M ⟶ affine_space_plus_one k M,
      f ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
        (∀ b : Fin M, coordinate_function_ideal_sheaf_smooth_resolution_2 f (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) ∧
        (ConcreteCategory.hom (Scheme.Hom.appTop f)) (last_coordinate_function k M) =
          last_coordinate_function k M +
            ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a := by
  refine ⟨AffineSpace.homOfVector (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
        Sum.elim
          (fun b : Fin M =>
            AffineSpace.coord (Spec (CommRingCat.of k))
              (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
          (fun j : Fin 1 =>
            AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inr j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) +
              ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a)
          i.down),
    ?_, ?_, ?_⟩
  · simp
  · intro b
    simp [coordinate_function_unfold]
  · simp

def translation_endomorphism_ideal_sheaf_smooth_resolution (k : Type u) [Field k] (M : ℕ) (a : k) : affine_space_plus_one k M ⟶ affine_space_plus_one k M :=
  (exists_translation_endomorphism k M a).choose

@[simp]
theorem translation_factors_through_projection (k : Type u) [Field k] (M : ℕ) (a : k) :
    translation_endomorphism_ideal_sheaf_smooth_resolution k M a ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (exists_translation_endomorphism k M a).choose_spec.1

theorem translation_invariant_under_postcomposition (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    translation_endomorphism_ideal_sheaf_smooth_resolution k M a ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g =
      affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g := by
  rw [← Category.assoc, translation_factors_through_projection]

theorem affine_coord_eq_translation (k : Type u) [Field k] (M : ℕ) (a : k) (b : Fin M) :
    coordinate_function_ideal_sheaf_smooth_resolution_2 (translation_endomorphism_ideal_sheaf_smooth_resolution k M a) (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      AffineSpace.coord (Spec (CommRingCat.of k))
        (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (exists_translation_endomorphism k M a).choose_spec.2.1 b

theorem translation_top_action_on_base_point (k : Type u) [Field k] (M : ℕ) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (translation_endomorphism_ideal_sheaf_smooth_resolution k M a))) (last_coordinate_function k M) =
      last_coordinate_function k M +
        ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) a :=
  (exists_translation_endomorphism k M a).choose_spec.2.2

private theorem as_top_hom_composition (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : k) :
    ring_hom_to_global_sections k p a =
      (ConcreteCategory.hom (Scheme.Hom.appTop p))
        ((ConcreteCategory.hom (Scheme.ΓSpecIso (CommRingCat.of k)).inv) a) :=
  rfl

private theorem naturality_ideal_sheaf_smooth_resolution (k : Type u) [Field k] {X Y : Scheme.{u}}
    (f : X ⟶ Y) (p : Y ⟶ Spec (CommRingCat.of k)) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop f)) (ring_hom_to_global_sections k p a) =
      ring_hom_to_global_sections k (f ≫ p) a := by
  rw [as_top_hom_composition, as_top_hom_composition, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply]

private theorem negation_ideal_sheaf_smooth_resolution (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (a : k) :
    ring_hom_to_global_sections k p (-a) = -ring_hom_to_global_sections k p a :=
  map_neg (ring_hom_to_global_sections k p) a

theorem translation_a_then_neg_a_is_identity (k : Type u) [Field k] (M : ℕ) (a : k) :
    translation_endomorphism_ideal_sheaf_smooth_resolution k M a ≫ translation_endomorphism_ideal_sheaf_smooth_resolution k M (-a) = 𝟙 (affine_space_plus_one k M) := by
  have forall_index_leq : ∀ b : k,
      translation_endomorphism_ideal_sheaf_smooth_resolution k M b ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := translation_factors_through_projection k M
  have hconst : ∀ b c : k,
      (ConcreteCategory.hom (Scheme.Hom.appTop (translation_endomorphism_ideal_sheaf_smooth_resolution k M b)))
          (ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) c) =
        ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) c := by
    intro b c
    rw [naturality_ideal_sheaf_smooth_resolution, forall_index_leq b]
  have H0 : (translation_endomorphism_ideal_sheaf_smooth_resolution k M a ≫ translation_endomorphism_ideal_sheaf_smooth_resolution k M (-a)) ≫
      affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      𝟙 (affine_space_plus_one k M) ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    rw [Category.assoc, forall_index_leq, forall_index_leq, Category.id_comp]
  have H : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
      (ConcreteCategory.hom (Scheme.Hom.appTop (translation_endomorphism_ideal_sheaf_smooth_resolution k M a ≫ translation_endomorphism_ideal_sheaf_smooth_resolution k M (-a))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
        (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (affine_space_plus_one k M))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    rintro ⟨b | j⟩
    · have h1 := affine_coord_eq_translation k M a b
      have h2 := affine_coord_eq_translation k M (-a) b
      rw [coordinate_function_unfold] at h1 h2
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2, h1, Scheme.Hom.id_appTop,
        CommRingCat.id_apply]
    · have h1 := translation_top_action_on_base_point k M a
      have h2 := translation_top_action_on_base_point k M (-a)
      rw [← last_coordinate_unique_index k M j, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, h2,
        map_add, h1, hconst, map_neg, Scheme.Hom.id_appTop, CommRingCat.id_apply,
        add_neg_cancel_right]
  apply AffineSpace.hom_ext
  · exact H0
  · exact H

theorem translation_neg_a_then_a_is_identity (k : Type u) [Field k] (M : ℕ) (a : k) :
    translation_endomorphism_ideal_sheaf_smooth_resolution k M (-a) ≫ translation_endomorphism_ideal_sheaf_smooth_resolution k M a = 𝟙 (affine_space_plus_one k M) := by
  have h1 : (translation_endomorphism_ideal_sheaf_smooth_resolution k M (-a) ≫ translation_endomorphism_ideal_sheaf_smooth_resolution k M a) ≫
      affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      𝟙 (affine_space_plus_one k M) ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    rw [Category.assoc, translation_factors_through_projection, translation_factors_through_projection, Category.id_comp]
  have h2 : ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
      (ConcreteCategory.hom (Scheme.Hom.appTop (translation_endomorphism_ideal_sheaf_smooth_resolution k M (-a) ≫ translation_endomorphism_ideal_sheaf_smooth_resolution k M a)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
        (ConcreteCategory.hom (Scheme.Hom.appTop (𝟙 (affine_space_plus_one k M))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    intro i
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.id_appTop,
      CommRingCat.id_apply]
    obtain ⟨i⟩ := i
    cases i with
    | inl b =>
      have hg : (ConcreteCategory.hom (Scheme.Hom.appTop (translation_endomorphism_ideal_sheaf_smooth_resolution k M a)))
          (AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
        have h := affine_coord_eq_translation k M a b
        rwa [coordinate_function_unfold] at h
      have hf : (ConcreteCategory.hom (Scheme.Hom.appTop (translation_endomorphism_ideal_sheaf_smooth_resolution k M (-a))))
          (AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
          AffineSpace.coord (Spec (CommRingCat.of k))
            (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
        have h := affine_coord_eq_translation k M (-a) b
        rwa [coordinate_function_unfold] at h
      rw [hg, hf]
    | inr j =>
      rw [← last_coordinate_unique_index k M j, translation_top_action_on_base_point, map_add,
        translation_top_action_on_base_point, naturality_ideal_sheaf_smooth_resolution, translation_factors_through_projection,
        negation_ideal_sheaf_smooth_resolution]
      ring
  exact AffineSpace.hom_ext h1 h2

def translation_isomorphism (k : Type u) [Field k] (M : ℕ) (a : k) : affine_space_plus_one k M ≅ affine_space_plus_one k M where
  hom := translation_endomorphism_ideal_sheaf_smooth_resolution k M a
  inv := translation_endomorphism_ideal_sheaf_smooth_resolution k M (-a)
  hom_inv_id := translation_a_then_neg_a_is_identity k M a
  inv_hom_id := translation_neg_a_then_a_is_identity k M a

@[simp]
theorem translation_iso_hom_extracted (k : Type u) [Field k] (M : ℕ) (a : k) :
    (translation_isomorphism k M a).hom = translation_endomorphism_ideal_sheaf_smooth_resolution k M a := rfl

@[simp]
theorem translation_iso_inv_extracted (k : Type u) [Field k] (M : ℕ) (a : k) :
    (translation_isomorphism k M a).inv = translation_endomorphism_ideal_sheaf_smooth_resolution k M (-a) := rfl

private theorem exists_closed_immersion_with_translation_property (k : Type u) [Field k] (M : ℕ) (a : k) :
    ∃ f : affine_space k (ULift.{u, 0} (Fin M)) ⟶ affine_space_plus_one k M,
      f ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          affine_space_projection k (ULift.{u, 0} (Fin M)) ∧
        IsClosedImmersion f ∧
        f ≫ affine_space_reindex_inl k M 1 = 𝟙 (affine_space k (ULift.{u, 0} (Fin M))) ∧
        (ConcreteCategory.hom (Scheme.Hom.appTop f)) (last_coordinate_function k M) =
          ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M))) a := by
  refine ⟨AffineSpace.homOfVector (affine_space_projection k (ULift.{u, 0} (Fin M)))
      (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
        Sum.elim
          (fun b : Fin M =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (⟨b⟩ : ULift.{u, 0} (Fin M)))
          (fun _ : Fin 1 =>
            ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M))) a)
          i.down),
    ?_, ?_, ?_, ?_⟩
  · simp
  · refine is_closed_immersion_of_coord_surj _ ?_ ?_
    · simp
    · rintro ⟨b⟩
      exact ⟨AffineSpace.coord (Spec (CommRingCat.of k))
        (⟨Sum.inl b⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)), by simp⟩
  · apply AffineSpace.hom_ext
    · rw [Category.assoc, reindex_inl_comp_forget]
      simp
    · rintro ⟨b⟩
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_inl_coord]
      simp
  · simp

def closed_immersion_translation (k : Type u) [Field k] (M : ℕ) (a : k) :
    affine_space k (ULift.{u, 0} (Fin M)) ⟶ affine_space_plus_one k M :=
  (exists_closed_immersion_with_translation_property k M a).choose

@[simp]
theorem closed_immersion_compat_with_inclusion (k : Type u) [Field k] (M : ℕ) (a : k) :
    closed_immersion_translation k M a ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      affine_space_projection k (ULift.{u, 0} (Fin M)) :=
  (exists_closed_immersion_with_translation_property k M a).choose_spec.1

theorem closed_immersion_compat_after_composition (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : Spec (CommRingCat.of k) ⟶ Z) :
    closed_immersion_translation k M a ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ≫ g =
      affine_space_projection k (ULift.{u, 0} (Fin M)) ≫ g := by
  rw [← Category.assoc, closed_immersion_compat_with_inclusion]

theorem closed_immersion_translation_is_closed (k : Type u) [Field k] (M : ℕ) (a : k) :
    IsClosedImmersion (closed_immersion_translation k M a) :=
  (exists_closed_immersion_with_translation_property k M a).choose_spec.2.1

instance closed_immersion_instance_ideal_sheaf_smooth_resolution (k : Type u) [Field k] (M : ℕ) (a : k) :
    IsClosedImmersion (closed_immersion_translation k M a) :=
  closed_immersion_translation_is_closed k M a

@[simp]
theorem section_to_affine_line_identity (k : Type u) [Field k] (M : ℕ) (a : k) :
    closed_immersion_translation k M a ≫ affine_space_reindex_inl k M 1 = 𝟙 (affine_space k (ULift.{u, 0} (Fin M))) :=
  (exists_closed_immersion_with_translation_property k M a).choose_spec.2.2.1

@[simp]
theorem section_to_affine_line_right_identity (k : Type u) [Field k] (M : ℕ) (a : k) {Z : Scheme.{u}}
    (g : affine_space k (ULift.{u, 0} (Fin M)) ⟶ Z) :
    closed_immersion_translation k M a ≫ affine_space_reindex_inl k M 1 ≫ g = g := by
  rw [← Category.assoc, section_to_affine_line_identity, Category.id_comp]

theorem section_map_top_eval (k : Type u) [Field k] (M : ℕ) (a : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (closed_immersion_translation k M a))) (last_coordinate_function k M) =
      ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M))) a :=
  (exists_closed_immersion_with_translation_property k M a).choose_spec.2.2.2

def lagrange_denominator_product (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (i : ι) : ↑((affine_space_plus_one k M).presheaf.obj (Opposite.op ⊤)) :=
  ∏ j ∈ Finset.univ.erase i,
    (last_coordinate_function k M -
      ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e j))

def basic_open_lagrange (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (i : ι) : (affine_space_plus_one k M).Opens :=
  (affine_space_plus_one k M).basicOpen (lagrange_denominator_product k M e i)

abbrev composed_section_map (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) {A : ι → Scheme.{u}}
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) : A i ⟶ affine_space_plus_one k M :=
  ρ i ≫ closed_immersion_translation k M (e i)

def coproduct_to_target (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) : (∐ A) ⟶ affine_space_plus_one k M :=
  Sigma.desc fun i => ρ i ≫ closed_immersion_translation k M (e i)

@[simp]
theorem coproduct_inclusion_commutes (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) :
    Sigma.ι A i ≫ coproduct_to_target k M e A ρ = ρ i ≫ closed_immersion_translation k M (e i) := by
  simp [coproduct_to_target]

@[simp]
theorem coproduct_inclusion_commutes_postcompose (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι)
    {Z : Scheme.{u}} (g : affine_space_plus_one k M ⟶ Z) :
    Sigma.ι A i ≫ coproduct_to_target k M e A ρ ≫ g = ρ i ≫ closed_immersion_translation k M (e i) ≫ g := by
  rw [← Category.assoc, coproduct_inclusion_commutes, Category.assoc]

private theorem section_map_preserves_global_sections (k : Type u) [Field k] (M : ℕ) (a : k)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (closed_immersion_translation k M a))) (extend_function_to_A_M_plus_one k M G) = G := by
  have hp : extend_function_to_A_M_plus_one k M G =
      (ConcreteCategory.hom (Scheme.Hom.appTop (affine_space_reindex_inl k M 1))) G := rfl
  rw [hp, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, section_to_affine_line_identity,
    Scheme.Hom.id_appTop, CommRingCat.id_apply]

private theorem section_map_eval_inclusion (k : Type u) [Field k] (M : ℕ) (a x : k) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (closed_immersion_translation k M a)))
        (ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) x) =
      ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M))) x := by
  rw [naturality_ideal_sheaf_smooth_resolution, closed_immersion_compat_with_inclusion]

private def lagrange_numerator_ideal_sheaf_smooth_resolution (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (j : ι) : ↑((affine_space_plus_one k M).presheaf.obj (Opposite.op ⊤)) :=
  ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      ((∏ l ∈ Finset.univ.erase j, (e j - e l))⁻¹) *
    ∏ l ∈ Finset.univ.erase j,
      (last_coordinate_function k M -
        ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l))

private theorem lagrange_orthogonality (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (closed_immersion_translation k M (e i))))
        (lagrange_numerator_ideal_sheaf_smooth_resolution k M e j) = if j = i then 1 else 0 := by
  have height_bound_5 : lagrange_numerator_ideal_sheaf_smooth_resolution k M e j =
      ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
          ((∏ l ∈ Finset.univ.erase j, (e j - e l))⁻¹) *
        ∏ l ∈ Finset.univ.erase j,
          (last_coordinate_function k M -
            ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
              (e l)) := rfl
  rw [height_bound_5, map_mul, map_prod]
  simp only [map_sub, section_map_eval_inclusion, section_map_top_eval]
  have H_product_rule : (∏ l ∈ Finset.univ.erase j,
        (ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M))) (e i) -
          ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M))) (e l))) =
      ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase j, (e i - e l)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => (map_sub _ _ _).symm
  rw [H_product_rule, ← map_mul]
  by_cases hji : j = i
  · rw [if_pos hji, ← hji]
    have kernel_nonzero : (∏ l ∈ Finset.univ.erase j, (e j - e l)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro l hl
      exact sub_ne_zero_of_ne fun hcon => (Finset.mem_erase.mp hl).1 (he hcon).symm
    rw [inv_mul_cancel₀ kernel_nonzero, map_one]
  · have hz : (∏ l ∈ Finset.univ.erase j, (e i - e l)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun hc => hji hc.symm, Finset.mem_univ i⟩)
        (sub_self (e i))
    rw [if_neg hji, hz, mul_zero, map_zero]

private theorem lagrange_reconstruction_ideal_sheaf_smooth_resolution (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (G : ι → ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) (i : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (closed_immersion_translation k M (e i))))
        (∑ j : ι, extend_function_to_A_M_plus_one k M (G j) * lagrange_numerator_ideal_sheaf_smooth_resolution k M e j) = G i := by
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [map_mul, section_map_preserves_global_sections,
      lagrange_orthogonality k M e he i i]
    simp
  · intro j _ hj
    simp only [map_mul, lagrange_orthogonality k M e he i j]
    rw [if_neg hj, mul_zero]

private theorem coproduct_sections_determined (k : Type u) [Field k] {ι : Type u} (A : ι → Scheme.{u})
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (s t : ↑((∐ A).presheaf.obj (Opposite.op ⊤)))
    (h : ∀ i : ι, (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A i))) s =
      (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A i))) t) : s = t := by
  have frame_derivative_formula : ∀ (v : ↑((∐ A).presheaf.obj (Opposite.op ⊤))) (c : ULift.{u, 0} (Fin 1)),
      (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => v))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) c) = v := by
    intro v c
    simp
  have hfg : AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => s) =
      AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => t) := by
    refine Limits.Sigma.hom_ext _ _ fun i => ?_
    refine AffineSpace.hom_ext ?_ ?_
    · simp
    · intro c
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      rw [frame_derivative_formula s c, frame_derivative_formula t c]
      exact h i
  calc s = (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => s))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨0⟩ : ULift.{u, 0} (Fin 1))) :=
        (frame_derivative_formula s ⟨0⟩).symm
    _ = (ConcreteCategory.hom (Scheme.Hom.appTop
        (AffineSpace.homOfVector q (fun _ : ULift.{u, 0} (Fin 1) => t))))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨0⟩ : ULift.{u, 0} (Fin 1))) := by
        rw [hfg]
    _ = t := frame_derivative_formula t ⟨0⟩

theorem coproduct_closed_immersion (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    [∀ i, IsAffine (A i)] (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M)))
    [∀ i, IsClosedImmersion (ρ i)] : IsClosedImmersion (coproduct_to_target k M e A ρ) := by
  have h_periodic_affine : IsAffine (∐ A) := inferInstance
  have hsurj : ∀ F : ↑((∐ A).presheaf.obj (Opposite.op ⊤)),
      ∃ H : ↑((affine_space_plus_one k M).presheaf.obj (Opposite.op ⊤)),
        (ConcreteCategory.hom (Scheme.Hom.appTop (coproduct_to_target k M e A ρ))) H = F := by
    intro F
    refine ⟨∑ j : ι, extend_function_to_A_M_plus_one k M (preimage_section_choice k M (ρ j)
        ((ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j))) F)) *
          lagrange_numerator_ideal_sheaf_smooth_resolution k M e j, ?_⟩
    refine coproduct_sections_determined k A
      (Sigma.desc fun j => ρ j ≫ affine_space_projection k (ULift.{u, 0} (Fin M))) _ _ fun i => ?_
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, coproduct_inclusion_commutes, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply,
      lagrange_reconstruction_ideal_sheaf_smooth_resolution k M e he
        (fun j => preimage_section_choice k M (ρ j)
          ((ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j))) F)) i,
      preimage_section_maps_to_original]
  exact IsClosedImmersion.of_surjective_of_isAffine (coproduct_to_target k M e A ρ) hsurj

theorem coproduct_map_factors_through_spec (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M)))
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (hq : ∀ i, Sigma.ι A i ≫ q = ρ i ≫ affine_space_projection k (ULift.{u, 0} (Fin M))) :
    coproduct_to_target k M e A ρ ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) = q := by
  refine CategoryTheory.Limits.Sigma.hom_ext _ _ fun i => ?_
  rw [coproduct_inclusion_commutes_postcompose, closed_immersion_compat_with_inclusion, hq i]

private theorem coproduct_point_has_preimage {ι : Type u} (A : ι → Scheme.{u}) (x : ↥(∐ A)) :
    ∃ (j : ι) (b : ↥(A j)), (Sigma.ι A j).base b = x := by
  obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk A).surjective x
  exact ⟨i, y, (sigmaMk_mk A i y).symm⟩

private theorem coproduct_map_base_on_component (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (j : ι)
    (b : ↥(A j)) :
    (coproduct_to_target k M e A ρ).base ((Sigma.ι A j).base b) =
      (ρ j ≫ closed_immersion_translation k M (e j)).base b := by
  show (Sigma.ι A j ≫ coproduct_to_target k M e A ρ).base b = (ρ j ≫ closed_immersion_translation k M (e j)).base b
  rw [coproduct_inclusion_commutes]

private theorem translation_top_map_eval (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (closed_immersion_translation k M (e j)))) (lagrange_denominator_product k M e i) =
      ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  have h_ih_result_5 : lagrange_denominator_product k M e i =
      ∏ l ∈ Finset.univ.erase i,
        (last_coordinate_function k M -
          ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l)) := rfl
  rw [h_ih_result_5, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_sub, map_sub, section_map_top_eval, naturality_ideal_sheaf_smooth_resolution,
    closed_immersion_compat_with_inclusion]

private theorem composed_translation_top_map_eval (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (ρ j ≫ closed_immersion_translation k M (e j))))
        (lagrange_denominator_product k M e i) =
      ring_hom_to_global_sections k (ρ j ≫ affine_space_projection k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, translation_top_map_eval,
    naturality_ideal_sheaf_smooth_resolution]

private theorem translation_image_in_open (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) (b : ↥(A i)) :
    (ρ i ≫ closed_immersion_translation k M (e i)).base b ∈ basic_open_lagrange k M e i := by
  have h_measure_bound : (∏ l ∈ Finset.univ.erase i, (e i - e l)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro l hl
    exact sub_ne_zero.2 fun hx => (Finset.mem_erase.1 hl).1 (he hx).symm
  have hunit : IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (ρ i ≫ closed_immersion_translation k M (e i))))
      (lagrange_denominator_product k M e i)) := by
    rw [composed_translation_top_map_eval]
    exact IsUnit.map _ (isUnit_iff_ne_zero.2 h_measure_bound)
  have h_reg_2 : (Opens.map (ρ i ≫ closed_immersion_translation k M (e i)).base).obj (basic_open_lagrange k M e i) =
      (A i).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (ρ i ≫ closed_immersion_translation k M (e i)))) (lagrange_denominator_product k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have hpre : (Opens.map (ρ i ≫ closed_immersion_translation k M (e i)).base).obj (basic_open_lagrange k M e i) = ⊤ := by
    rw [h_reg_2]
    exact (A i).basicOpen_of_isUnit hunit
  have hmem : b ∈ (Opens.map (ρ i ≫ closed_immersion_translation k M (e i)).base).obj (basic_open_lagrange k M e i) := by
    rw [hpre]; trivial
  exact hmem

private theorem translation_image_not_in_other_open (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i j : ι) (kernel_nonzero : j ≠ i)
    (b : ↥(A j)) :
    (ρ j ≫ closed_immersion_translation k M (e j)).base b ∉ basic_open_lagrange k M e i := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : (∏ l ∈ Finset.univ.erase i, (e j - e l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.2 ⟨kernel_nonzero, Finset.mem_univ j⟩) (sub_self _)
  have h_reg_2 : (Opens.map (ρ j ≫ closed_immersion_translation k M (e j)).base).obj (basic_open_lagrange k M e i) =
      (A j).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (ρ j ≫ closed_immersion_translation k M (e j)))) (lagrange_denominator_product k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have hpre : (Opens.map (ρ j ≫ closed_immersion_translation k M (e j)).base).obj (basic_open_lagrange k M e i) = ⊥ := by
    rw [h_reg_2, composed_translation_top_map_eval, house_zero_eq_zero_house_function_and_theta_polynomials, map_zero, Scheme.basicOpen_zero]
  intro hmem
  have tau_maps_into_o : b ∈ (Opens.map (ρ j ≫ closed_immersion_translation k M (e j)).base).obj (basic_open_lagrange k M e i) :=
    hmem
  rw [hpre] at tau_maps_into_o
  simp at tau_maps_into_o

private theorem coproduct_map_quasi_compact (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)] :
    QuasiCompact (coproduct_to_target k M e A ρ) := by
  have h_quasi_compact_23 : ∀ j, QuasiCompact (ρ j ≫ closed_immersion_translation k M (e j)) := fun j => inferInstance
  refine ⟨fun V hV1 hV2 => ?_⟩
  have h_set_eq_singleton : ⇑(coproduct_to_target k M e A ρ).base ⁻¹' V =
      ⋃ j, ⇑(Sigma.ι A j).base '' (⇑(ρ j ≫ closed_immersion_translation k M (e j)).base ⁻¹' V) := by
    apply Set.Subset.antisymm
    · intro y hy
      obtain ⟨j, b, rfl⟩ := coproduct_point_has_preimage A y
      refine Set.mem_iUnion.2 ⟨j, b, ?_, rfl⟩
      show (ρ j ≫ closed_immersion_translation k M (e j)).base b ∈ V
      rw [← coproduct_map_base_on_component k M e A ρ j b]
      exact hy
    · intro y hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      obtain ⟨b, hb, rfl⟩ := hj
      show (coproduct_to_target k M e A ρ).base ((Sigma.ι A j).base b) ∈ V
      rw [coproduct_map_base_on_component]
      exact hb
  rw [h_set_eq_singleton]
  refine isCompact_iUnion fun j => ?_
  exact (QuasiCompact.isCompact_preimage (f := ρ j ≫ closed_immersion_translation k M (e j)) V hV1 hV2).image
    (Sigma.ι A j).continuous

private theorem kernel_comap_on_open (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (i : ι) (U : (affine_space_plus_one k M).Opens) (hU : U ≤ basic_open_lagrange k M e i) :
    (Scheme.Hom.ker (coproduct_to_target k M e A ρ)).comap U.ι =
      (Scheme.Hom.ker (ρ i ≫ closed_immersion_translation k M (e i))).comap U.ι := by
  have : QuasiCompact (coproduct_to_target k M e A ρ) := coproduct_map_quasi_compact k M e A ρ
  have : QuasiCompact (ρ i ≫ closed_immersion_translation k M (e i)) := inferInstance
  have h_sum_elim_eq_2 : ⇑(Scheme.Opens.ι (X := A i)
        ((Opens.map (ρ i ≫ closed_immersion_translation k M (e i)).base).obj U) ≫ Sigma.ι A i).base =
      ⇑(Sigma.ι A i).base ∘
        ⇑(Scheme.Opens.ι (X := A i)
          ((Opens.map (ρ i ≫ closed_immersion_translation k M (e i)).base).obj U)).base :=
    funext fun _ => rfl
  have hrange :
      Set.range ⇑(Scheme.Opens.ι (X := A i)
          ((Opens.map (ρ i ≫ closed_immersion_translation k M (e i)).base).obj U) ≫ Sigma.ι A i).base =
        Set.range ⇑(Scheme.Opens.ι (X := ∐ A)
          ((Opens.map (coproduct_to_target k M e A ρ).base).obj U)).base := by
    rw [h_sum_elim_eq_2, Set.range_comp, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    show ⇑(Sigma.ι A i).base '' (⇑(ρ i ≫ closed_immersion_translation k M (e i)).base ⁻¹'
        (U : Set ↥(affine_space_plus_one k M))) =
      ⇑(coproduct_to_target k M e A ρ).base ⁻¹' (U : Set ↥(affine_space_plus_one k M))
    apply Set.Subset.antisymm
    · rintro _ ⟨b, hb, rfl⟩
      show (coproduct_to_target k M e A ρ).base ((Sigma.ι A i).base b) ∈ (U : Set ↥(affine_space_plus_one k M))
      rw [coproduct_map_base_on_component]
      exact hb
    · intro y hy
      obtain ⟨j, b, rfl⟩ := coproduct_point_has_preimage A y
      have hb : (ρ j ≫ closed_immersion_translation k M (e j)).base b ∈ (U : Set ↥(affine_space_plus_one k M)) := by
        have hy' : (coproduct_to_target k M e A ρ).base ((Sigma.ι A j).base b) ∈
            (U : Set ↥(affine_space_plus_one k M)) := hy
        rwa [coproduct_map_base_on_component] at hy'
      rcases eq_or_ne j i with rfl | kernel_nonzero
      · exact ⟨b, hb, rfl⟩
      · exact absurd (hU hb) (translation_image_not_in_other_open k M e A ρ i j kernel_nonzero b)
  refine (hom_ker_comap_eq_ker_via_iso (coproduct_to_target k M e A ρ) U
      ((ρ i ≫ closed_immersion_translation k M (e i)) ∣_ U)
      (IsOpenImmersion.isoOfRangeEq _ _ hrange).hom ?_).trans
    (hom_ker_comap_eq_restriction_ker (ρ i ≫ closed_immersion_translation k M (e i)) U).symm
  rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
    IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc, coproduct_inclusion_commutes, morphismRestrict_ι]

private theorem translation_decomposition (k : Type u) [Field k] (M : ℕ) (a : k) :
    closed_immersion_translation k M a = affine_space_incl_left k M 1 ≫ translation_endomorphism_ideal_sheaf_smooth_resolution k M a := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, translation_factors_through_projection, incl_left_comp_proj, closed_immersion_compat_with_inclusion]
  · rintro ⟨b | j⟩
    · have h0 := section_to_affine_line_identity k M a
      have h1 := congrArg
        (fun m : affine_space k (ULift.{u, 0} (Fin M)) ⟶
            affine_space k (ULift.{u, 0} (Fin M)) =>
          (ConcreteCategory.hom (Scheme.Hom.appTop m))
            (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨b⟩ : ULift.{u, 0} (Fin M)))) h0
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_inl_coord,
        Scheme.Hom.id_appTop, CommRingCat.id_apply] at h1
      rw [h1, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      have h2 := affine_coord_eq_translation k M a b
      rw [coordinate_function_unfold] at h2
      rw [h2]
      have h3 := incl_left_coord_inl k M 1 b
      rw [coordinate_function_unfold] at h3
      rw [h3]
    · rw [← last_coordinate_unique_index k M j, section_map_top_eval, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, translation_top_action_on_base_point, map_add, naturality_ideal_sheaf_smooth_resolution,
        incl_left_comp_proj]
      have h4 := incl_left_coord_inr_zero k M 1 (0 : Fin 1)
      rw [coordinate_function_unfold] at h4
      rw [last_coordinate_function_eq, h4, zero_add]

private theorem closed_immersion_dim_increases_under_translation (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u)
    [Field k] (M c : ℕ) (a : k) {B : Scheme.{u}}
    (σ : B ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion σ]
    (hσ : smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M))) σ c) :
    smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (σ ≫ closed_immersion_translation k M a) (c + 1) := by
  have h1 : smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (σ ≫ affine_space_incl_left k M 1) (c + 1) := smooth_restriction_kernel_properties.property_preserved_under_coordinate_extension aeval_homogeneous_scaling_span_integrality_transcendence k σ 1 hσ
  have h2 := h1.property_isomorphism_transport (translation_isomorphism k M a)
      (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (by simp)
  rw [translation_decomposition, ← Category.assoc]
  exact h2

theorem coproduct_closed_immersion_dim (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k]
    (M c : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) [∀ i, IsAffine (A i)]
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (h : ∀ i, smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M))) (ρ i) c) :
    smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (coproduct_to_target k M e A ρ) (c + 1) := by
  rw [smooth_factorization_iff]
  intro x
  obtain ⟨i, a, rfl⟩ := coproduct_point_has_preimage A x
  have h_finite_set_3 := closed_immersion_dim_increases_under_translation aeval_homogeneous_scaling_span_integrality_transcendence k M c (e i) (ρ i) (h i)
  rw [smooth_factorization_iff] at h_finite_set_3
  obtain ⟨W, hW, q, q_in_set, subspace_bound, last_component⟩ := h_finite_set_3 a
  have : Smooth q := q_in_set
  refine ⟨W ⊓ basic_open_lagrange k M e i, ?_,
    (affine_space_plus_one k M).homOfLE (inf_le_left) ≫ q, inferInstance, ?_, ?_⟩
  · show (coproduct_to_target k M e A ρ).base ((Sigma.ι A i).base a) ∈ W ⊓ basic_open_lagrange k M e i
    rw [coproduct_map_base_on_component]
    exact ⟨hW, translation_image_in_open k M e he A ρ i a⟩
  · rw [Category.assoc, subspace_bound, ← Category.assoc, Scheme.homOfLE_ι]
  · have h_kernel_3 := kernel_comap_on_open k M e A ρ i (W ⊓ basic_open_lagrange k M e i)
      inf_le_right
    rw [Scheme.IdealSheafData.comap_comp, ← last_component, ideal_sheaf_data_restrict_eq_comap, ideal_sheaf_data_restrict_eq_comap,
      ← Scheme.IdealSheafData.comap_comp, Scheme.homOfLE_ι]
    exact h_kernel_3

def coproduct_open_from_distinguished (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M)))
    (i : ι) : (∐ A).Opens :=
  (Opens.map (coproduct_to_target k M e A ρ).base).obj (basic_open_lagrange k M e i)

private theorem coproduct_inclusion_composed_top_map_eval (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i j : ι) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (Sigma.ι A j ≫ coproduct_to_target k M e A ρ)))
        (lagrange_denominator_product k M e i) =
      ring_hom_to_global_sections k (ρ j ≫ affine_space_projection k (ULift.{u, 0} (Fin M)))
        (∏ l ∈ Finset.univ.erase i, (e j - e l)) := by
  have h_sum_elim_eq_2 : lagrange_denominator_product k M e i =
      ∏ l ∈ Finset.univ.erase i,
        (last_coordinate_function k M -
          ring_hom_to_global_sections k (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (e l)) := rfl
  rw [coproduct_inclusion_commutes, h_sum_elim_eq_2, map_prod, map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_sub, map_sub, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply,
    section_map_top_eval, naturality_ideal_sheaf_smooth_resolution, naturality_ideal_sheaf_smooth_resolution,
    naturality_ideal_sheaf_smooth_resolution, closed_immersion_compat_with_inclusion]

private theorem distinguished_open_pulls_back_to_top (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) :
    (Opens.map (Sigma.ι A i ≫ coproduct_to_target k M e A ρ).base).obj (basic_open_lagrange k M e i) = ⊤ := by
  have hpre : (Opens.map (Sigma.ι A i ≫ coproduct_to_target k M e A ρ).base).obj (basic_open_lagrange k M e i) =
      (A i).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (Sigma.ι A i ≫ coproduct_to_target k M e A ρ))) (lagrange_denominator_product k M e i)) :=
    Scheme.preimage_basicOpen _ _
  rw [hpre, coproduct_inclusion_composed_top_map_eval k M e A ρ i i]
  have kernel_nonzero : (∏ l ∈ Finset.univ.erase i, (e i - e l)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun l hl => ?_
    exact sub_ne_zero_of_ne fun hcon => (Finset.mem_erase.mp hl).1 (he hcon).symm
  apply Scheme.basicOpen_of_isUnit
  exact IsUnit.map (ring_hom_to_global_sections k (ρ i ≫ affine_space_projection k (ULift.{u, 0} (Fin M))))
    (isUnit_iff_ne_zero.mpr kernel_nonzero)

private theorem distinguished_open_pulls_back_to_empty (k : Type u) [Field k] (M : ℕ) {ι : Type u}
    [Fintype ι] [DecidableEq ι] (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i j : ι) (hij : j ≠ i) :
    (Opens.map (Sigma.ι A j ≫ coproduct_to_target k M e A ρ).base).obj (basic_open_lagrange k M e i) = ⊥ := by
  have hpre : (Opens.map (Sigma.ι A j ≫ coproduct_to_target k M e A ρ).base).obj (basic_open_lagrange k M e i) =
      (A j).basicOpen ((ConcreteCategory.hom (Scheme.Hom.appTop
        (Sigma.ι A j ≫ coproduct_to_target k M e A ρ))) (lagrange_denominator_product k M e i)) :=
    Scheme.preimage_basicOpen _ _
  have house_zero_eq_zero_house_function_and_theta_polynomials : (∏ l ∈ Finset.univ.erase i, (e j - e l)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩) (sub_self (e j))
  rw [hpre, coproduct_inclusion_composed_top_map_eval k M e A ρ i j, house_zero_eq_zero_house_function_and_theta_polynomials, map_zero]
  simp

private theorem range_sigma_eq_range_construction_base (k : Type u) [Field k] (M : ℕ)
    {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) :
    Set.range (Sigma.ι A i).base = Set.range (coproduct_open_from_distinguished k M e A ρ i).ι.base := by
  rw [Scheme.Opens.range_ι]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨y, rfl⟩
    have hy : y ∈ (Opens.map (Sigma.ι A i ≫ coproduct_to_target k M e A ρ).base).obj
        (basic_open_lagrange k M e i) := by
      rw [distinguished_open_pulls_back_to_top k M e he A ρ i]
      simp
    exact hy
  · intro x hx
    obtain ⟨j, y, rfl⟩ := coproduct_point_has_preimage A x
    by_cases hij : j = i
    · subst hij
      exact Set.mem_range_self y
    · exfalso
      have hy : y ∈ (Opens.map (Sigma.ι A j ≫ coproduct_to_target k M e A ρ).base).obj
          (basic_open_lagrange k M e i) := hx
      rw [distinguished_open_pulls_back_to_empty k M e A ρ i j hij] at hy
      have hy' : y ∈ ((⊥ : (A j).Opens) : Set ↥(A j)) := hy
      rw [TopologicalSpace.Opens.coe_bot] at hy'
      exact (Set.mem_empty_iff_false y).mp hy'

private theorem exists_iso_sigma_to_construction (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) :
    ∃ φ : A i ≅ (↑(coproduct_open_from_distinguished k M e A ρ i) : Scheme.{u}),
      φ.hom ≫ (coproduct_open_from_distinguished k M e A ρ i).ι = Sigma.ι A i := by
  have hrange := range_sigma_eq_range_construction_base k M e he A ρ i
  refine ⟨IsOpenImmersion.isoOfRangeEq (Sigma.ι A i) (coproduct_open_from_distinguished k M e A ρ i).ι hrange, ?_⟩
  apply IsOpenImmersion.isoOfRangeEq_hom_fac

def sigma_component_iso (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι]
    (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) :
    A i ≅ (↑(coproduct_open_from_distinguished k M e A ρ i) : Scheme.{u}) :=
  (exists_iso_sigma_to_construction k M e he A ρ i).choose

@[simp]
theorem sigma_component_iso_commutes (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) :
    (sigma_component_iso k M e he A ρ i).hom ≫ (coproduct_open_from_distinguished k M e A ρ i).ι = Sigma.ι A i :=
  (exists_iso_sigma_to_construction k M e he A ρ i).choose_spec

@[simp]
theorem sigma_iso_commutes_with_morphism (k : Type u) [Field k] (M : ℕ) {ι : Type u} [Fintype ι]
    [DecidableEq ι] (e : ι → k) (he : Function.Injective e) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) (i : ι) {Z : Scheme.{u}}
    (g : (∐ A) ⟶ Z) :
    (sigma_component_iso k M e he A ρ i).hom ≫ (coproduct_open_from_distinguished k M e A ρ i).ι ≫ g =
      Sigma.ι A i ≫ g := by
  rw [← Category.assoc, sigma_component_iso_commutes]

abbrev coproduct_to_affine_space_succ (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k) (A : ι → Scheme.{u})
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) :
    (∐ A) ⟶ affine_space k (ULift.{u, 0} (Fin (M + 1))) :=
  coproduct_to_target k M e A ρ ≫
    (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} M 1) (Spec (CommRingCat.of k))).hom

theorem coproduct_to_affine_space_succ_projection (k : Type u) [Field k] (M : ℕ) {ι : Type u} (e : ι → k)
    (A : ι → Scheme.{u}) (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M)))
    (q : (∐ A) ⟶ Spec (CommRingCat.of k))
    (hq : ∀ i, Sigma.ι A i ≫ q = ρ i ≫ affine_space_projection k (ULift.{u, 0} (Fin M))) :
    coproduct_to_affine_space_succ k M e A ρ ≫ affine_space_projection k (ULift.{u, 0} (Fin (M + 1))) = q := by
  rw [Category.assoc, reindex_iso_compat_spec_zero_section]
  exact coproduct_map_factors_through_spec k M e A ρ q hq

theorem dimension_bound_increment (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k]
    (M c : ℕ) {ι : Type u} [Fintype ι] [DecidableEq ι] (e : ι → k) (he : Function.Injective e)
    (A : ι → Scheme.{u}) [∀ i, IsAffine (A i)]
    (ρ : ∀ i, A i ⟶ affine_space k (ULift.{u, 0} (Fin M))) [∀ i, IsClosedImmersion (ρ i)]
    (h : ∀ i, smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M))) (ρ i) c) :
    smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin (M + 1))))
      (coproduct_to_affine_space_succ k M e A ρ) (c + 1) := by
  have : IsClosedImmersion (coproduct_to_target k M e A ρ) := coproduct_closed_immersion k M e he A ρ
  exact (coproduct_closed_immersion_dim aeval_homogeneous_scaling_span_integrality_transcendence k M c e he A ρ h).property_isomorphism_transport
    (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} M 1) (Spec (CommRingCat.of k)))
    (affine_space_projection k (ULift.{u, 0} (Fin (M + 1))))
    (reindex_iso_compat_spec_zero_section k (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} M 1))

end ideal_sheaf_smooth_resolution

end
