import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.affine_space_coordinates
import Background.smooth_factorization
import Background.smooth_restriction_pullback
import Background.ideal_sheaf_localization_4
import Background.smooth_invariant_properties
import Background.zero_section_affine
import Background.closed_immersion_retraction
import Background.affine_space_sum_pullback
import Background.affine_space_reindex_iso
import Background.closed_immersion_schemes
import Background.ideal_sheaf_pullback
import Background.closed_immersion_pullback
import Background.monomial_ideal_ordering
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

abbrev affine_space_plus_one (k : Type u) [Field k] (M : ℕ) : Scheme.{u} :=
  affine_space k (ULift.{u, 0} (Fin M ⊕ Fin 1))

def last_coordinate_function (k : Type u) [Field k] (M : ℕ) :
    ↑((affine_space_plus_one k M).presheaf.obj (Opposite.op ⊤)) :=
  AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))

@[simp]
theorem last_coordinate_function_eq (k : Type u) [Field k] (M : ℕ) :
    last_coordinate_function k M =
      AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  rfl

theorem last_coordinate_unique_index (k : Type u) [Field k] (M : ℕ) (j : Fin 1) :
    last_coordinate_function k M =
      AffineSpace.coord (Spec (CommRingCat.of k)) (⟨Sum.inr j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
  rw [Subsingleton.elim j (0 : Fin 1)]
  rfl

theorem last_coordinate_vanishes_on_A_M (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (f : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (f ≫ affine_space_incl_left k M 1))) (last_coordinate_function k M) = 0 := by
  have h1 := incl_left_coord_inr_zero k M 1 (0 : Fin 1)
  rw [coordinate_function_unfold] at h1
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, last_coordinate_function_eq, h1, map_zero]

def extend_function_to_A_M_plus_one (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    ↑((affine_space_plus_one k M).presheaf.obj (Opposite.op ⊤)) :=
  (ConcreteCategory.hom (Scheme.Hom.appTop (affine_space_reindex_inl k M 1))) G

def basic_open_of_extended_function (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (affine_space_plus_one k M).Opens :=
  (affine_space_plus_one k M).basicOpen (extend_function_to_A_M_plus_one k M G)

private theorem basic_open_inclusion_is_unit {X : Scheme.{u}}
    (f : ↑(X.presheaf.obj (Opposite.op ⊤))) :
    IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) := by
  have h1 : (↑(X.basicOpen f) : Scheme.{u}).basicOpen
        ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) =
      (X.basicOpen f).ι ⁻¹ᵁ X.basicOpen f := (Scheme.preimage_basicOpen ..).symm
  have h2 : (X.basicOpen f).ι ⁻¹ᵁ X.basicOpen f = ⊤ :=
    Opens.ext (Set.eq_univ_of_forall fun x => x.2)
  have hbo := h1.trans h2
  refine RingedSpace.isUnit_of_isUnit_germ
    ((↑(X.basicOpen f) : Scheme.{u}).toLocallyRingedSpace.toRingedSpace) ⊤ _ ?_
  intro x hx
  refine ((↑(X.basicOpen f) : Scheme.{u}).mem_basicOpen
    ((ConcreteCategory.hom (Scheme.Hom.appTop (X.basicOpen f).ι)) f) x hx).mp ?_
  rw [hbo]
  exact Opens.mem_top _

theorem extended_function_is_unit_on_basic_open (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsUnit ((ConcreteCategory.hom (Scheme.Hom.appTop (basic_open_of_extended_function k M G).ι)) (extend_function_to_A_M_plus_one k M G)) :=
  basic_open_inclusion_is_unit (extend_function_to_A_M_plus_one k M G)

def unit_of_extended_function (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)))ˣ :=
  (extended_function_is_unit_on_basic_open k M G).unit

@[simp]
theorem unit_val_equals_inclusion_image (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    (unit_of_extended_function k M G).val =
      (ConcreteCategory.hom (Scheme.Hom.appTop (basic_open_of_extended_function k M G).ι)) (extend_function_to_A_M_plus_one k M G) :=
  IsUnit.unit_spec _

private theorem coord_compat_with_inclusion (k : Type u) [Field k] (M : ℕ) {T : Scheme.{u}}
    (t : T ⟶ affine_space k (ULift.{u, 0} (Fin M ⊕ Fin 1))) (j : Fin M) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (t ≫ affine_space_reindex_inl k M 1)))
        (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨j⟩ : ULift.{u, 0} (Fin M))) =
      (ConcreteCategory.hom (Scheme.Hom.appTop t))
        (AffineSpace.coord (Spec (CommRingCat.of k))
          (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) := by
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, reindex_inl_coord]

private theorem exists_extension_with_prescribed_values (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    ∃ f : (↑(basic_open_of_extended_function k M G) : Scheme.{u}) ⟶ affine_space_plus_one k M,
      f ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
          (basic_open_of_extended_function k M G).ι ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
      (∀ a : Fin M,
          coordinate_function_ideal_sheaf_smooth_resolution_2 f ⟨Sum.inl a⟩ = coordinate_function_ideal_sheaf_smooth_resolution_2 (basic_open_of_extended_function k M G).ι ⟨Sum.inl a⟩) ∧
      (ConcreteCategory.hom (Scheme.Hom.appTop f)) (last_coordinate_function k M) = s ∧
      f ≫ affine_space_reindex_inl k M 1 = (basic_open_of_extended_function k M G).ι ≫ affine_space_reindex_inl k M 1 := by
  obtain ⟨f, over_field, hypothesis_name⟩ :
      ∃ f : (↑(basic_open_of_extended_function k M G) : Scheme.{u}) ⟶ affine_space_plus_one k M,
        f ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
            (basic_open_of_extended_function k M G).ι ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) ∧
          ∀ i : ULift.{u, 0} (Fin M ⊕ Fin 1),
            (ConcreteCategory.hom (Scheme.Hom.appTop f))
                (AffineSpace.coord (Spec (CommRingCat.of k)) i) =
              Sum.elim
                (fun a : Fin M =>
                  coordinate_function_ideal_sheaf_smooth_resolution_2 (basic_open_of_extended_function k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
                (fun _ : Fin 1 => s) i.down := by
    refine ⟨AffineSpace.homOfVector
        ((basic_open_of_extended_function k M G).ι ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
        (fun i : ULift.{u, 0} (Fin M ⊕ Fin 1) =>
          Sum.elim
            (fun a : Fin M =>
              coordinate_function_ideal_sheaf_smooth_resolution_2 (basic_open_of_extended_function k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
            (fun _ : Fin 1 => s) i.down), ?_, ?_⟩
    · apply AffineSpace.homOfVector_over
    · intro i
      rw [AffineSpace.homOfVector_appTop_coord]
  refine ⟨f, over_field, ?_, ?_, ?_⟩
  · intro a
    exact (coordinate_function_unfold f (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
      (hypothesis_name (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)))
  · exact hypothesis_name (⟨Sum.inr 0⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))
  · refine AffineSpace.hom_ext ?_ ?_
    · have h1 : (f ≫ affine_space_reindex_inl k M 1) ≫ affine_space_projection k (ULift.{u, 0} (Fin M)) =
          ((basic_open_of_extended_function k M G).ι ≫ affine_space_reindex_inl k M 1) ≫
            affine_space_projection k (ULift.{u, 0} (Fin M)) := by
        rw [Category.assoc, Category.assoc, reindex_inl_comp_forget, over_field]
      exact h1
    · intro i
      obtain ⟨j⟩ := i
      exact (coord_compat_with_inclusion k M f j).trans
        ((hypothesis_name (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
          ((coordinate_function_unfold (basic_open_of_extended_function k M G).ι
              (⟨Sum.inl j⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))).trans
            (coord_compat_with_inclusion k M (basic_open_of_extended_function k M G).ι j).symm))

def choose_extension_morphism (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (↑(basic_open_of_extended_function k M G) : Scheme.{u}) ⟶ affine_space_plus_one k M :=
  (exists_extension_with_prescribed_values k M G s).choose

theorem lift_compose_open_immersion_eq_inclusion (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    choose_extension_morphism k M G s ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      (basic_open_of_extended_function k M G).ι ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) :=
  (exists_extension_with_prescribed_values k M G s).choose_spec.1

theorem lift_agrees_on_inl_components (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) (a : Fin M) :
    coordinate_function_ideal_sheaf_smooth_resolution_2 (choose_extension_morphism k M G s) ⟨Sum.inl a⟩ =
      coordinate_function_ideal_sheaf_smooth_resolution_2 (basic_open_of_extended_function k M G).ι ⟨Sum.inl a⟩ :=
  (exists_extension_with_prescribed_values k M G s).choose_spec.2.1 a

theorem lift_app_top_recovers_section (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (choose_extension_morphism k M G s))) (last_coordinate_function k M) = s :=
  (exists_extension_with_prescribed_values k M G s).choose_spec.2.2.1

@[simp]
theorem lift_compose_closed_immersion_eq_inclusion (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    choose_extension_morphism k M G s ≫ affine_space_reindex_inl k M 1 = (basic_open_of_extended_function k M G).ι ≫ affine_space_reindex_inl k M 1 :=
  (exists_extension_with_prescribed_values k M G s).choose_spec.2.2.2

@[simp]
theorem lift_compose_closed_then_arbitrary (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) {Z : Scheme.{u}}
    (g : affine_space k (ULift.{u, 0} (Fin M)) ⟶ Z) :
    choose_extension_morphism k M G s ≫ affine_space_reindex_inl k M 1 ≫ g = (basic_open_of_extended_function k M G).ι ≫ affine_space_reindex_inl k M 1 ≫ g := by
  rw [← Category.assoc, lift_compose_closed_immersion_eq_inclusion, Category.assoc]

private theorem mem_affine_patch_iff_basic_open (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (y : ↥(affine_space_plus_one k M)) :
    y ∈ basic_open_of_extended_function k M G ↔
      (affine_space_reindex_inl k M 1).base y ∈ (affine_space k (ULift.{u, 0} (Fin M))).basicOpen G :=
  Iff.symm (iff_of_eq (congrArg (fun U : (affine_space_plus_one k M).Opens => y ∈ U)
    (Scheme.preimage_basicOpen (affine_space_reindex_inl k M 1) G)))

private theorem exists_factorization_through_inclusion (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    ∃ g : (↑(basic_open_of_extended_function k M G) : Scheme.{u}) ⟶ (↑(basic_open_of_extended_function k M G) : Scheme.{u}),
      g ≫ (basic_open_of_extended_function k M G).ι = choose_extension_morphism k M G s := by
  have hrange : Set.range (choose_extension_morphism k M G s).base ⊆
      Set.range (basic_open_of_extended_function k M G).ι.base := by
    rintro _ ⟨x, rfl⟩
    have h1 : (affine_space_reindex_inl k M 1).base ((choose_extension_morphism k M G s).base x) =
        (affine_space_reindex_inl k M 1).base ((basic_open_of_extended_function k M G).ι.base x) :=
      congrArg (fun f : (↑(basic_open_of_extended_function k M G) : Scheme.{u}) ⟶
          affine_space k (ULift.{u, 0} (Fin M)) => f.base x)
        (lift_compose_closed_immersion_eq_inclusion k M G s)
    have hx : (basic_open_of_extended_function k M G).ι.base x ∈ basic_open_of_extended_function k M G := by
      have h0 : (basic_open_of_extended_function k M G).ι.base x ∈ Set.range (basic_open_of_extended_function k M G).ι.base :=
        Set.mem_range_self x
      rw [Scheme.Opens.range_ι] at h0
      exact h0
    have h2 := (mem_affine_patch_iff_basic_open k M G ((basic_open_of_extended_function k M G).ι.base x)).1 hx
    rw [Scheme.Opens.range_ι]
    refine (mem_affine_patch_iff_basic_open k M G ((choose_extension_morphism k M G s).base x)).2 ?_
    rw [h1]
    exact h2
  exact ⟨IsOpenImmersion.lift (basic_open_of_extended_function k M G).ι (choose_extension_morphism k M G s) hrange,
    IsOpenImmersion.lift_fac (basic_open_of_extended_function k M G).ι (choose_extension_morphism k M G s) hrange⟩

def lift_endomorphism (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (↑(basic_open_of_extended_function k M G) : Scheme.{u}) ⟶ (↑(basic_open_of_extended_function k M G) : Scheme.{u}) :=
  (exists_factorization_through_inclusion k M G s).choose

@[simp]
theorem lift_endomorphism_compose_inclusion (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    lift_endomorphism k M G s ≫ (basic_open_of_extended_function k M G).ι = choose_extension_morphism k M G s :=
  (exists_factorization_through_inclusion k M G s).choose_spec

@[simp]
theorem lift_endomorphism_universal_property (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) {Z : Scheme.{u}}
    (g : affine_space_plus_one k M ⟶ Z) :
    lift_endomorphism k M G s ≫ (basic_open_of_extended_function k M G).ι ≫ g = choose_extension_morphism k M G s ≫ g := by
  rw [← Category.assoc, lift_endomorphism_compose_inclusion]

private theorem closed_immersion_to_affine_surjective_on_top {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffine Y] [IsClosedImmersion f] :
    Function.Surjective (ConcreteCategory.hom (Scheme.Hom.appTop f)) :=
  (IsClosedImmersion.isAffine_surjective_of_isAffine ..).2

private theorem exists_preimage_under_closed_immersion (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ∃ G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)),
      (ConcreteCategory.hom (Scheme.Hom.appTop ρ)) G = F :=
  closed_immersion_to_affine_surjective_on_top ρ F

def preimage_section_choice (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)) :=
  (exists_preimage_under_closed_immersion k M ρ F).choose

@[simp]
theorem preimage_section_maps_to_original (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop ρ)) (preimage_section_choice k M ρ F) = F :=
  (exists_preimage_under_closed_immersion k M ρ F).choose_spec

abbrev closed_immersion_to_affine_patch (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ] :
    A ⟶ affine_space_plus_one k M :=
  ρ ≫ affine_space_incl_left k M 1

private theorem basic_open_as_app_top_image (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    extend_function_to_A_M_plus_one k M G = (ConcreteCategory.hom (Scheme.Hom.appTop (affine_space_reindex_inl k M 1))) G :=
  rfl

private theorem app_top_composition_identity (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (choose_extension_morphism k M G s))) (extend_function_to_A_M_plus_one k M G) =
      (ConcreteCategory.hom (Scheme.Hom.appTop (basic_open_of_extended_function k M G).ι)) (extend_function_to_A_M_plus_one k M G) := by
  rw [basic_open_as_app_top_image, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, lift_compose_closed_immersion_eq_inclusion]

private theorem app_top_fixes_coordinate (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (lift_endomorphism k M G s))) ((unit_of_extended_function k M G).val) =
      (unit_of_extended_function k M G).val := by
  rw [unit_val_equals_inclusion_image, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, lift_endomorphism_compose_inclusion,
    app_top_composition_identity]

private theorem app_top_fixes_inverse_coordinate (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s : ↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (lift_endomorphism k M G s))) (((unit_of_extended_function k M G)⁻¹).val) =
      ((unit_of_extended_function k M G)⁻¹).val := by
  have h1 : (ConcreteCategory.hom (Scheme.Hom.appTop (lift_endomorphism k M G s)))
      (((unit_of_extended_function k M G)⁻¹).val) * (unit_of_extended_function k M G).val = 1 := by
    rw [← app_top_fixes_coordinate k M G s, ← map_mul, Units.inv_mul, map_one]
  exact (Units.inv_eq_of_mul_eq_one_left h1).symm

private theorem constructed_morphisms_compose_to_identity (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (s t : ↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)))
    (ht : (ConcreteCategory.hom (Scheme.Hom.appTop (lift_endomorphism k M G s))) t =
      (ConcreteCategory.hom (Scheme.Hom.appTop (basic_open_of_extended_function k M G).ι)) (last_coordinate_function k M)) :
    lift_endomorphism k M G s ≫ lift_endomorphism k M G t = 𝟙 _ := by
  rw [← cancel_mono (basic_open_of_extended_function k M G).ι, Category.assoc, lift_endomorphism_compose_inclusion, Category.id_comp]
  refine AffineSpace.hom_ext ?_ ?_
  · have h1 : (lift_endomorphism k M G s ≫ choose_extension_morphism k M G t) ≫
        affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        (basic_open_of_extended_function k M G).ι ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
      rw [Category.assoc, lift_compose_open_immersion_eq_inclusion, ← Category.assoc, lift_endomorphism_compose_inclusion,
        lift_compose_open_immersion_eq_inclusion]
    exact h1
  · intro i
    obtain ⟨j⟩ := i
    cases j with
    | inl a =>
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        ← coordinate_function_unfold (choose_extension_morphism k M G t)
          (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        lift_agrees_on_inl_components,
        coordinate_function_unfold (basic_open_of_extended_function k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, lift_endomorphism_compose_inclusion,
        ← coordinate_function_unfold (choose_extension_morphism k M G s)
          (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
        lift_agrees_on_inl_components,
        coordinate_function_unfold (basic_open_of_extended_function k M G).ι (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))]
    | inr b =>
      rw [← last_coordinate_unique_index k M b, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
        lift_app_top_recovers_section, ht]

private theorem constructed_morphism_is_iso (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsIso (lift_endomorphism k M G
      ((ConcreteCategory.hom (Scheme.Hom.appTop (basic_open_of_extended_function k M G).ι)) (last_coordinate_function k M) +
        ((unit_of_extended_function k M G)⁻¹).val)) := by
  refine ⟨⟨lift_endomorphism k M G
      ((ConcreteCategory.hom (Scheme.Hom.appTop (basic_open_of_extended_function k M G).ι)) (last_coordinate_function k M) -
        ((unit_of_extended_function k M G)⁻¹).val), ?_, ?_⟩⟩
  · apply constructed_morphisms_compose_to_identity
    rw [map_sub, app_top_fixes_inverse_coordinate, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, lift_endomorphism_compose_inclusion, lift_app_top_recovers_section]
    ring
  · apply constructed_morphisms_compose_to_identity
    rw [map_add, app_top_fixes_inverse_coordinate, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, lift_endomorphism_compose_inclusion, lift_app_top_recovers_section]
    ring

private theorem exists_closed_immersion_lift_for_open (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (V : A.Opens)
    (hV : V = (Opens.map (ρ ≫ affine_space_incl_left k M 1).base).obj (basic_open_of_extended_function k M G)) :
    ∃ e : (↑V : Scheme.{u}) ⟶ (↑(basic_open_of_extended_function k M G) : Scheme.{u}),
      IsClosedImmersion e ∧
      e ≫ (basic_open_of_extended_function k M G).ι ≫ affine_space_reindex_inl k M 1 = V.ι ≫ ρ ∧
      (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (basic_open_of_extended_function k M G).ι)))
          (last_coordinate_function k M * extend_function_to_A_M_plus_one k M G) = 1 := by
  subst hV
  have hci : IsClosedImmersion ((ρ ≫ affine_space_incl_left k M 1) ∣_ basic_open_of_extended_function k M G) := by
    have co_intertwining : IsClosedImmersion (ρ ≫ affine_space_incl_left k M 1) := inferInstance
    infer_instance
  have hiso := constructed_morphism_is_iso k M G
  refine ⟨((ρ ≫ affine_space_incl_left k M 1) ∣_ basic_open_of_extended_function k M G) ≫
      lift_endomorphism k M G ((ConcreteCategory.hom (Scheme.Hom.appTop (basic_open_of_extended_function k M G).ι))
        (last_coordinate_function k M) + ((unit_of_extended_function k M G)⁻¹).val), ?_, ?_, ?_⟩
  · exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsClosedImmersion) _ _).mpr hci
  · rw [Category.assoc, lift_endomorphism_universal_property, lift_compose_closed_immersion_eq_inclusion, ← Category.assoc,
      morphismRestrict_ι, Category.assoc, Category.assoc, retraction_composition_is_identity,
      Category.comp_id]
  · have h0 : (ConcreteCategory.hom (Scheme.Hom.appTop
        ((ρ ≫ affine_space_incl_left k M 1) ∣_ basic_open_of_extended_function k M G)))
        ((ConcreteCategory.hom (Scheme.Hom.appTop (basic_open_of_extended_function k M G).ι)) (last_coordinate_function k M)) = 0 := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, morphismRestrict_ι,
        ← Category.assoc]
      exact last_coordinate_vanishes_on_A_M k M _
    rw [Category.assoc, lift_endomorphism_compose_inclusion, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_mul,
      lift_app_top_recovers_section, app_top_composition_identity, ← unit_val_equals_inclusion_image, map_mul,
      map_add, h0, zero_add, ← map_mul, Units.inv_mul, map_one]

private theorem exists_closed_immersion_lift_for_basic_open (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    ∃ e : (↑(A.basicOpen F) : Scheme.{u}) ⟶
        (↑(basic_open_of_extended_function k M (preimage_section_choice k M ρ F)) : Scheme.{u}),
      IsClosedImmersion e ∧
      e ≫ (basic_open_of_extended_function k M (preimage_section_choice k M ρ F)).ι ≫ affine_space_reindex_inl k M 1 = (A.basicOpen F).ι ≫ ρ ∧
      (ConcreteCategory.hom
          (Scheme.Hom.appTop (e ≫ (basic_open_of_extended_function k M (preimage_section_choice k M ρ F)).ι)))
          (last_coordinate_function k M * extend_function_to_A_M_plus_one k M (preimage_section_choice k M ρ F)) = 1 := by
  refine exists_closed_immersion_lift_for_open k M ρ (preimage_section_choice k M ρ F) (A.basicOpen F) ?_
  have hF : (ConcreteCategory.hom (Scheme.Hom.appTop (ρ ≫ affine_space_incl_left k M 1)))
      (extend_function_to_A_M_plus_one k M (preimage_section_choice k M ρ F)) = F := by
    rw [basic_open_as_app_top_image, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      retraction_composition_is_identity, Category.comp_id, preimage_section_maps_to_original]
  exact (congrArg (fun r : ↑(A.presheaf.obj (Opposite.op ⊤)) => A.basicOpen r) hF).symm.trans
    (Scheme.preimage_basicOpen (ρ ≫ affine_space_incl_left k M 1)
      (extend_function_to_A_M_plus_one k M (preimage_section_choice k M ρ F))).symm

def basic_open_lift_morphism (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (↑(A.basicOpen F) : Scheme.{u}) ⟶ (↑(basic_open_of_extended_function k M (preimage_section_choice k M ρ F)) : Scheme.{u}) :=
  (exists_closed_immersion_lift_for_basic_open k M ρ F).choose

theorem basic_open_lift_is_closed_immersion (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (basic_open_lift_morphism k M ρ F) :=
  (exists_closed_immersion_lift_for_basic_open k M ρ F).choose_spec.1

instance basic_open_lift_closed_immersion_instance (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (basic_open_lift_morphism k M ρ F) :=
  basic_open_lift_is_closed_immersion k M ρ F

theorem basic_open_lift_commutes (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    basic_open_lift_morphism k M ρ F ≫ (basic_open_of_extended_function k M (preimage_section_choice k M ρ F)).ι ≫ affine_space_reindex_inl k M 1 =
      (A.basicOpen F).ι ≫ ρ :=
  (exists_closed_immersion_lift_for_basic_open k M ρ F).choose_spec.2.1

def basic_open_to_affine_space_morphism (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (↑(A.basicOpen F) : Scheme.{u}) ⟶ affine_space_plus_one k M :=
  basic_open_lift_morphism k M ρ F ≫ (basic_open_of_extended_function k M (preimage_section_choice k M ρ F)).ι

theorem basic_open_to_affine_top_ring_hom (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (basic_open_to_affine_space_morphism k M ρ F)))
        (last_coordinate_function k M * extend_function_to_A_M_plus_one k M (preimage_section_choice k M ρ F)) = 1 :=
  (exists_closed_immersion_lift_for_basic_open k M ρ F).choose_spec.2.2

private theorem local_ring_unit_from_nonunit_product {R S : Type u} [CommRing R] [CommRing S]
    [IsLocalRing S] (φ : R →+* S) (a b : R) (h : ¬ IsUnit (φ (a * b - 1))) : IsUnit (φ b) := by
  rw [map_sub, map_mul, map_one] at h
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (φ a * φ b) with h1 | h1
  · exact isUnit_of_mul_isUnit_right h1
  · refine absurd ?_ h
    have h2 := h1.neg
    rwa [neg_sub] at h2

private theorem zero_not_unit_in_nontrivial_ring {R S : Type u} [CommRing R] [CommRing S]
    [Nontrivial S] (φ : R →+* S) (h : IsUnit (φ (0 : R))) : False := by
  rw [map_zero] at h
  exact not_isUnit_zero h

private theorem closed_image_under_inducing_map {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (g : Y → X) (hg : Topology.IsInducing g) (S : Set X) (C : Set Y)
    (hSC : S = g '' C) (hC : IsClosed C) (W : Set X) (hW : IsClosed W) (h1 : S ⊆ W)
    (h2 : W ⊆ Set.range g) :
    IsClosed S := by
  obtain ⟨D, hD, h_irred_poly⟩ := hg.isClosed_iff.1 hC
  have h_zero_locus_prop : g '' C = D ∩ Set.range g := by
    rw [← h_irred_poly, Set.image_preimage_eq_inter_range]
  have q_exists : S = D ∩ W := by
    refine Set.Subset.antisymm (Set.subset_inter ?_ h1) ?_
    · rw [hSC, h_zero_locus_prop]
      exact fun x hx => hx.1
    · intro x hx
      rw [hSC, h_zero_locus_prop]
      exact ⟨hx.1, h2 hx.2⟩
  rw [q_exists]
  exact hD.inter hW

theorem basic_open_embedding_is_closed_immersion (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (basic_open_to_affine_space_morphism k M ρ F) := by
  have hpre : IsPreimmersion (basic_open_to_affine_space_morphism k M ρ F) := by
    show IsPreimmersion (basic_open_lift_morphism k M ρ F ≫ (basic_open_of_extended_function k M (preimage_section_choice k M ρ F)).ι)
    infer_instance
  have h0 : (ConcreteCategory.hom (Scheme.Hom.appTop (basic_open_to_affine_space_morphism k M ρ F)))
      (last_coordinate_function k M * extend_function_to_A_M_plus_one k M (preimage_section_choice k M ρ F) - 1) = 0 := by
    rw [map_sub, map_one, basic_open_to_affine_top_ring_hom, sub_self]
  have hind : Topology.IsInducing (basic_open_of_extended_function k M (preimage_section_choice k M ρ F)).ι.base :=
    (basic_open_of_extended_function k M (preimage_section_choice k M ρ F)).ι.isOpenEmbedding.toIsEmbedding.toIsInducing
  have hC : IsClosed (Set.range (basic_open_lift_morphism k M ρ F).base) :=
    (Scheme.Hom.isClosedEmbedding (basic_open_lift_morphism k M ρ F)).isClosed_range
  have heq : Set.range (basic_open_to_affine_space_morphism k M ρ F).base =
      (basic_open_of_extended_function k M (preimage_section_choice k M ρ F)).ι.base '' Set.range (basic_open_lift_morphism k M ρ F).base := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(basic_open_lift_morphism k M ρ F).base y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
  have hW : IsClosed ((((affine_space_plus_one k M).basicOpen
      (last_coordinate_function k M * extend_function_to_A_M_plus_one k M (preimage_section_choice k M ρ F) - 1) : (affine_space_plus_one k M).Opens) :
        Set ↥(affine_space_plus_one k M))ᶜ) :=
    ((affine_space_plus_one k M).basicOpen
      (last_coordinate_function k M * extend_function_to_A_M_plus_one k M (preimage_section_choice k M ρ F) - 1)).isOpen.isClosed_compl
  have h1 : Set.range (basic_open_to_affine_space_morphism k M ρ F).base ⊆
      ((((affine_space_plus_one k M).basicOpen
        (last_coordinate_function k M * extend_function_to_A_M_plus_one k M (preimage_section_choice k M ρ F) - 1) : (affine_space_plus_one k M).Opens) :
          Set ↥(affine_space_plus_one k M))ᶜ) := by
    rintro z ⟨y, rfl⟩
    intro hz
    have hz' : y ∈ (basic_open_to_affine_space_morphism k M ρ F) ⁻¹ᵁ ((affine_space_plus_one k M).basicOpen
        (last_coordinate_function k M * extend_function_to_A_M_plus_one k M (preimage_section_choice k M ρ F) - 1)) := hz
    rw [Scheme.preimage_basicOpen] at hz'
    have hy : y ∈ (↑(A.basicOpen F) : Scheme.{u}).basicOpen
        ((ConcreteCategory.hom (Scheme.Hom.appTop (basic_open_to_affine_space_morphism k M ρ F)))
          (last_coordinate_function k M * extend_function_to_A_M_plus_one k M (preimage_section_choice k M ρ F) - 1)) := hz'
    rw [h0] at hy
    exact zero_not_unit_in_nontrivial_ring _
      (((↑(A.basicOpen F) : Scheme.{u}).mem_basicOpen _ y (Opens.mem_top y)).mp hy)
  have h2 : ((((affine_space_plus_one k M).basicOpen
      (last_coordinate_function k M * extend_function_to_A_M_plus_one k M (preimage_section_choice k M ρ F) - 1) : (affine_space_plus_one k M).Opens) :
        Set ↥(affine_space_plus_one k M))ᶜ) ⊆ Set.range (basic_open_of_extended_function k M (preimage_section_choice k M ρ F)).ι.base := by
    intro x hx
    have hx' : x ∉ (affine_space_plus_one k M).basicOpen
        (last_coordinate_function k M * extend_function_to_A_M_plus_one k M (preimage_section_choice k M ρ F) - 1) := hx
    rw [(affine_space_plus_one k M).mem_basicOpen _ x (Opens.mem_top x)] at hx'
    have hmem : x ∈ (affine_space_plus_one k M).basicOpen (extend_function_to_A_M_plus_one k M (preimage_section_choice k M ρ F)) := by
      rw [(affine_space_plus_one k M).mem_basicOpen _ x (Opens.mem_top x)]
      exact local_ring_unit_from_nonunit_product _ (last_coordinate_function k M)
        (extend_function_to_A_M_plus_one k M (preimage_section_choice k M ρ F)) hx'
    rw [Scheme.Opens.range_ι]
    exact hmem
  apply IsClosedImmersion.of_isPreimmersion
  exact closed_image_under_inducing_map _ hind _ _ heq hC _ hW h1 h2

instance basic_open_embedding_is_closed_immersion_instance (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) :
    IsClosedImmersion (basic_open_to_affine_space_morphism k M ρ F) :=
  basic_open_embedding_is_closed_immersion k M ρ F

theorem basic_open_embedding_commutes_with_projection (k : Type u) [Field k] (M : ℕ) {A : Scheme.{u}}
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (F : ↑(A.presheaf.obj (Opposite.op ⊤))) (p : A ⟶ Spec (CommRingCat.of k))
    (hp : ρ ≫ affine_space_projection k (ULift.{u, 0} (Fin M)) = p) :
    basic_open_to_affine_space_morphism k M ρ F ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
      (A.basicOpen F).ι ≫ p := by
  have h1 := basic_open_lift_commutes k M ρ F
  have h2 : basic_open_lift_morphism k M ρ F ≫ (basic_open_of_extended_function k M (preimage_section_choice k M ρ F)).ι ≫ affine_space_reindex_inl k M 1 ≫
        affine_space_projection k (ULift.{u, 0} (Fin M)) =
      (A.basicOpen F).ι ≫ ρ ≫ affine_space_projection k (ULift.{u, 0} (Fin M)) := by
    rw [← Category.assoc ((basic_open_of_extended_function k M (preimage_section_choice k M ρ F)).ι) (affine_space_reindex_inl k M 1),
      ← Category.assoc (basic_open_lift_morphism k M ρ F), h1, Category.assoc]
  show (basic_open_lift_morphism k M ρ F ≫ (basic_open_of_extended_function k M (preimage_section_choice k M ρ F)).ι) ≫
      affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) = (A.basicOpen F).ι ≫ p
  rw [Category.assoc, ← reindex_inl_comp_forget k M 1, h2, hp]

private theorem rank_bound_composition_open {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of k)) (O : Y.Opens) (g : X ⟶ (↑O : Scheme.{u})) {c : ℕ}
    (hcg : IsClosedImmersion g) (closed_immersion_3 : IsClosedImmersion (g ≫ O.ι))
    (h : smooth_restriction_kernel_properties (O.ι ≫ s) g c) :
    smooth_restriction_kernel_properties s (g ≫ O.ι) c := by
  have := hcg
  have := closed_immersion_3
  rw [smooth_factorization_iff]
  intro x
  obtain ⟨U, hxU, q, hq, hqs, h_ideal_vanishes⟩ := (smooth_factorization_iff (O.ι ≫ s) g c).1 h x
  obtain ⟨W, ψ, h_w_5, hψ, hmem⟩ :
      ∃ (W : Y.Opens) (ψ : (↑W : Scheme.{u}) ⟶ (↑U : Scheme.{u})),
        IsIso ψ ∧ ψ ≫ (U.ι ≫ O.ι) = W.ι ∧ (g ≫ O.ι).base x ∈ W := by
    have hrange : Set.range (U.ι ≫ O.ι).base =
        Set.range (Scheme.Hom.opensRange (U.ι ≫ O.ι)).ι.base := by
      rw [Scheme.Opens.range_ι]
      rfl
    refine ⟨Scheme.Hom.opensRange (U.ι ≫ O.ι),
      (IsOpenImmersion.isoOfRangeEq (U.ι ≫ O.ι)
        (Scheme.Hom.opensRange (U.ι ≫ O.ι)).ι hrange).inv, inferInstance,
      IsOpenImmersion.isoOfRangeEq_inv_fac _ _ hrange, ?_⟩
    have hxr : g.base x ∈ Set.range U.ι.base := by
      rw [Scheme.Opens.range_ι]
      exact hxU
    obtain ⟨y, hy⟩ := hxr
    exact ⟨y, congrArg (⇑O.ι) hy⟩
  have := h_w_5
  refine ⟨W, hmem, ψ ≫ q, ?_, ?_, ?_⟩
  · have : Smooth q := hq
    infer_instance
  · rw [Category.assoc, hqs, ← hψ]
    simp only [Category.assoc]
  · rw [ideal_sheaf_data_restrict_eq_comap] at h_ideal_vanishes
    rw [ideal_sheaf_data_restrict_eq_comap, ← hψ, Scheme.IdealSheafData.comap_comp,
      Scheme.IdealSheafData.comap_comp, ker_comap_of_open_immersion g O.ι, h_ideal_vanishes,
      Scheme.IdealSheafData.comap_comp]

private noncomputable def basic_open_section_construction (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    ↑((↑(basic_open_of_extended_function k M G) : Scheme.{u}).presheaf.obj (Opposite.op ⊤)) :=
  (ConcreteCategory.hom (Scheme.Hom.appTop (basic_open_of_extended_function k M G).ι)) (last_coordinate_function k M) +
    ((unit_of_extended_function k M G)⁻¹).val

private theorem basic_open_section_unfold (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    basic_open_section_construction k M G =
      (ConcreteCategory.hom (Scheme.Hom.appTop (basic_open_of_extended_function k M G).ι)) (last_coordinate_function k M) +
        ((unit_of_extended_function k M G)⁻¹).val :=
  rfl

private theorem basic_open_section_is_iso (k : Type u) [Field k] (M : ℕ)
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤))) :
    IsIso (lift_endomorphism k M G (basic_open_section_construction k M G)) :=
  constructed_morphism_is_iso k M G

private theorem rank_bound_increment_basic_open (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u)
    [Field k] (M c : ℕ) {A : Scheme.{u}} (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M)))
    [IsClosedImmersion ρ]
    (G : ↑((affine_space k (ULift.{u, 0} (Fin M))).presheaf.obj (Opposite.op ⊤)))
    (V : A.Opens)
    (hV : V = (Opens.map (ρ ≫ affine_space_incl_left k M 1).base).obj (basic_open_of_extended_function k M G))
    (e : (↑V : Scheme.{u}) ⟶ (↑(basic_open_of_extended_function k M G) : Scheme.{u}))
    (hce : IsClosedImmersion e)
    (is_closed_immersion_3 : IsClosedImmersion (e ≫ (basic_open_of_extended_function k M G).ι))
    (h_vf_bound : e ≫ (basic_open_of_extended_function k M G).ι ≫ affine_space_reindex_inl k M 1 = V.ι ≫ ρ)
    (hrel : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (basic_open_of_extended_function k M G).ι)))
      (last_coordinate_function k M * extend_function_to_A_M_plus_one k M G) = 1)
    (h : smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M))) ρ c) :
    smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (e ≫ (basic_open_of_extended_function k M G).ι) (c + 1) := by
  subst hV
  have := hce
  have : IsIso (lift_endomorphism k M G (basic_open_section_construction k M G)) := basic_open_section_is_iso k M G
  have hE : ((ρ ≫ affine_space_incl_left k M 1) ∣_ basic_open_of_extended_function k M G) ≫
      (asIso (lift_endomorphism k M G (basic_open_section_construction k M G))).hom = e := by
    show ((ρ ≫ affine_space_incl_left k M 1) ∣_ basic_open_of_extended_function k M G) ≫ lift_endomorphism k M G (basic_open_section_construction k M G) = e
    rw [← cancel_mono (basic_open_of_extended_function k M G).ι, Category.assoc, lift_endomorphism_compose_inclusion]
    have second_component_3 : (e ≫ (basic_open_of_extended_function k M G).ι) ≫
          affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) =
        (((ρ ≫ affine_space_incl_left k M 1) ∣_ basic_open_of_extended_function k M G) ≫
            choose_extension_morphism k M G (basic_open_section_construction k M G)) ≫
          affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
      rw [Category.assoc, Category.assoc, lift_compose_open_immersion_eq_inclusion,
        ← Category.assoc ((ρ ≫ affine_space_incl_left k M 1) ∣_ basic_open_of_extended_function k M G), morphismRestrict_ι,
        ← reindex_inl_comp_forget k M 1, ← Category.assoc (basic_open_of_extended_function k M G).ι, ← Category.assoc e, h_vf_bound]
      simp only [Category.assoc]
      rw [retraction_post_composition_identity]
    refine AffineSpace.hom_ext ?_ ?_
    · exact second_component_3.symm
    · intro i
      obtain ⟨j⟩ := i
      cases j with
      | inl a =>
        have hl : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (basic_open_of_extended_function k M G).ι)))
              (AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              (e ≫ (basic_open_of_extended_function k M G).ι ≫ affine_space_reindex_inl k M 1)))
              (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨a⟩ : ULift.{u, 0} (Fin M))) := by
          rw [← reindex_inl_coord k M 1 a, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, Category.assoc]
        have hr : (ConcreteCategory.hom (Scheme.Hom.appTop
              (((ρ ≫ affine_space_incl_left k M 1) ∣_ basic_open_of_extended_function k M G) ≫
                choose_extension_morphism k M G (basic_open_section_construction k M G))))
              (AffineSpace.coord (Spec (CommRingCat.of k))
                (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1))) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              (e ≫ (basic_open_of_extended_function k M G).ι ≫ affine_space_reindex_inl k M 1)))
              (AffineSpace.coord (Spec (CommRingCat.of k)) (⟨a⟩ : ULift.{u, 0} (Fin M))) := by
          rw [h_vf_bound, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            ← coordinate_function_unfold (choose_extension_morphism k M G (basic_open_section_construction k M G))
              (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
            lift_agrees_on_inl_components, coordinate_function_unfold, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, morphismRestrict_ι, ← Category.assoc,
            Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
            ← coordinate_function_unfold (affine_space_incl_left k M 1)
              (⟨Sum.inl a⟩ : ULift.{u, 0} (Fin M ⊕ Fin 1)),
            incl_left_coord_inl]
        exact hr.trans hl.symm
      | inr b =>
        have hu : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (basic_open_of_extended_function k M G).ι)))
              (last_coordinate_function k M) *
            (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (basic_open_of_extended_function k M G).ι)))
              (extend_function_to_A_M_plus_one k M G) = 1 := by
          rw [← map_mul]
          exact hrel
        have hX : (ConcreteCategory.hom (Scheme.Hom.appTop (e ≫ (basic_open_of_extended_function k M G).ι)))
              (extend_function_to_A_M_plus_one k M G) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ affine_space_incl_left k M 1) ∣_ basic_open_of_extended_function k M G))) ((unit_of_extended_function k M G).val) := by
          rw [unit_val_equals_inclusion_image, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            morphismRestrict_ι, basic_open_as_app_top_image, ← CommRingCat.comp_apply,
            ← Scheme.Hom.comp_appTop, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            Category.assoc, Category.assoc, Category.assoc, retraction_composition_is_identity,
            Category.comp_id, h_vf_bound]
        have hw : (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ affine_space_incl_left k M 1) ∣_ basic_open_of_extended_function k M G))) (((unit_of_extended_function k M G)⁻¹).val) *
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ affine_space_incl_left k M 1) ∣_ basic_open_of_extended_function k M G))) ((unit_of_extended_function k M G).val) = 1 := by
          rw [← map_mul, Units.inv_mul, map_one]
        have algebra_map_injective_3 : (ConcreteCategory.hom (Scheme.Hom.appTop
              (((ρ ≫ affine_space_incl_left k M 1) ∣_ basic_open_of_extended_function k M G) ≫
                choose_extension_morphism k M G (basic_open_section_construction k M G)))) (last_coordinate_function k M) =
            (ConcreteCategory.hom (Scheme.Hom.appTop
              ((ρ ≫ affine_space_incl_left k M 1) ∣_ basic_open_of_extended_function k M G))) (((unit_of_extended_function k M G)⁻¹).val) := by
          rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, lift_app_top_recovers_section,
            basic_open_section_unfold, map_add, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
            morphismRestrict_ι, ← Category.assoc, last_coordinate_vanishes_on_A_M, zero_add]
        rw [hX] at hu
        rw [← last_coordinate_unique_index k M b, algebra_map_injective_3]
        exact (inv_unique ((mul_comm _ _).trans hu) ((mul_comm _ _).trans hw)).symm
  have H1 : smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (ρ ≫ affine_space_incl_left k M 1) (c + 1) := smooth_restriction_kernel_properties.property_preserved_under_coordinate_extension aeval_homogeneous_scaling_span_integrality_transcendence k ρ 1 h
  have H2 := H1.property_restriction (basic_open_of_extended_function k M G)
  have hres : Scheme.Hom.resLE (ρ ≫ affine_space_incl_left k M 1) (basic_open_of_extended_function k M G)
      ((Opens.map (ρ ≫ affine_space_incl_left k M 1).base).obj (basic_open_of_extended_function k M G)) le_rfl =
      ((ρ ≫ affine_space_incl_left k M 1) ∣_ basic_open_of_extended_function k M G) := by
    rw [← cancel_mono (basic_open_of_extended_function k M G).ι, Scheme.Hom.resLE_comp_ι, morphismRestrict_ι]
  rw [hres] at H2
  have hφ : (asIso (lift_endomorphism k M G (basic_open_section_construction k M G))).hom ≫
        ((basic_open_of_extended_function k M G).ι ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) =
      (basic_open_of_extended_function k M G).ι ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)) := by
    show lift_endomorphism k M G (basic_open_section_construction k M G) ≫
        ((basic_open_of_extended_function k M G).ι ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) = _
    rw [lift_endomorphism_universal_property, lift_compose_open_immersion_eq_inclusion]
  have ideal_generation_bounds := H2.property_isomorphism_transport (asIso (lift_endomorphism k M G (basic_open_section_construction k M G)))
    ((basic_open_of_extended_function k M G).ι ≫ affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1))) hφ
  rw [hE] at ideal_generation_bounds
  exact rank_bound_composition_open (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
    (basic_open_of_extended_function k M G) e hce is_closed_immersion_3 ideal_generation_bounds

theorem rank_bound_increment_ideal_sheaf_smooth_resolution (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k]
    (M c : ℕ) {A : Scheme.{u}} (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M)))
    [IsClosedImmersion ρ] (F : ↑(A.presheaf.obj (Opposite.op ⊤)))
    (h : smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M))) ρ c) :
    smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin (M + 1))))
      (basic_open_to_affine_space_morphism k M ρ F ≫
        (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} M 1) (Spec (CommRingCat.of k))).hom) (c + 1) := by
  have hF : (ConcreteCategory.hom (Scheme.Hom.appTop (ρ ≫ affine_space_incl_left k M 1)))
      (extend_function_to_A_M_plus_one k M (preimage_section_choice k M ρ F)) = F := by
    rw [basic_open_as_app_top_image, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Category.assoc,
      retraction_composition_is_identity, Category.comp_id, preimage_section_maps_to_original]
  have hV : A.basicOpen F =
      (Opens.map (ρ ≫ affine_space_incl_left k M 1).base).obj (basic_open_of_extended_function k M (preimage_section_choice k M ρ F)) :=
    (congrArg (fun r : ↑(A.presheaf.obj (Opposite.op ⊤)) => A.basicOpen r) hF).symm.trans
      (Scheme.preimage_basicOpen (ρ ≫ affine_space_incl_left k M 1)
        (extend_function_to_A_M_plus_one k M (preimage_section_choice k M ρ F))).symm
  have key : smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin 1)))
      (basic_open_to_affine_space_morphism k M ρ F) (c + 1) :=
    rank_bound_increment_basic_open aeval_homogeneous_scaling_span_integrality_transcendence k M c ρ (preimage_section_choice k M ρ F) (A.basicOpen F) hV
      (basic_open_lift_morphism k M ρ F)
      (basic_open_lift_is_closed_immersion k M ρ F) (basic_open_embedding_is_closed_immersion k M ρ F)
      (basic_open_lift_commutes k M ρ F) (basic_open_to_affine_top_ring_hom k M ρ F) h
  exact key.property_isomorphism_transport (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} M 1) (Spec (CommRingCat.of k)))
    (affine_space_projection k (ULift.{u, 0} (Fin (M + 1))))
    (reindex_iso_compat_spec_zero_section k (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} M 1))

end ideal_sheaf_smooth_resolution

end
