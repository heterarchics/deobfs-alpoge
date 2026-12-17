import Mathlib
import Background.ideal_sheaf_localization_4
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

abbrev affine_coord (k : Type u) [Field k] (m : ℕ) (j : Fin m) :=
  AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up j : ULift.{u} (Fin m))

section Coord

variable {X : Scheme.{u}} {k : Type u} [Field k] {q : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

@[reducible] def tale_chart_data.chart_section_from_coord (c : tale_chart_data q U m) (j : Fin m) :
    U.toScheme.presheaf.obj (op ⊤) :=
  c.map.appTop.hom (affine_coord k m j)

end Coord

def open_subscheme_coe {P : Scheme.{u}} (V : P.Opens) (p : ↥P) (hp : p ∈ V) : ↥(V.toScheme) :=
  ⟨p, hp⟩

def point_to_spec_residue_field {X : Scheme.{u}} (x : ↥X) : ↥(Spec (X.residueField x)) :=
  (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (X.residueField x))

section Pair

variable {P : Scheme.{u}} {k : Type u} [Field k] {q : P ⟶ Spec (CommRingCat.of k)}
  {V : P.Opens} {n : ℕ}

abbrev pullback_scheme_ideal_sheaf_smooth_resolution (c₁ c₂ : tale_chart_data q V n) : Scheme.{u} := pullback c₁.map c₂.map

abbrev pullback_fst_to_P (c₁ c₂ : tale_chart_data q V n) : pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂ ⟶ P :=
  pullback.fst c₁.map c₂.map ≫ V.ι

abbrev pullback_snd_to_P (c₁ c₂ : tale_chart_data q V n) : pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂ ⟶ P :=
  pullback.snd c₁.map c₂.map ≫ V.ι

theorem pullback_fst_etale (c₁ c₂ : tale_chart_data q V n) :
    AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) := by
  have : AlgebraicGeometry.Etale c₂.map := c₂.etale_map
  infer_instance

instance pullback_fst_etale_instance (c₁ c₂ : tale_chart_data q V n) :
    AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) :=
  pullback_fst_etale c₁ c₂

theorem pullback_snd_etale (c₁ c₂ : tale_chart_data q V n) :
    AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) := by
  have h1 : AlgebraicGeometry.Etale c₁.map := c₁.etale_map
  have h2 : AlgebraicGeometry.Etale c₂.map := c₂.etale_map
  exact inferInstance

instance pullback_snd_etale_instance (c₁ c₂ : tale_chart_data q V n) :
    AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) :=
  pullback_snd_etale c₁ c₂

private theorem etale_comp_2 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : AlgebraicGeometry.Etale f) (hg : AlgebraicGeometry.Etale g) :
    AlgebraicGeometry.Etale (f ≫ g) := by
  have := hf
  have := hg
  infer_instance

theorem pullback_fst_to_P_etale (c₁ c₂ : tale_chart_data q V n) :
    AlgebraicGeometry.Etale (pullback_fst_to_P c₁ c₂) := by
  have h₁ : AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map) :=
    pullback_fst_etale c₁ c₂
  have h₂ : AlgebraicGeometry.Etale V.ι := inferInstance
  show AlgebraicGeometry.Etale (pullback.fst c₁.map c₂.map ≫ V.ι)
  exact etale_comp_2 _ _ h₁ h₂

instance pullback_fst_to_P_etale_instance (c₁ c₂ : tale_chart_data q V n) :
    AlgebraicGeometry.Etale (pullback_fst_to_P c₁ c₂) :=
  pullback_fst_to_P_etale c₁ c₂

theorem pullback_snd_to_P_etale (c₁ c₂ : tale_chart_data q V n) :
    AlgebraicGeometry.Etale (pullback_snd_to_P c₁ c₂) := by
  have h₁ : AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map) :=
    pullback_snd_etale c₁ c₂
  have h₂ : AlgebraicGeometry.Etale V.ι := inferInstance
  show AlgebraicGeometry.Etale (pullback.snd c₁.map c₂.map ≫ V.ι)
  exact etale_comp_2 _ _ h₁ h₂

instance pullback_snd_to_P_etale_instance (c₁ c₂ : tale_chart_data q V n) :
    AlgebraicGeometry.Etale (pullback_snd_to_P c₁ c₂) :=
  pullback_snd_to_P_etale c₁ c₂

theorem pullback_commutes (c₁ c₂ : tale_chart_data q V n) :
    pullback.fst c₁.map c₂.map ≫ c₁.map = pullback.snd c₁.map c₂.map ≫ c₂.map :=
  pullback.condition

private theorem app_top_comp_eq {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : C.presheaf.obj (op ⊤)) :
    (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := rfl

theorem pullback_fst_snd_agree_on_sections (c₁ c₂ : tale_chart_data q V n) (j : Fin n) :
    (pullback.fst c₁.map c₂.map).appTop.hom (c₁.chart_section_from_coord j) =
      (pullback.snd c₁.map c₂.map).appTop.hom (c₂.chart_section_from_coord j) := by
  have h : (pullback.fst c₁.map c₂.map ≫ c₁.map).appTop.hom (affine_coord k n j)
      = (pullback.snd c₁.map c₂.map ≫ c₂.map).appTop.hom (affine_coord k n j) := by
    rw [pullback.condition]
  rw [app_top_comp_eq, app_top_comp_eq] at h
  exact h

theorem equalizer_maps_agree_after_composition (c₁ c₂ : tale_chart_data q V n) :
    pullback_fst_to_P c₁ c₂ ≫ q = pullback_snd_to_P c₁ c₂ ≫ q := by
  have h : (pullback.fst c₁.map c₂.map ≫ c₁.map) ≫ affine_space_structure_morphism k n
      = (pullback.snd c₁.map c₂.map ≫ c₂.map) ≫ affine_space_structure_morphism k n := by
    rw [pullback.condition]
  rw [Category.assoc, Category.assoc] at h
  rw [c₁.tale_chart_commute, c₂.tale_chart_commute] at h
  simpa only [Category.assoc] using h

theorem comap_sections_agree_via_pullback (c₁ c₂ : tale_chart_data q V n) (S : Finset (Fin n)) :
    (c₁.pullback_ideal S).comap (pullback.fst c₁.map c₂.map) =
      (c₂.pullback_ideal S).comap (pullback.snd c₁.map c₂.map) := by
  rw [c₁.pullback_ideal_eq S, c₂.pullback_ideal_eq S, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, pullback.condition]

abbrev residue_field_maps_agree (c₁ c₂ : tale_chart_data q V n) (p : ↥P) (hp : p ∈ V) : Prop :=
  V.toScheme.fromSpecResidueField (open_subscheme_coe V p hp) ≫ c₁.map =
    V.toScheme.fromSpecResidueField (open_subscheme_coe V p hp) ≫ c₂.map

def lift_to_pullback_at_residue_field (c₁ c₂ : tale_chart_data q V n) (p : ↥P) (hp : p ∈ V)
    (h : residue_field_maps_agree c₁ c₂ p hp) :
    Spec (V.toScheme.residueField (open_subscheme_coe V p hp)) ⟶ pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂ :=
  pullback.lift (V.toScheme.fromSpecResidueField (open_subscheme_coe V p hp))
    (V.toScheme.fromSpecResidueField (open_subscheme_coe V p hp)) h

@[simp] theorem lift_fst_simp (c₁ c₂ : tale_chart_data q V n) (p : ↥P) (hp : p ∈ V)
    (h : residue_field_maps_agree c₁ c₂ p hp) :
    lift_to_pullback_at_residue_field c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map =
      V.toScheme.fromSpecResidueField (open_subscheme_coe V p hp) :=
  pullback.lift_fst _ _ _

@[simp] theorem lift_snd_simp (c₁ c₂ : tale_chart_data q V n) (p : ↥P) (hp : p ∈ V)
    (h : residue_field_maps_agree c₁ c₂ p hp) :
    lift_to_pullback_at_residue_field c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map =
      V.toScheme.fromSpecResidueField (open_subscheme_coe V p hp) :=
  pullback.lift_snd _ _ _

@[simp] theorem lift_fst_then_map_simp {W : Scheme.{u}} (c₁ c₂ : tale_chart_data q V n) (p : ↥P)
    (hp : p ∈ V) (h : residue_field_maps_agree c₁ c₂ p hp) (g : V.toScheme ⟶ W) :
    lift_to_pullback_at_residue_field c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map ≫ g =
      V.toScheme.fromSpecResidueField (open_subscheme_coe V p hp) ≫ g := by
  rw [← Category.assoc, lift_fst_simp]

@[simp] theorem lift_snd_then_map_simp {W : Scheme.{u}} (c₁ c₂ : tale_chart_data q V n) (p : ↥P)
    (hp : p ∈ V) (h : residue_field_maps_agree c₁ c₂ p hp) (g : V.toScheme ⟶ W) :
    lift_to_pullback_at_residue_field c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map ≫ g =
      V.toScheme.fromSpecResidueField (open_subscheme_coe V p hp) ≫ g := by
  rw [← Category.assoc, lift_snd_simp]

def point_in_pullback_fiber (c₁ c₂ : tale_chart_data q V n) (p : ↥P) (hp : p ∈ V)
    (h : residue_field_maps_agree c₁ c₂ p hp) : ↥(pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂) :=
  (lift_to_pullback_at_residue_field c₁ c₂ p hp h).base (point_to_spec_residue_field (open_subscheme_coe V p hp))

theorem first_map_base_sends_pullback_point_to_p (c₁ c₂ : tale_chart_data q V n) (p : ↥P) (hp : p ∈ V)
    (h : residue_field_maps_agree c₁ c₂ p hp) :
    (pullback_fst_to_P c₁ c₂).base (point_in_pullback_fiber c₁ c₂ p hp h) = p := by
  have bilinear_form_sub_left : (V.toScheme.fromSpecResidueField (open_subscheme_coe V p hp)).base
      (point_to_spec_residue_field (open_subscheme_coe V p hp)) = open_subscheme_coe V p hp := by
    simp
  have e : (lift_to_pullback_at_residue_field c₁ c₂ p hp h ≫ pullback.fst c₁.map c₂.map).base
      (point_to_spec_residue_field (open_subscheme_coe V p hp)) = open_subscheme_coe V p hp := by
    rw [lift_fst_simp]
    exact bilinear_form_sub_left
  have key : (pullback.fst c₁.map c₂.map).base (point_in_pullback_fiber c₁ c₂ p hp h)
      = open_subscheme_coe V p hp := e
  have graded_eigenvector_fixed : V.ι.base ((pullback.fst c₁.map c₂.map).base (point_in_pullback_fiber c₁ c₂ p hp h))
      = V.ι.base (open_subscheme_coe V p hp) := by rw [key]
  exact graded_eigenvector_fixed

private theorem base_composition_pointwise {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : ↥A) : (f ≫ g).base x = g.base (f.base x) := rfl

theorem second_map_base_sends_pullback_point_to_p (c₁ c₂ : tale_chart_data q V n) (p : ↥P) (hp : p ∈ V)
    (h : residue_field_maps_agree c₁ c₂ p hp) :
    (pullback_snd_to_P c₁ c₂).base (point_in_pullback_fiber c₁ c₂ p hp h) = p := by
  have key := lift_snd_then_map_simp c₁ c₂ p hp h V.ι
  have e1 : (V.toScheme.fromSpecResidueField (open_subscheme_coe V p hp)).base
      (point_to_spec_residue_field (open_subscheme_coe V p hp)) = open_subscheme_coe V p hp := by
    simp
  have e2 : V.ι.base (open_subscheme_coe V p hp) = p := rfl
  have hA := base_composition_pointwise (lift_to_pullback_at_residue_field c₁ c₂ p hp h)
      (pullback.snd c₁.map c₂.map ≫ V.ι) (point_to_spec_residue_field (open_subscheme_coe V p hp))
  have hB := base_composition_pointwise
      (V.toScheme.fromSpecResidueField (open_subscheme_coe V p hp)) V.ι
      (point_to_spec_residue_field (open_subscheme_coe V p hp))
  have h3 : (lift_to_pullback_at_residue_field c₁ c₂ p hp h ≫ pullback.snd c₁.map c₂.map ≫ V.ι).base
        (point_to_spec_residue_field (open_subscheme_coe V p hp))
      = (V.toScheme.fromSpecResidueField (open_subscheme_coe V p hp) ≫ V.ι).base
        (point_to_spec_residue_field (open_subscheme_coe V p hp)) := by
    rw [key]
  exact hA.symm.trans (h3.trans (hB.trans ((congrArg (fun z => V.ι.base z) e1).trans e2)))

theorem exists_field_factorization_through_pullback (c₁ c₂ : tale_chart_data q V n) (p : ↥P) (hp : p ∈ V)
    (h : residue_field_maps_agree c₁ c₂ p hp) :
    ∃ (K : CommRingCat.{u}), IsField K ∧
      ∃ (f : Spec K ⟶ pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂) (y : ↥(Spec K)),
        f.base y = point_in_pullback_fiber c₁ c₂ p hp h ∧
          f ≫ pullback_fst_to_P c₁ c₂ = f ≫ pullback_snd_to_P c₁ c₂ := by
  refine ⟨V.toScheme.residueField (open_subscheme_coe V p hp), Field.toIsField _,
    lift_to_pullback_at_residue_field c₁ c₂ p hp h, point_to_spec_residue_field (open_subscheme_coe V p hp), rfl, ?_⟩
  show lift_to_pullback_at_residue_field c₁ c₂ p hp h ≫ (pullback.fst c₁.map c₂.map ≫ V.ι) =
      lift_to_pullback_at_residue_field c₁ c₂ p hp h ≫ (pullback.snd c₁.map c₂.map ≫ V.ι)
  rw [lift_fst_then_map_simp, lift_snd_then_map_simp]

private theorem affine_space_morphism_extensionality {K : Type u} [Field K] {m : ℕ} {Z : Scheme.{u}}
    (f g : Z ⟶ affine_space_scheme K m)
    (h₁ : f ≫ affine_space_structure_morphism K m = g ≫ affine_space_structure_morphism K m)
    (h₂ : ∀ i : ULift.{u} (Fin m),
      f.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of K)) i) =
        g.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of K)) i)) :
    f = g := by
  apply AffineSpace.hom_ext
  · exact h₁
  · exact h₂

private theorem local_ring_nonunit_of_maximal_ideal {R : Type u} [CommRing R] [IsLocalRing R] {a : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R) : ¬ IsUnit a :=
  (IsLocalRing.mem_maximalIdeal a).mp ha

private theorem residue_field_section_nonunit_is_zero {X : Scheme.{u}} (x : ↥X)
    (t : Γ(Spec (X.residueField x), ⊤)) (ht : ¬ IsUnit t) : t = 0 := by
  have h2 : (Scheme.ΓSpecIso (X.residueField x)).inv.hom
      ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t) = t := by
    have e1 := congrArg CommRingCat.Hom.hom
      (Iso.hom_inv_id (Scheme.ΓSpecIso (X.residueField x)))
    rw [CommRingCat.hom_comp, CommRingCat.hom_id] at e1
    exact DFunLike.congr_fun e1 t
  by_contra kernel_nonzero
  have h_measure_bound : (Scheme.ΓSpecIso (X.residueField x)).hom.hom t ≠ 0 := by
    intro h0
    apply kernel_nonzero
    rw [← h2, h0]
    exact map_zero _
  have hu : IsUnit ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t) :=
    isUnit_iff_ne_zero.mpr h_measure_bound
  have hu2 : IsUnit ((Scheme.ΓSpecIso (X.residueField x)).inv.hom
      ((Scheme.ΓSpecIso (X.residueField x)).hom.hom t)) :=
    hu.map (Scheme.ΓSpecIso (X.residueField x)).inv.hom
  rw [h2] at hu2
  exact ht hu2

private theorem germ_in_maximal_ideal_maps_to_zero {X : Scheme.{u}} (x : ↥X)
    (hx : x ∈ (⊤ : X.Opens)) (s : Γ(X, ⊤))
    (hs : (X.presheaf.germ ⊤ x hx).hom s ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    (X.fromSpecResidueField x).appTop.hom s = 0 := by
  have hxb : x ∉ X.basicOpen s := fun hmem =>
    local_ring_nonunit_of_maximal_ideal hs ((X.mem_basicOpen_top s x).1 hmem)
  have hy : (X.fromSpecResidueField x).base (point_to_spec_residue_field x) = x := by simp
  have h_y_not_in_range : point_to_spec_residue_field x ∉ (Spec (X.residueField x)).basicOpen
      ((X.fromSpecResidueField x).appTop.hom s) := by
    intro hmem
    have h1 : point_to_spec_residue_field x ∈ (X.fromSpecResidueField x) ⁻¹ᵁ (X.basicOpen s) := by
      rw [Scheme.preimage_basicOpen]
      exact hmem
    have h2 : (X.fromSpecResidueField x).base (point_to_spec_residue_field x) ∈ X.basicOpen s := h1
    rw [hy] at h2
    exact hxb h2
  have norm_sq_eq_3 : ¬ IsUnit ((X.fromSpecResidueField x).appTop.hom s) := by
    intro hu
    apply h_y_not_in_range
    rw [Scheme.mem_basicOpen_top]
    exact hu.map
      ((Spec (X.residueField x)).presheaf.germ ⊤ (point_to_spec_residue_field x) (by trivial)).hom
  exact residue_field_section_nonunit_is_zero x _ norm_sq_eq_3

theorem coincidence_on_open_subscheme (c₁ c₂ : tale_chart_data q V n) (p : ↥P)
    (hp : p ∈ V)
    (h : ∀ j : Fin n,
      (V.toScheme.presheaf.germ ⊤ (open_subscheme_coe V p hp) (by trivial)).hom
          (c₁.chart_section_from_coord j - c₂.chart_section_from_coord j) ∈
        IsLocalRing.maximalIdeal (V.toScheme.presheaf.stalk (open_subscheme_coe V p hp))) :
    residue_field_maps_agree c₁ c₂ p hp := by
  have over_field : (V.toScheme.fromSpecResidueField (open_subscheme_coe V p hp) ≫ c₁.map) ≫
        affine_space_structure_morphism k n =
      (V.toScheme.fromSpecResidueField (open_subscheme_coe V p hp) ≫ c₂.map) ≫
        affine_space_structure_morphism k n := by
    rw [Category.assoc, Category.assoc, c₁.tale_chart_commute, c₂.tale_chart_commute]
  refine affine_space_morphism_extensionality _ _ over_field ?_
  rintro ⟨j⟩
  have h0 := germ_in_maximal_ideal_maps_to_zero (open_subscheme_coe V p hp) (by trivial)
    (c₁.chart_section_from_coord j - c₂.chart_section_from_coord j) (h j)
  rw [map_sub, sub_eq_zero] at h0
  rw [app_top_comp_eq, app_top_comp_eq]
  exact h0

end Pair

theorem ideal_map_le_of_difference_in_image {R S : Type*} [CommRing R] [CommRing S]
    (φ ψ : R →+* S) (J : Ideal R)
    (hsub : ∀ a ∈ J, φ a - ψ a ∈ Ideal.map ψ J) :
    Ideal.map φ J ≤ Ideal.map ψ J := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap]
  have h1 : φ a - ψ a ∈ Ideal.map ψ J := hsub a ha
  have h2 : ψ a ∈ Ideal.map ψ J := Ideal.mem_map_of_mem ψ ha
  have h3 : (φ a - ψ a) + ψ a ∈ Ideal.map ψ J := Ideal.add_mem _ h1 h2
  simpa using h3

theorem ideal_map_eq_of_two_sided_difference {R S : Type*} [CommRing R] [CommRing S]
    (φ ψ : R →+* S) (J : Ideal R)
    (h₁ : ∀ a ∈ J, φ a - ψ a ∈ Ideal.map ψ J)
    (h₂ : ∀ a ∈ J, ψ a - φ a ∈ Ideal.map φ J) :
    Ideal.map φ J = Ideal.map ψ J :=
  le_antisymm (ideal_map_le_of_difference_in_image φ ψ J h₁) (ideal_map_le_of_difference_in_image ψ φ J h₂)

section section_proof

variable {P : Scheme.{u}} {k : Type u} [Field k] {q : P ⟶ Spec (CommRingCat.of k)}
  {V : P.Opens} {n : ℕ}

def stalk_map_via_first_path (c₁ c₂ : tale_chart_data q V n) (p : ↥P) (hp : p ∈ V)
    (h : residue_field_maps_agree c₁ c₂ p hp) :
    P.presheaf.stalk p ⟶ (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).presheaf.stalk (point_in_pullback_fiber c₁ c₂ p hp h) :=
  eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
      (first_map_base_sends_pullback_point_to_p c₁ c₂ p hp h).symm) ≫
    (pullback_fst_to_P c₁ c₂).stalkMap (point_in_pullback_fiber c₁ c₂ p hp h)

def stalk_map_via_second_path (c₁ c₂ : tale_chart_data q V n) (p : ↥P) (hp : p ∈ V)
    (h : residue_field_maps_agree c₁ c₂ p hp) :
    P.presheaf.stalk p ⟶ (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).presheaf.stalk (point_in_pullback_fiber c₁ c₂ p hp h) :=
  eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
      (second_map_base_sends_pullback_point_to_p c₁ c₂ p hp h).symm) ≫
    (pullback_snd_to_P c₁ c₂).stalkMap (point_in_pullback_fiber c₁ c₂ p hp h)

theorem stalk_map_first_path_unfold (c₁ c₂ : tale_chart_data q V n) (p : ↥P) (hp : p ∈ V)
    (h : residue_field_maps_agree c₁ c₂ p hp) :
    stalk_map_via_first_path c₁ c₂ p hp h =
      eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
          (first_map_base_sends_pullback_point_to_p c₁ c₂ p hp h).symm) ≫
        (pullback_fst_to_P c₁ c₂).stalkMap (point_in_pullback_fiber c₁ c₂ p hp h) := rfl

theorem stalk_map_second_path_unfold (c₁ c₂ : tale_chart_data q V n) (p : ↥P) (hp : p ∈ V)
    (h : residue_field_maps_agree c₁ c₂ p hp) :
    stalk_map_via_second_path c₁ c₂ p hp h =
      eqToHom (congrArg (fun y : ↥P => P.presheaf.stalk y)
          (second_map_base_sends_pullback_point_to_p c₁ c₂ p hp h).symm) ≫
        (pullback_snd_to_P c₁ c₂).stalkMap (point_in_pullback_fiber c₁ c₂ p hp h) := rfl

theorem ideal_map_eq_via_two_sided_stalk_condition (c₁ c₂ : tale_chart_data q V n) (p : ↥P) (hp : p ∈ V)
    (h : residue_field_maps_agree c₁ c₂ p hp) (J : Ideal ↥(P.presheaf.stalk p))
    (h₁ : ∀ a ∈ J, (stalk_map_via_first_path c₁ c₂ p hp h).hom a
        - (stalk_map_via_second_path c₁ c₂ p hp h).hom a
        ∈ Ideal.map (stalk_map_via_second_path c₁ c₂ p hp h).hom J)
    (h₂ : ∀ a ∈ J, (stalk_map_via_second_path c₁ c₂ p hp h).hom a
        - (stalk_map_via_first_path c₁ c₂ p hp h).hom a
        ∈ Ideal.map (stalk_map_via_first_path c₁ c₂ p hp h).hom J) :
    Ideal.map (stalk_map_via_first_path c₁ c₂ p hp h).hom J
      = Ideal.map (stalk_map_via_second_path c₁ c₂ p hp h).hom J :=
  ideal_map_eq_of_two_sided_difference _ _ J h₁ h₂

theorem ideal_map_eq_via_common_bound (c₁ c₂ : tale_chart_data q V n) (p : ↥P)
    (hp : p ∈ V) (h : residue_field_maps_agree c₁ c₂ p hp) (J : Ideal ↥(P.presheaf.stalk p))
    (M : Ideal ↥((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).presheaf.stalk (point_in_pullback_fiber c₁ c₂ p hp h)))
    (hM : ∀ a : ↥(P.presheaf.stalk p), (stalk_map_via_first_path c₁ c₂ p hp h).hom a
        - (stalk_map_via_second_path c₁ c₂ p hp h).hom a ∈ M)
    (hM₁ : M ≤ Ideal.map (stalk_map_via_second_path c₁ c₂ p hp h).hom J)
    (hM₂ : M ≤ Ideal.map (stalk_map_via_first_path c₁ c₂ p hp h).hom J) :
    Ideal.map (stalk_map_via_first_path c₁ c₂ p hp h).hom J
      = Ideal.map (stalk_map_via_second_path c₁ c₂ p hp h).hom J := by
  refine ideal_map_eq_via_two_sided_stalk_condition c₁ c₂ p hp h J (fun a _ => hM₁ (hM a))
    (fun a _ => ?_)
  have hneg : -((stalk_map_via_first_path c₁ c₂ p hp h).hom a
      - (stalk_map_via_second_path c₁ c₂ p hp h).hom a) ∈ M := Submodule.neg_mem M (hM a)
  rw [neg_sub] at hneg
  exact hM₂ hneg

end section_proof

end ideal_sheaf_smooth_resolution
