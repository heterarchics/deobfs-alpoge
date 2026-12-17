import Mathlib
import Background.blowup_factorization
import Background.difference_ideal_sheaf
import Background.ideal_sheaf_comap_support
import Background.lifted_chart_cover
import Background.ideal_sheaf_restriction_2
import Background.chart_restrict_ideal
import Background.variable_ideal_rees_algebra
import Background.sheaf_domain_restriction
import Background.ideal_sheaf_comap_support_3
import Background.smooth_subscheme_covering
import Background.affine_space_evaluation
import Background.affine_open_ideal_vars
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_pullback
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem iso_inv_is_surjective {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Surjective (CommRingCat.Hom.hom e.inv) := by
  intro a
  refine ⟨CommRingCat.Hom.hom e.hom a, ?_⟩
  simp

private theorem subscheme_inclusion_surjective {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens) :
    Function.Surjective (CommRingCat.Hom.hom (I.subschemeι.app (U : Y.Opens))) := by
  rw [Scheme.IdealSheafData.subschemeι_app, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
    RingHom.coe_comp]
  exact (iso_inv_is_surjective (I.subschemeObjIso U)).comp Ideal.Quotient.mk_surjective

theorem subscheme_locally_noetherian {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (I : Y.IdealSheafData) : IsLocallyNoetherian I.subscheme := by
  refine isLocallyNoetherian_of_affine_cover
    (S := fun U : Y.affineOpens =>
      (⟨I.subschemeι ⁻¹ᵁ (U : Y.Opens), subscheme_preimage_of_affine_open_is_affine_open I U.2⟩ :
        I.subscheme.affineOpens)) ?_ ?_
  · ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hx : I.subschemeι.base x ∈ (⨆ V : Y.affineOpens, (V : Y.Opens)) := by
      rw [iSup_affineOpens_eq_top Y]
      trivial
    obtain ⟨V, hV⟩ := Opens.mem_iSup.mp hx
    exact Opens.mem_iSup.mpr ⟨V, hV⟩
  · intro U
    have := IsLocallyNoetherian.component_noetherian U
    exact isNoetherianRing_of_surjective _ _ _ (subscheme_inclusion_surjective I U)

theorem vanishing_locus_complement {Y : Scheme.{u}} (D : Y.IdealSheafData)
    (U : Y.Opens) (x : Y) (hx : x ∈ U) (h : ideal_sheaf_data_restrict D U = ⊤) : x ∉ D.support :=
  Scheme.IdealSheafData.comap_top_not_mem_support D h hx

private theorem ideal_map_injective_with_retraction {R S : CommRingCat.{u}} (f : R ⟶ S) (g : S ⟶ R)
    (hfg : f ≫ g = 𝟙 R) {I J : Ideal R}
    (hIJ : Ideal.map (CommRingCat.Hom.hom f) I = Ideal.map (CommRingCat.Hom.hom f) J) : I = J := by
  have key : ∀ K : Ideal R,
      Ideal.map (CommRingCat.Hom.hom g) (Ideal.map (CommRingCat.Hom.hom f) K) = K := by
    intro K
    rw [Ideal.map_map, ← CommRingCat.hom_comp, hfg, CommRingCat.hom_id, Ideal.map_id]
  rw [← key I, hIJ, key J]

private theorem presheaf_map_identity_on_opens {Y : Scheme.{u}} {P : (Y.Opens)ᵒᵖ} (f : P ⟶ P) :
    Y.presheaf.map f = 𝟙 (Y.presheaf.obj P) := by
  have hf : f = 𝟙 P := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [hf, CategoryTheory.Functor.map_id]

private theorem presheaf_map_composite_is_identity {Y : Scheme.{u}} {P Q R : (Y.Opens)ᵒᵖ}
    (f : P ⟶ Q) (g : Q ⟶ R) (h : R ⟶ P) :
    (Y.presheaf.map f ≫ Y.presheaf.map g) ≫ Y.presheaf.map h = 𝟙 (Y.presheaf.obj P) := by
  rw [← Y.presheaf.map_comp, ← Y.presheaf.map_comp]
  exact presheaf_map_identity_on_opens _

theorem ideal_sheaf_data_equal_on_affine_open {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (V : Y.affineOpens) (h : ideal_sheaf_data_restrict A (V : Y.Opens) = ideal_sheaf_data_restrict B (V : Y.Opens)) :
    A.ideal V = B.ideal V := by
  have : IsAffine (Scheme.Opens.toScheme (V : Y.Opens)) := V.2
  have e : (⊤ : (Scheme.Opens.toScheme (V : Y.Opens)).Opens) ≤
      Scheme.Opens.ι (V : Y.Opens) ⁻¹ᵁ (V : Y.Opens) := by
    intro x _
    exact x.2
  have h' : A.comap (Scheme.Opens.ι (V : Y.Opens)) = B.comap (Scheme.Opens.ι (V : Y.Opens)) := by
    simpa only [ideal_sheaf_data_restrict_eq_comap] using h
  have hA := AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict A
    (Scheme.Opens.ι (V : Y.Opens)) V ⟨⊤, isAffineOpen_top _⟩ e
  have hB := AlgebraicGeometry.Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict B
    (Scheme.Opens.ι (V : Y.Opens)) V ⟨⊤, isAffineOpen_top _⟩ e
  rw [h'] at hA
  refine (ideal_map_injective_with_retraction
    (Scheme.Hom.appLE (Scheme.Opens.ι (V : Y.Opens)) (V : Y.Opens) ⊤ e)
    (Scheme.Opens.topIso (V : Y.Opens)).hom ?_ (hB.symm.trans hA)).symm
  simp [AlgebraicGeometry.Scheme.Hom.appLE]
  exact presheaf_map_composite_is_identity _ _ _

private def ideal_colon_def {R : Type*} [CommRing R] (J : Ideal R) (x : R) : Ideal R where
  carrier := {r | r * x ∈ J}
  add_mem' := fun {a b} ha hb => by
    show (a + b) * x ∈ J
    rw [add_mul]
    exact J.add_mem ha hb
  zero_mem' := by
    show (0 : R) * x ∈ J
    rw [zero_mul]
    exact J.zero_mem
  smul_mem' := fun c a ha => by
    show (c • a) * x ∈ J
    rw [smul_eq_mul, mul_assoc]
    exact J.mul_mem_left c ha

private theorem ideal_colon_mem_iff {R : Type*} [CommRing R] (J : Ideal R) (x r : R) :
    r ∈ ideal_colon_def J x ↔ r * x ∈ J := Iff.rfl

private theorem localization_away_power_torsion {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (f : R) [IsLocalization.Away f S] (J : Ideal R) (x : R)
    (hx : algebraMap R S x ∈ Ideal.map (algebraMap R S) J) : ∃ n : ℕ, f ^ n * x ∈ J := by
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f) S] at hx
  obtain ⟨⟨a, m⟩, hxa⟩ := hx
  rw [← map_mul] at hxa
  obtain ⟨c, hcx⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) S).mp hxa
  obtain ⟨q, hq⟩ := m.2
  obtain ⟨p, hp⟩ := c.2
  refine ⟨p + q, ?_⟩
  have key : f ^ (p + q) * x = (c : R) * (x * (m : R)) := by
    rw [← hp, ← hq]; ring
  rw [key, hcx]
  exact J.mul_mem_left _ a.2

private theorem ideal_sheaf_data_local_le_global {Y : Scheme.{u}} {ι : Type*}
    (A B : Y.IdealSheafData) (U : ι → Y.Opens) (hU : (⨆ i, U i) = ⊤)
    (h : ∀ i, ideal_sheaf_data_restrict A (U i) = ideal_sheaf_data_restrict B (U i))
    (V : Y.affineOpens) : A.ideal V ≤ B.ideal V := by
  intro x hx
  have hV : IsAffineOpen (V : Y.Opens) := V.2
  obtain ⟨T, hT⟩ :
      ∃ T : Ideal ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens))),
        ∀ r, r ∈ T ↔ r * x ∈ B.ideal V :=
    ⟨ideal_colon_def (B.ideal V) x, ideal_colon_mem_iff (B.ideal V) x⟩
  have hcover : (V : Y.Opens) ≤
      ⨆ g : (T : Set ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))),
        Y.basicOpen (g : ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) := by
    intro y hy
    have hy' : y ∈ (⨆ i, U i) := by rw [hU]; trivial
    obtain ⟨i, hyi⟩ := Opens.mem_iSup.mp hy'
    obtain ⟨f, h_deriv_ne, hyf⟩ := hV.exists_basicOpen_le (⟨y, hyi⟩ : ↥(U i)) hy
    have hAB : A.ideal (Y.affineBasicOpen f) = B.ideal (Y.affineBasicOpen f) :=
      ideal_sheaf_data_equal_on_affine_open A B (Y.affineBasicOpen f)
        (ideal_sheaf_localization_agree h_deriv_ne (h i))
    have := hV.isLocalization_basicOpen f
    have halg : algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f))) =
        (Y.presheaf.map (CategoryTheory.homOfLE (Y.basicOpen_le f)).op).hom := rfl
    have hmem : algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f))) x ∈
        Ideal.map (algebraMap ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))
          ↑(Y.presheaf.obj (Opposite.op (Y.basicOpen f)))) (B.ideal V) := by
      rw [halg, B.map_ideal_basicOpen V f, ← hAB, ← A.map_ideal_basicOpen V f]
      exact Ideal.mem_map_of_mem _ hx
    obtain ⟨n, hn⟩ := localization_away_power_torsion f (B.ideal V) x hmem
    have h_cutoff_estimate : f ^ (n + 1) ∈ T := by
      have hmul : f ^ (n + 1) * x ∈ B.ideal V := by
        have hfx : f ^ (n + 1) * x = f * (f ^ n * x) := by ring
        rw [hfx]
        exact Ideal.mul_mem_left _ _ hn
      exact (hT _).mpr hmul
    have hyg : y ∈ Y.basicOpen (f ^ (n + 1)) := by
      rw [AlgebraicGeometry.Scheme.basicOpen_pow]
      · exact hyf
      · exact Nat.succ_pos n
    exact Opens.mem_iSup.mpr ⟨⟨f ^ (n + 1), h_cutoff_estimate⟩, hyg⟩
  have h_deformation : Ideal.span (T : Set ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) = ⊤ :=
    hV.self_le_iSup_basicOpen_iff.mp hcover
  have h_t_eq_top : T = ⊤ := by
    rw [← Ideal.span_eq T, h_deformation]
  have h1 : (1 : ↑(Y.presheaf.obj (Opposite.op (V : Y.Opens)))) ∈ T := by
    rw [h_t_eq_top]; exact Submodule.mem_top
  have h2 := (hT 1).mp h1
  rwa [one_mul] at h2

theorem ideal_sheaf_data_eq_of_cover_ideal_sheaf_smooth_resolution {Y : Scheme.{u}} {ι : Type*}
    (A B : Y.IdealSheafData) (U : ι → Y.Opens) (hU : (⨆ i, U i) = ⊤)
    (h : ∀ i, ideal_sheaf_data_restrict A (U i) = ideal_sheaf_data_restrict B (U i)) : A = B :=
  AlgebraicGeometry.Scheme.IdealSheafData.ext
    (funext fun V =>
      le_antisymm (ideal_sheaf_data_local_le_global A B U hU h V)
        (ideal_sheaf_data_local_le_global B A U hU (fun i => (h i).symm) V))

theorem ideal_sheaf_data_eq_of_pointwise_cover {Y : Scheme.{u}} (A B : Y.IdealSheafData)
    (h : ∀ x : Y, ∃ U : Y.Opens, x ∈ U ∧ ideal_sheaf_data_restrict A U = ideal_sheaf_data_restrict B U) : A = B := by
  choose U hxU hAB using h
  refine ideal_sheaf_data_eq_of_cover_ideal_sheaf_smooth_resolution A B U ?_ hAB
  ext x
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  exact Opens.mem_iSup.mpr ⟨x, hxU x⟩

private theorem subscheme_map_sends_ideal_to_zero {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens) (V : I.subscheme.Opens)
    (e : V ≤ (Opens.map I.subschemeι.base).obj (U : Y.Opens))
    {t : ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens)))} (ht : t ∈ I.ideal U) :
    (CommRingCat.Hom.hom (I.subschemeι.appLE (U : Y.Opens) V e)) t = 0 := by
  have happ : (CommRingCat.Hom.hom (I.subschemeι.app (U : Y.Opens))) t = 0 := by
    rw [Scheme.IdealSheafData.subschemeι_app, CommRingCat.hom_comp, RingHom.comp_apply,
      CommRingCat.hom_ofHom, Ideal.Quotient.eq_zero_iff_mem.mpr ht, map_zero]
  have hcomp : I.subschemeι.appLE (U : Y.Opens) V e =
      I.subschemeι.app (U : Y.Opens) ≫ I.subscheme.presheaf.map (homOfLE e).op := rfl
  rw [hcomp, CommRingCat.hom_comp, RingHom.comp_apply, happ, map_zero]

private theorem ideal_trivial_if_unit_is_zero {Y : Scheme.{u}} (I : Y.IdealSheafData)
    (U : Y.affineOpens)
    (h1 : (1 : ↑(I.subscheme.presheaf.obj
      (Opposite.op ((Opens.map I.subschemeι.base).obj (U : Y.Opens))))) = 0) :
    I.ideal U = ⊤ := by
  have happ : (CommRingCat.Hom.hom (I.subschemeι.app (U : Y.Opens))) 1 = 0 := by
    rw [map_one]
    exact h1
  rw [Scheme.IdealSheafData.subschemeι_app, CommRingCat.hom_comp, RingHom.comp_apply,
    CommRingCat.hom_ofHom] at happ
  have h2 := congrArg (CommRingCat.Hom.hom (I.subschemeObjIso U).hom) happ
  have h4 : (CommRingCat.Hom.hom (I.subschemeObjIso U).hom) 0 = 0 := map_zero _
  have h5 := CommRingCat.hom_inv_apply (I.subschemeObjIso U)
      ((Ideal.Quotient.mk (I.ideal U)) (1 : ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens)))))
  have h3 : (Ideal.Quotient.mk (I.ideal U))
      (1 : ↑(Y.presheaf.obj (Opposite.op (U : Y.Opens)))) = 0 :=
    h5.symm.trans (h2.trans h4)
  exact (Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h3)

theorem singleton_index_in_support_finset {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (hU : IsAffineOpen U)
    (c : tale_chart_data p U m) (Z H : X.IdealSheafData) (S : Finset (Fin m)) (a : Fin m)
    (h_intro_var_35 : H ≤ Z) (hH : ideal_sheaf_data_restrict H U = c.pullback_ideal {a})
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (x : X) (hxU : x ∈ U) (h_is_integral_17 : x ∈ Z.support) : a ∈ S := by
  by_contra ha
  obtain ⟨i, hi⟩ := fin_compl_order_embedding_surjective_onto_compl m S ha
  have h_choose_19 := c.ideal_sheaf_data_span hU H {a} hH
  have h_sum_elim_mem : c.mv_polynomial_var_image a ∈ H.ideal ⟨U, hU⟩ := by
    rw [h_choose_19]
    refine Ideal.subset_span ⟨a, ?_, rfl⟩
    simp
  have hmem : c.mv_polynomial_var_image a ∈ Z.ideal ⟨U, hU⟩ := h_intro_var_35 ⟨U, hU⟩ h_sum_elim_mem
  have hV : IsAffineOpen ((Opens.map Z.subschemeι.base).obj U) :=
    subscheme_preimage_of_affine_open_is_affine_open Z hU
  have hypothesis_name : (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S morphism_evaluation_at_points).mv_polynomial_var_image i = 0 := by
    rw [tale_chart_data.chart_restrict_vector_coord, hi]
    exact subscheme_map_sends_ideal_to_zero Z ⟨U, hU⟩ _ _ hmem
  have hnz := covering_nonzero_divisors hV (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU Z S morphism_evaluation_at_points) i
  have h1 := (mem_nonZeroDivisors_iff.mp hnz).1 1 (by rw [hypothesis_name, zero_mul])
  have htop : Z.ideal ⟨U, hU⟩ = ⊤ := ideal_trivial_if_unit_is_zero Z ⟨U, hU⟩ h1
  exact vanishing_locus_complement Z U x hxU
    ((Scheme.IdealSheafData.comap_top_iff_ideal_top Z hU).mpr htop) h_is_integral_17

private theorem lift_to_closed_immersion {X X₁ S : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (j : S ⟶ X) [AlgebraicGeometry.IsClosedImmersion j] (H : X.IdealSheafData)
    (existence_of_differentiable_determinant_function : j.ker = H) :
    ∃ q : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme ⟶ S,
      q ≫ j = (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ≫ π := by
  subst existence_of_differentiable_determinant_function
  exact ideal_sheaf_closed_immersion_factorization j π Z

theorem lift_to_ideal_subscheme {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    ∃ q : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme ⟶ H.subscheme,
      q ≫ H.subschemeι = (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ≫ π :=
  lift_to_closed_immersion π Z H.subschemeι H
    (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι H)

def ideal_subscheme_lift {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    (ideal_sheaf_data_ker_of_morphism π Z H).subscheme ⟶ H.subscheme :=
  (lift_to_ideal_subscheme π Z H).choose

theorem ideal_subscheme_lift_commutes {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z H : X.IdealSheafData) :
    ideal_subscheme_lift π Z H ≫ H.subschemeι = (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ≫ π :=
  (lift_to_ideal_subscheme π Z H).choose_spec

private theorem lift_preserves_quasi_finite {X X₁ S : Scheme.{u}} [IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (H : X.IdealSheafData) (existence_of_differentiable_determinant_function : j.ker = H)
    (hπ : normalized_blowup π Z) (q : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme ⟶ S)
    (hq : q ≫ j = (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ≫ π) :
    normalized_blowup q (Z.comap j) := by
  subst existence_of_differentiable_determinant_function
  have h2 : q ≫ j = ideal_sheaf_pullback_to_closed_subscheme j π Z ≫ j := by
    rw [hq, ideal_sheaf_pullback_commutes]
  have h_eq_q : q = ideal_sheaf_pullback_to_closed_subscheme j π Z := (cancel_mono j).mp h2
  rw [h_eq_q]
  exact ideal_sheaf_pullback_preserves_property j π Z hπ

theorem ideal_lift_preserves_quasi_finite {X X₁ : Scheme.{u}} [IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z H : X.IdealSheafData) (hπ : normalized_blowup π Z) :
    normalized_blowup (ideal_subscheme_lift π Z H) (Z.comap H.subschemeι) :=
  lift_preserves_quasi_finite π Z H.subschemeι H
    (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι H) hπ
    (ideal_subscheme_lift π Z H) (ideal_subscheme_lift_commutes π Z H)

theorem equal_ideal_sheaf_data_gives_iso {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : A = B) :
    ∃ e : A.subscheme ≅ B.subscheme, e.hom ≫ B.subschemeι = A.subschemeι := by
  subst h
  exact ⟨Iso.refl _, by rw [Iso.refl_hom, Category.id_comp]⟩

private theorem subscheme_base_in_support_ideal_sheaf_smooth_resolution_3 {X : Scheme.{u}} (I : X.IdealSheafData)
    (x : I.subscheme) : I.subschemeι.base x ∈ (I.support : Set X) := by
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  exact Set.mem_range_self x

private theorem chart_evaluation_depends_only_on_map {X : Scheme.{u}} {k : Type u} [Field k]
    {p₁ p₂ : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (c₁ : tale_chart_data p₁ U m) (c₂ : tale_chart_data p₂ U m) (h : c₁.map = c₂.map) (T : Finset (Fin m)) :
    c₁.pullback_ideal T = c₂.pullback_ideal T := by
  rw [tale_chart_data.pullback_ideal_eq, tale_chart_data.pullback_ideal_eq]
  exact congrArg (fun f => (coordinate_ideal_sheaf_data k m T).comap f) h

private theorem local_ideal_structure_in_chain {X : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_regular_embedding_2 : locally_generated_by_chart p Z (H :: E)) (D : X.IdealSheafData) (hD : D ∈ E) (y : X)
    (hy : y ∈ Z.support) :
    ∃ (U : X.Opens) (_ : y ∈ U) (_ : IsAffineOpen U) (m : ℕ) (c : tale_chart_data p U m)
      (S : Finset (Fin m)) (_ : ideal_sheaf_data_restrict Z U = c.pullback_ideal S),
      ideal_sheaf_data_restrict H U = ⊤ ∨ ∃ a : Fin m, ideal_sheaf_data_restrict H U = c.pullback_ideal {a} ∧
        (ideal_sheaf_data_restrict D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ ideal_sheaf_data_restrict D U = c.pullback_ideal {b}) := by
  obtain ⟨U, hyU, m, c, valuation_to_absolute_value_valuation_norm_height_bounds, S, hinj, hnone, hsome, morphism_evaluation_at_points⟩ := h_regular_embedding_2 y hy
  obtain ⟨i, hi, h_eisenstein_data⟩ : ∃ (i : ℕ) (h : i < E.length), E[i] = D := List.mem_iff_getElem.mp hD
  have h_finite_family : 0 < (H :: E).length := by rw [List.length_cons]; omega
  have h_lt_length_cons : i + 1 < (H :: E).length := by rw [List.length_cons]; omega
  have h_alg_indep_apply : ∀ t : Fin m, valuation_to_absolute_value_valuation_norm_height_bounds 0 = some t → ideal_sheaf_data_restrict H U = c.pullback_ideal {t} := by
    intro t ht
    have h := hsome 0 h_finite_family t ht
    rw [List.getElem_cons_zero] at h
    exact h
  have term_sckmqo : valuation_to_absolute_value_valuation_norm_height_bounds 0 = none → ideal_sheaf_data_restrict H U = ⊤ := by
    intro ht
    have h := hnone 0 h_finite_family ht
    rw [List.getElem_cons_zero] at h
    exact h
  have hD0 : ∀ t : Fin m, valuation_to_absolute_value_valuation_norm_height_bounds (i + 1) = some t → ideal_sheaf_data_restrict D U = c.pullback_ideal {t} := by
    intro t ht
    have h := hsome (i + 1) h_lt_length_cons t ht
    simp only [List.getElem_cons_succ] at h
    rw [h_eisenstein_data] at h
    exact h
  have h_clearable_product : valuation_to_absolute_value_valuation_norm_height_bounds (i + 1) = none → ideal_sheaf_data_restrict D U = ⊤ := by
    intro ht
    have h := hnone (i + 1) h_lt_length_cons ht
    simp only [List.getElem_cons_succ] at h
    rw [h_eisenstein_data] at h
    exact h
  obtain ⟨V, h_affine_open_4, hyV, h_approx_bound_11⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hyU
  refine ⟨V, hyV, h_affine_open_4, m, c.restrict_embedding_to_smaller_subalgebra h_approx_bound_11, S,
    section_restriction_compat h_approx_bound_11 c Z S morphism_evaluation_at_points, ?_⟩
  cases h0 : valuation_to_absolute_value_valuation_norm_height_bounds 0 with
  | none => exact Or.inl (section_top_restriction_top H h_approx_bound_11 (term_sckmqo h0))
  | some t =>
      refine Or.inr ⟨t, section_restriction_compat h_approx_bound_11 c H {t} (h_alg_indep_apply t h0), ?_⟩
      cases h1 : valuation_to_absolute_value_valuation_norm_height_bounds (i + 1) with
      | none => exact Or.inl (section_top_restriction_top D h_approx_bound_11 (h_clearable_product h1))
      | some t' =>
          refine Or.inr ⟨t', ?_, section_restriction_compat h_approx_bound_11 c D {t'} (hD0 t' h1)⟩
          intro h_norm_sq_nonneg
          subst h_norm_sq_nonneg
          have hz := hinj 0 h_finite_family (i + 1) h_lt_length_cons t' h0 h1
          omega

private theorem no_point_over_trivial_ideal_in_pullback {X X₁ : Scheme.{u}} {k : Type u}
    [Field k] {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X)
    (Z H : X.IdealSheafData) (hπ : normalized_blowup π Z)
    {U : X.Opens} {m : ℕ} (c : tale_chart_data p U m) {S : Finset (Fin m)}
    (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) (h_disjoint_2 : ideal_sheaf_data_restrict H U = ⊤)
    (x : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme)
    (hxU : (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base x ∈ π ⁻¹ᵁ U) : False := by
  obtain ⟨s, hs, hmem⟩ := chosen_lifted_charts_cover π c S hπ morphism_evaluation_at_points
    ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base x) hxU
  have htop : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z H)
      (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).domain = ⊤ :=
    (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).ideal_sheaf_map_domain_top_hypothesis Z H h_disjoint_2
  exact vanishing_locus_complement (ideal_sheaf_data_ker_of_morphism π Z H)
    (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).domain
    ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base x) hmem htop
    (subscheme_base_in_support_ideal_sheaf_smooth_resolution_3 (ideal_sheaf_data_ker_of_morphism π Z H) x)

private theorem blowup_comap_local_agreement {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    [IsLocallyNoetherian X₁] (Z H : X.IdealSheafData)
    (q : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) (x : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme)
    (hx : π.base ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base x) ∉ Z.support) :
    ∃ W : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme.Opens, x ∈ W ∧
      ideal_sheaf_data_restrict ((ideal_sheaf_data_ker_of_morphism π Z D).comap (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι) W =
        ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism q (Z.comap H.subschemeι) (D.comap H.subschemeι)) W := by
  have : IsLocallyNoetherian (ideal_sheaf_data_ker_of_morphism π Z H).subscheme :=
    subscheme_locally_noetherian _
  have := pullback_ideal_quasi_compact_locally_noetherian π Z D
  have := pullback_ideal_quasi_compact_locally_noetherian q
    (Z.comap H.subschemeι) (D.comap H.subschemeι)
  have comap_subscheme_comap : (Z.comap H.subschemeι).comap q
      = (Z.comap π).comap (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hq]
  have hs_witness : ∀ z : X₁, z ∈ (π ⁻¹ᵁ Z.support.compl) → π.base z ∉ Z.support := fun z hz => hz
  have prod_pow_in_set : ∀ z : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme,
      z ∈ ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) →
        q.base z ∉ (Z.comap H.subschemeι).support := by
    intro z hz hmem
    have h1 : z ∈ ((Z.comap H.subschemeι).comap q).support := by
      rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
      exact hmem
    rw [comap_subscheme_comap, AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h1
    have h2 : (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base z ∈ (Z.comap π).support := h1
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at h2
    have h3 : π.base ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base z) ∈ Z.support := h2
    have hz' : π.base ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base z) ∉ Z.support := hz
    exact hz' h3
  refine ⟨(ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl), hx, ?_⟩
  rw [ideal_sheaf_localization_comap (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι
      (ideal_sheaf_data_ker_of_morphism π Z D) (π ⁻¹ᵁ Z.support.compl)
      ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) le_rfl,
    comap_eq_pointwise_off_support π Z D _ hs_witness,
    ← ideal_sheaf_localization_comap (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι
      (D.comap π) (π ⁻¹ᵁ Z.support.compl)
      ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ (π ⁻¹ᵁ Z.support.compl)) le_rfl,
    comap_eq_pointwise_off_support q (Z.comap H.subschemeι)
      (D.comap H.subschemeι) _ prod_pow_in_set,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hq]

private theorem blowup_comap_agreement_on_affine_patch {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} [IsLocallyNoetherian X₁]
    {U : X.Opens} {m : ℕ} {c : tale_chart_data p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : lifted_chart_data π c S s) (hU : IsAffineOpen U) (hB : IsAffineOpen B.domain)
    (Z H : X.IdealSheafData) (hs : s ∈ S) (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S)
    (a : Fin m) (ha : a ∈ S) (map_6 : a ≠ s) (hH : ideal_sheaf_data_restrict H U = c.pullback_ideal {a})
    (D : X.IdealSheafData)
    (h_norm_bound_6 : ideal_sheaf_data_restrict D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ ideal_sheaf_data_restrict D U = c.pullback_ideal {b})
    (q : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ≫ π) :
    ideal_sheaf_data_restrict ((ideal_sheaf_data_ker_of_morphism π Z D).comap (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι)
        ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) =
      ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism q (Z.comap H.subschemeι) (D.comap H.subschemeι))
        ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) := by
  have : IsLocallyNoetherian (ideal_sheaf_data_ker_of_morphism π Z H).subscheme :=
    subscheme_locally_noetherian _
  have := pullback_ideal_quasi_compact_locally_noetherian π Z D
  have := pullback_ideal_quasi_compact_locally_noetherian π Z H
  have := pullback_ideal_quasi_compact_locally_noetherian q
    (Z.comap H.subschemeι) (D.comap H.subschemeι)
  have hsa : s ∉ ({a} : Finset (Fin m)) := by
    simp only [Finset.mem_singleton]
    exact fun h => map_6 h.symm
  obtain ⟨s', hs'⟩ := fin_compl_order_embedding_surjective_onto_compl m ({a} : Finset (Fin m)) hsa
  have h_fg_span : s' ∈ filter_indices_removing_element m S a := mem_filter_indices_of_preimage_in_S m S a hs hs'
  have hZ' : ideal_sheaf_data_restrict (Z.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)
      = (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {a} hH).pullback_ideal (filter_indices_removing_element m S a) :=
    comap_subscheme_ideal_eq_filter c hU Z H S a morphism_evaluation_at_points hH
  have hFa : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism π Z H) B.domain = B.local_deriv_bound.pullback_ideal {a} :=
    B.blowup_ideal_sheaf_compat Z H hs morphism_evaluation_at_points a ha map_6 hH
  have h_poly_exists_6 : (B.restrict_covering_along_morphism hU hB Z H hs morphism_evaluation_at_points a ha map_6 hH s' hs' q hq).local_deriv_bound.map
      = (B.local_deriv_bound.chart_restrict_ideal_sheaf_smooth_resolution_3 hB (ideal_sheaf_data_ker_of_morphism π Z H) {a} hFa).map :=
    B.restrict_covering_map_eq hU hB Z H hs morphism_evaluation_at_points a ha map_6 hH s' hs' q hq
  rcases h_norm_bound_6 with galois_stab_snd | ⟨b, hba, h_param_power_bound⟩
  · have hL : ideal_sheaf_data_restrict ((ideal_sheaf_data_ker_of_morphism π Z D).comap (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι)
        ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ :=
      comap_preserves_trivial_ideal (ideal_sheaf_data_ker_of_morphism π Z H) B.domain
        (ideal_sheaf_data_ker_of_morphism π Z D) (B.ideal_sheaf_map_domain_top_hypothesis Z D galois_stab_snd)
    have hR : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism q (Z.comap H.subschemeι) (D.comap H.subschemeι))
        ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
      have h := (B.restrict_covering_along_morphism hU hB Z H hs morphism_evaluation_at_points a ha map_6 hH s'
          hs' q hq).ideal_sheaf_map_domain_top_hypothesis (Z.comap H.subschemeι)
          (D.comap H.subschemeι) (comap_preserves_trivial_ideal H U D galois_stab_snd)
      exact h
    rw [hL, hR]
  · have hb : b ∉ ({a} : Finset (Fin m)) := by
      simp only [Finset.mem_singleton]
      exact hba
    obtain ⟨b', hb'⟩ := fin_compl_order_embedding_surjective_onto_compl m ({a} : Finset (Fin m)) hb
    have sheaf_restrict_eq_2 : ideal_sheaf_data_restrict D U = c.pullback_ideal {fin_compl_order_embedding m {a} b'} := by
      rw [hb']
      exact h_param_power_bound
    have h_nm : ideal_sheaf_data_restrict (D.comap H.subschemeι) (H.subschemeι ⁻¹ᵁ U)
        = (c.chart_restrict_ideal_sheaf_smooth_resolution_3 hU H {a} hH).pullback_ideal {b'} :=
      tale_chart_data.comap_ideal_sheaf_singleton c hU H {a} hH b' D sheaf_restrict_eq_2
    have hiff : (b = s) ↔ (b' = s') := by
      constructor
      · intro h
        apply (fin_compl_order_embedding m ({a} : Finset (Fin m))).injective
        rw [hb', hs', h]
      · intro h
        rw [← hb', ← hs', h]
    by_cases hbs : b = s
    · have hL : ideal_sheaf_data_restrict ((ideal_sheaf_data_ker_of_morphism π Z D).comap (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι)
          ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
        refine comap_preserves_trivial_ideal (ideal_sheaf_data_ker_of_morphism π Z H) B.domain
          (ideal_sheaf_data_ker_of_morphism π Z D) ?_
        rw [B.ideal_sheaf_map_domain_ite Z D hs morphism_evaluation_at_points b h_param_power_bound, if_pos hbs]
      have hR : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism q (Z.comap H.subschemeι) (D.comap H.subschemeι))
          ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain) = ⊤ := by
        have h := (B.restrict_covering_along_morphism hU hB Z H hs morphism_evaluation_at_points a ha map_6 hH s'
            hs' q hq).ideal_sheaf_map_domain_ite (Z.comap H.subschemeι)
            (D.comap H.subschemeι) h_fg_span hZ' b' h_nm
        rw [if_pos (hiff.mp hbs)] at h
        exact h
      rw [hL, hR]
    · have hL : ideal_sheaf_data_restrict ((ideal_sheaf_data_ker_of_morphism π Z D).comap (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι)
          ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain)
          = (B.local_deriv_bound.chart_restrict_ideal_sheaf_smooth_resolution_3 hB (ideal_sheaf_data_ker_of_morphism π Z H) {a} hFa).pullback_ideal {b'} := by
        refine tale_chart_data.comap_ideal_sheaf_singleton B.local_deriv_bound hB
          (ideal_sheaf_data_ker_of_morphism π Z H) {a} hFa b' (ideal_sheaf_data_ker_of_morphism π Z D) ?_
        rw [B.ideal_sheaf_map_domain_ite Z D hs morphism_evaluation_at_points b h_param_power_bound, if_neg hbs, hb']
      have hR : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism q (Z.comap H.subschemeι) (D.comap H.subschemeι))
          ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ B.domain)
          = (B.restrict_covering_along_morphism hU hB Z H hs morphism_evaluation_at_points a ha map_6 hH s'
              hs' q hq).local_deriv_bound.pullback_ideal {b'} := by
        have h := (B.restrict_covering_along_morphism hU hB Z H hs morphism_evaluation_at_points a ha map_6 hH s'
            hs' q hq).ideal_sheaf_map_domain_ite (Z.comap H.subschemeι)
            (D.comap H.subschemeι) h_fg_span hZ' b' h_nm
        rw [if_neg (fun hxx => hbs (hiff.mpr hxx))] at h
        exact h
      rw [hL, hR]
      exact chart_evaluation_depends_only_on_map
        (B.local_deriv_bound.chart_restrict_ideal_sheaf_smooth_resolution_3 hB (ideal_sheaf_data_ker_of_morphism π Z H) {a} hFa)
        (B.restrict_covering_along_morphism hU hB Z H hs morphism_evaluation_at_points a ha map_6 hH s' hs' q hq).local_deriv_bound
        h_poly_exists_6.symm {b'}

private theorem blowup_comap_local_agreement_in_chart {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (hπ : normalized_blowup π Z)
    (q : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) {U : X.Opens} (hU : IsAffineOpen U) {m : ℕ} (c : tale_chart_data p U m)
    {S : Finset (Fin m)} (morphism_evaluation_at_points : ideal_sheaf_data_restrict Z U = c.pullback_ideal S) {a : Fin m} (ha : a ∈ S)
    (hH : ideal_sheaf_data_restrict H U = c.pullback_ideal {a})
    (h_norm_bound_6 : ideal_sheaf_data_restrict D U = ⊤ ∨ ∃ b : Fin m, b ≠ a ∧ ideal_sheaf_data_restrict D U = c.pullback_ideal {b})
    (x : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme)
    (hxU : (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base x ∈ π ⁻¹ᵁ U) :
    ∃ W : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme.Opens, x ∈ W ∧
      ideal_sheaf_data_restrict ((ideal_sheaf_data_ker_of_morphism π Z D).comap (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι) W =
        ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism q (Z.comap H.subschemeι) (D.comap H.subschemeι)) W := by
  have : IsLocallyNoetherian (ideal_sheaf_data_ker_of_morphism π Z H).subscheme :=
    subscheme_locally_noetherian _
  have := pullback_ideal_quasi_compact_locally_noetherian π Z H
  obtain ⟨s, hs, hmem⟩ := chosen_lifted_charts_cover π c S hπ morphism_evaluation_at_points
    ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base x) hxU
  have map_6 : a ≠ s := by
    intro h_intro_49
    have h_apply_27 : ideal_sheaf_data_restrict H U = c.pullback_ideal {s} := by rw [hH, h_intro_49]
    have hbot := (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).singleton_covering_domain_is_bot
      Z H hs morphism_evaluation_at_points h_apply_27
    have hx0 : x ∈ (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ
        (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).domain := hmem
    rw [hbot] at hx0
    exact hx0
  obtain ⟨V, h_approx_bound_11, h_affine_open_4, hxV⟩ :=
    (choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).exists_affine_open_containing_point_ideal_sheaf_smooth_resolution_5
      ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base x) hmem
  refine ⟨(ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ⁻¹ᵁ V, hxV, ?_⟩
  exact blowup_comap_agreement_on_affine_patch ((choose_lifted_chart π c S hπ morphism_evaluation_at_points s hs).scaled_star_projection V h_approx_bound_11)
    hU h_affine_open_4 Z H hs morphism_evaluation_at_points a ha map_6 hH D h_norm_bound_6 q hq

theorem blowup_comap_global_equality {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_regular_embedding_2 : locally_generated_by_chart p Z (H :: E)) (h_intro_var_35 : H ≤ Z) (hπ : normalized_blowup π Z)
    (q : (ideal_sheaf_data_ker_of_morphism π Z H).subscheme ⟶ H.subscheme)
    (hq : q ≫ H.subschemeι = (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι ≫ π)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (ideal_sheaf_data_ker_of_morphism π Z D).comap (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι =
      ideal_sheaf_data_ker_of_morphism q (Z.comap H.subschemeι) (D.comap H.subschemeι) := by
  refine ideal_sheaf_data_eq_of_pointwise_cover _ _ (fun x => ?_)
  by_cases hx : π.base ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base x) ∈ Z.support
  · obtain ⟨U, hyU, hU, m, c, S, hZc, p_j_eq_two_false⟩ :=
      local_ideal_structure_in_chain p Z H E h_regular_embedding_2 D hD
        (π.base ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base x)) hx
    rcases p_j_eq_two_false with h_disjoint_2 | ⟨a, hH, h_norm_bound_6⟩
    · exact (no_point_over_trivial_ideal_in_pullback π Z H hπ c hZc h_disjoint_2 x hyU).elim
    · exact blowup_comap_local_agreement_in_chart π Z H hπ q hq D hU c hZc
        (singleton_index_in_support_finset hU c Z H S a h_intro_var_35 hH hZc
          (π.base ((ideal_sheaf_data_ker_of_morphism π Z H).subschemeι.base x)) hyU hx) hH h_norm_bound_6 x hyU
  · exact blowup_comap_local_agreement π Z H q hq D x hx

theorem blowup_comap_via_canonical_morphism {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    (p : X ⟶ Spec (CommRingCat.of k)) (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    (h_regular_embedding_2 : locally_generated_by_chart p Z (H :: E)) (h_intro_var_35 : H ≤ Z) (hπ : normalized_blowup π Z)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    (ideal_sheaf_data_ker_of_morphism π Z D).comap (ideal_sheaf_data_ker_of_morphism π Z H).subschemeι =
      ideal_sheaf_data_ker_of_morphism (ideal_subscheme_lift π Z H) (Z.comap H.subschemeι) (D.comap H.subschemeι) :=
  blowup_comap_global_equality p π Z H E h_regular_embedding_2 h_intro_var_35 hπ
    (ideal_subscheme_lift π Z H) (ideal_subscheme_lift_commutes π Z H) D hD

end ideal_sheaf_smooth_resolution

end
