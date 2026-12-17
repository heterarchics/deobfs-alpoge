import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_ideal_coprod
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.affine_space_coordinates
import Background.smooth_factorization
import Background.smooth_restriction_pullback
import Background.ideal_sheaf_localization_4
import Background.smooth_invariant_properties
import Background.closed_immersion_retraction
import Background.affine_space_sum_pullback
import Background.smooth_closed_immersion_ext
import Background.affine_space_reindex_iso
import Background.affine_space_extension
import Background.closed_immersion_schemes
import Background.ideal_sheaf_pullback
import Background.monomial_ideal_ordering
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

noncomputable abbrev affine_space_product (k : Type u) [Field k] (M n : ℕ) : Scheme.{u} :=
  affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))

private theorem scheme_appTop_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (s : ↑(Z.presheaf.obj (Opposite.op ⊤))) :
    (ConcreteCategory.hom (Scheme.Hom.appTop (f ≫ g))) s
      = (ConcreteCategory.hom (Scheme.Hom.appTop f))
        ((ConcreteCategory.hom (Scheme.Hom.appTop g)) s) := by
  have h : Scheme.Hom.appTop (f ≫ g) = Scheme.Hom.appTop g ≫ Scheme.Hom.appTop f := by
    simp [Scheme.Hom.appTop]
  rw [h]
  rfl

theorem basic_open_projection_commutes (k : Type u) [Field k] (M n q : ℕ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (D : (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens) :
    affine_space_hom_of_vector_extension k M n q F D ≫ affine_space_reindex_inl k M q = D.ι ≫ affine_space_reindex_inl k M n := by
  refine AffineSpace.hom_ext ?_ ?_
  · rw [Category.assoc, reindex_inl_comp_forget, Category.assoc, reindex_inl_comp_forget, affine_space_extension_compatibility]
  · intro i
    obtain ⟨a⟩ := i
    show (ConcreteCategory.hom (Scheme.Hom.appTop (affine_space_hom_of_vector_extension k M n q F D ≫ affine_space_reindex_inl k M q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        = (ConcreteCategory.hom (Scheme.Hom.appTop (D.ι ≫ affine_space_reindex_inl k M n)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
    rw [scheme_appTop_comp, scheme_appTop_comp, reindex_inl_coord, reindex_inl_coord,
      affine_space_extension_preserves_left_coordinates]

private theorem smooth_descends_open_immersion {X Y Z : Scheme.{u}} (f : X ⟶ Y)
    (i : Y ⟶ Z) [IsOpenImmersion i] (h : Smooth (f ≫ i)) : Smooth f := by
  have hsq : f ≫ i = 𝟙 X ≫ (f ≫ i) := by simp
  have hp : IsPullback f (𝟙 X) i (f ≫ i) := by
    refine IsPullback.of_isLimit (c := Limits.PullbackCone.mk f (𝟙 X) hsq) ?_
    refine Limits.PullbackCone.IsLimit.mk _ (fun s => s.snd) (fun s => ?_) (fun s => ?_)
      (fun s m h₁ h₂ => ?_)
    · have hc : s.fst ≫ i = (s.snd ≫ f) ≫ i := by
        rw [Category.assoc]; exact s.condition
      exact ((cancel_mono i).mp hc).symm
    · simp
    · simpa using h₂
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback hp.flip h

private theorem ideal_sheaf_data_ker_app {Z : Scheme.{u}} (I : Z.IdealSheafData)
    (V : Z.affineOpens) :
    RingHom.ker (Scheme.Hom.app I.subschemeι (V : Z.Opens)).hom = I.ideal V := by
  have hinj : Function.Injective ⇑((I.subschemeObjIso V).inv.hom) := by
    intro a b hab
    have h1 : ((I.subschemeObjIso V).inv ≫ (I.subschemeObjIso V).hom).hom a
        = ((I.subschemeObjIso V).inv ≫ (I.subschemeObjIso V).hom).hom b := by
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, hab]
    simpa using h1
  rw [Scheme.IdealSheafData.subschemeι_app]
  ext x
  simp only [CommRingCat.hom_comp, RingHom.mem_ker, RingHom.coe_comp, Function.comp_apply,
    CommRingCat.hom_ofHom]
  rw [← map_zero ((I.subschemeObjIso V).inv.hom), hinj.eq_iff, Ideal.Quotient.eq_zero_iff_mem]

private theorem ofIdealTop_ideal_top_eq_id {Z : Scheme.{u}} [IsAffine Z]
    (J : Ideal Γ(Z, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop J).ideal ⟨⊤, isAffineOpen_top Z⟩ = J := by
  have h := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).apply_symm_apply J
  rw [Scheme.IdealSheafData.equivOfIsAffine_symm_apply,
    Scheme.IdealSheafData.equivOfIsAffine_apply] at h
  exact h

private theorem ideal_sheaf_data_top_injective {Z : Scheme.{u}} [IsAffine Z] {I J : Z.IdealSheafData}
    (h : I.ideal ⟨⊤, isAffineOpen_top Z⟩ = J.ideal ⟨⊤, isAffineOpen_top Z⟩) : I = J := by
  have hI := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).symm_apply_apply I
  have left_kernel_of_one_minus_eps := (Scheme.IdealSheafData.equivOfIsAffine (X := Z)).symm_apply_apply J
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at hI left_kernel_of_one_minus_eps
  rw [← hI, ← left_kernel_of_one_minus_eps, h]

private theorem ofIdealTop_preserves_sup {Z : Scheme.{u}} [IsAffine Z] (I J : Ideal Γ(Z, ⊤)) :
    Scheme.IdealSheafData.ofIdealTop (I ⊔ J) =
      Scheme.IdealSheafData.ofIdealTop I ⊔ Scheme.IdealSheafData.ofIdealTop J := by
  refine ideal_sheaf_data_top_injective ?_
  simp only [Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, ofIdealTop_ideal_top_eq_id]

private theorem ofIdealTop_comap_commutes {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) (s : Set Γ(Y, ⊤)) :
    (Scheme.IdealSheafData.ofIdealTop (Ideal.span s)).comap f =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop f)) '' s)) := by
  rw [Scheme.IdealSheafData.ofIdealTop_comap_eq_ofIdealTop_map, Ideal.map_span]

private theorem coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_2 (k : Type u) [Field k] (m : ℕ) :
    coordinate_ideal_sheaf_data k m Finset.univ =
      Scheme.IdealSheafData.ofIdealTop
        (Ideal.span (Set.range (fun i : Fin m =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i)))) := by
  rw [coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_3, Finset.coe_univ, Set.image_univ]

private theorem closed_immersion_ker_eq_ofIdealTop {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) [IsClosedImmersion f] :
    Scheme.Hom.ker f =
      Scheme.IdealSheafData.ofIdealTop
        (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop f))) := by
  have : IsIso (Scheme.Hom.toImage f) := inferInstance
  have hc : Scheme.Hom.toImage f ≫ (Scheme.Hom.ker f).subschemeι = f :=
    Scheme.Hom.toImage_imageι f
  have h2 : ∀ z, (CommRingCat.Hom.hom (Scheme.Hom.appTop (inv (Scheme.Hom.toImage f))))
      ((CommRingCat.Hom.hom (Scheme.Hom.appTop (Scheme.Hom.toImage f))) z) = z := by
    intro z
    have hz := (scheme_appTop_comp (inv (Scheme.Hom.toImage f))
      (Scheme.Hom.toImage f) z).symm
    rw [IsIso.inv_hom_id] at hz
    simpa using hz
  have hinj : Function.Injective
      ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (Scheme.Hom.toImage f))) := by
    intro a b hab
    have ha := h2 a
    rw [hab, h2 b] at ha
    exact ha.symm
  have happ : ∀ z, (CommRingCat.Hom.hom (Scheme.Hom.appTop f)) z
      = (CommRingCat.Hom.hom (Scheme.Hom.appTop (Scheme.Hom.toImage f)))
        ((CommRingCat.Hom.hom (Scheme.Hom.appTop ((Scheme.Hom.ker f).subschemeι))) z) := by
    intro z
    conv_lhs => rw [← hc]
    rw [scheme_appTop_comp]
  have h_ker_eq_3 : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop f)) =
      RingHom.ker (CommRingCat.Hom.hom
        (Scheme.Hom.appTop ((Scheme.Hom.ker f).subschemeι))) := by
    ext z
    simp only [RingHom.mem_ker]
    rw [happ z]
    constructor
    · intro hz
      apply hinj
      rw [hz, map_zero]
    · intro hz
      rw [hz, map_zero]
  refine ideal_sheaf_data_top_injective ?_
  rw [ofIdealTop_ideal_top_eq_id,
    ← ideal_sheaf_data_ker_app (Scheme.Hom.ker f) ⟨⊤, isAffineOpen_top Y⟩]
  exact h_ker_eq_3.symm

private theorem coordinate_comap_decomposition (k : Type u) [Field k] (c q : ℕ) :
    (coordinate_ideal_sheaf_data k (c + q) Finset.univ).comap
        (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c q) (Spec (CommRingCat.of k))).hom
      = (coordinate_ideal_sheaf_data k c Finset.univ).comap (affine_space_reindex_inl k c q)
        ⊔ (coordinate_ideal_sheaf_data k q Finset.univ).comap (affine_space_reindex_inr k c q) := by
  have h1 : ∀ i : ULift.{u, 0} (Fin (c + q)),
      (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c q) (Spec (CommRingCat.of k))).hom))
          (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = AffineSpace.coord (Spec (CommRingCat.of k)) ((fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c q).symm i) := by
    intro i
    simp [affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3]
  have h2 : ∀ a : Fin c,
      (CommRingCat.Hom.hom (Scheme.Hom.appTop (affine_space_reindex_inl k c q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a))
        = AffineSpace.coord (Spec (CommRingCat.of k))
            (ULift.up.{u, 0} (Sum.inl a) : ULift.{u, 0} (Fin c ⊕ Fin q)) := by
    intro a
    simp
  have h3 : ∀ b : Fin q,
      (CommRingCat.Hom.hom (Scheme.Hom.appTop (affine_space_reindex_inr k c q)))
          (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b))
        = AffineSpace.coord (Spec (CommRingCat.of k))
            (ULift.up.{u, 0} (Sum.inr b) : ULift.{u, 0} (Fin c ⊕ Fin q)) := by
    intro b
    simp
  have h_set_eq_singleton :
      ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
          (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c q) (Spec (CommRingCat.of k))).hom)) ''
        Set.range (fun i : Fin (c + q) =>
          AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} i))
      = (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (affine_space_reindex_inl k c q))) ''
          Set.range (fun a : Fin c =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} a)))
        ∪ (⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop (affine_space_reindex_inr k c q))) ''
          Set.range (fun b : Fin q =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} b))) := by
    ext x
    simp only [Set.mem_image, Set.mem_range, Set.mem_union]
    constructor
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      rw [h1]
      rcases p_j_eq_two_false : ((fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c q).symm (ULift.up.{u, 0} i)).down with a | b
      · refine Or.inl ⟨_, ⟨a, rfl⟩, ?_⟩
        rw [h2]
        have q_exists : ULift.up.{u, 0} (Sum.inl a : Fin c ⊕ Fin q)
            = (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c q).symm (ULift.up.{u, 0} i) := by
          rw [← p_j_eq_two_false]
        rw [q_exists]
      · refine Or.inr ⟨_, ⟨b, rfl⟩, ?_⟩
        rw [h3]
        have q_exists : ULift.up.{u, 0} (Sum.inr b : Fin c ⊕ Fin q)
            = (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c q).symm (ULift.up.{u, 0} i) := by
          rw [← p_j_eq_two_false]
        rw [q_exists]
    · rintro (⟨y, ⟨a, rfl⟩, rfl⟩ | ⟨y, ⟨b, rfl⟩, rfl⟩)
      · refine ⟨_, ⟨((fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c q) (ULift.up.{u, 0} (Sum.inl a))).down, rfl⟩, ?_⟩
        rw [h1, h2]
        congr 1
        rw [ULift.up_down, Equiv.symm_apply_apply]
      · refine ⟨_, ⟨((fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c q) (ULift.up.{u, 0} (Sum.inr b))).down, rfl⟩, ?_⟩
        rw [h1, h3]
        congr 1
        rw [ULift.up_down, Equiv.symm_apply_apply]
  rw [coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_2, coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_2,
    coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_2, ofIdealTop_comap_commutes, ofIdealTop_comap_commutes,
    ofIdealTop_comap_commutes, ← ofIdealTop_preserves_sup, ← Ideal.span_union, h_set_eq_singleton]

theorem smoothness_extension_closed_immersion (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u}) (k : Type u) [Field k]
    {A A' : Scheme.{u}} [IsAffine A] [IsAffine A'] (M c n q : ℕ)
    (ρ : A ⟶ affine_space k (ULift.{u, 0} (Fin M))) [IsClosedImmersion ρ]
    (hρ : smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M))) ρ c)
    (g : A' ⟶ A)
    (ρ' : A' ⟶ affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))) [IsClosedImmersion ρ']
    (hcomm : ρ' ≫ affine_space_reindex_inl k M n = g ≫ ρ)
    (F : Fin q →
      ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (Δ : ↑((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).presheaf.obj (Opposite.op ⊤)))
    (existence_of_differentiable_determinant_function : RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ')) =
      Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appTop (affine_space_reindex_inl k M n)))
          (RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.appTop ρ))) ⊔
        Ideal.span (Set.range F))
    (hD : ρ' ⁻¹ᵁ ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) = ⊤)
    (hsmooth : Smooth (affine_space_hom_of_vector_extension k M n q F
      ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ))) :
    smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin n))) ρ' (c + q) := by
  classical
  have h_is_affine_3 : IsAffine
      (((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).toScheme) :=
    (isAffineOpen_top (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n)))).basicOpen Δ
  have additive_surjective_kernel_lattice : Scheme.Hom.ker ρ' =
      (Scheme.Hom.ker ρ).comap (affine_space_reindex_inl k M n) ⊔
        Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F)) := by
    rw [closed_immersion_ker_eq_ofIdealTop ρ', existence_of_differentiable_determinant_function, ofIdealTop_preserves_sup,
      closed_immersion_ker_eq_ofIdealTop ρ, Scheme.IdealSheafData.ofIdealTop_comap_eq_ofIdealTop_map]
  have h_finite_dim_2 : (coordinate_ideal_sheaf_data k q Finset.univ).comap
        (affine_space_hom_of_vector_extension k M n q F ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
          ≫ affine_space_reindex_inr k M q)
      = (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap
          ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι := by
    have h_set_eq_singleton :
        ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
            (affine_space_hom_of_vector_extension k M n q F
              ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
              ≫ affine_space_reindex_inr k M q))) ''
          Set.range (fun j : Fin q =>
            AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} j))
        = ⇑(CommRingCat.Hom.hom (Scheme.Hom.appTop
            ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι)) ''
          Set.range F := by
      rw [← Set.range_comp, ← Set.range_comp]
      refine congrArg Set.range (funext fun j => ?_)
      show (ConcreteCategory.hom (Scheme.Hom.appTop
            (affine_space_hom_of_vector_extension k M n q F
              ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
              ≫ affine_space_reindex_inr k M q)))
            (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up.{u, 0} j))
          = (ConcreteCategory.hom (Scheme.Hom.appTop
              ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ).ι)) (F j)
      rw [scheme_appTop_comp, reindex_inr_coord, affine_space_extension_new_coordinates]
    rw [coordinate_ideal_sheaf_data_eq_ideal_sheaf_smooth_resolution_2, ofIdealTop_comap_commutes,
      ofIdealTop_comap_commutes, h_set_eq_singleton]
  intro x
  obtain ⟨U₀, hU₀, q₀, term_ejisuc, term_csxlzc, obtain_result_5⟩ := hρ (g.base x)
  have := term_ejisuc
  have h_pair_in_s_2 : (affine_space_reindex_inl k M n).base (ρ'.base x) ∈ U₀ := by
    have hb : (ρ' ≫ affine_space_reindex_inl k M n).base x = (g ≫ ρ).base x := by rw [hcomm]
    simpa using (hb ▸ hU₀ : _)
  have pair_in_set : ρ'.base x ∈
      (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ := by
    have hx : x ∈ ρ' ⁻¹ᵁ ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) := by
      rw [hD]; trivial
    exact hx
  set U : (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).Opens :=
    (affine_space_reindex_inl k M n ⁻¹ᵁ U₀) ⊓
      ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ) with submatrix_def
  have h_u_le_d : U ≤ (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ := by
    rw [submatrix_def]; exact inf_le_right
  set G : U.toScheme ⟶ affine_space k (ULift.{u, 0} (Fin M ⊕ Fin q)) :=
    (affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).homOfLE h_u_le_d ≫
      affine_space_hom_of_vector_extension k M n q F ((affine_space k (ULift.{u, 0} (Fin M ⊕ Fin n))).basicOpen Δ)
    with h_zero
  have h_reindex_eq_2 : G ≫ affine_space_reindex_inl k M q = U.ι ≫ affine_space_reindex_inl k M n := by
    rw [h_zero, Category.assoc, basic_open_projection_commutes, ← Category.assoc, Scheme.homOfLE_ι]
  have hsub : Set.range ⇑G.base ⊆ Set.range ⇑(affine_space_reindex_inl k M q ⁻¹ᵁ U₀).ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro y ⟨z, rfl⟩
    have hz : (G ≫ affine_space_reindex_inl k M q).base z = (U.ι ≫ affine_space_reindex_inl k M n).base z := by rw [h_reindex_eq_2]
    have hz' : (affine_space_reindex_inl k M q).base (G.base z) = (affine_space_reindex_inl k M n).base (U.ι.base z) := by
      simpa using hz
    show (affine_space_reindex_inl k M q).base (G.base z) ∈ U₀
    rw [hz']
    have h_mem_u : U.ι.base z ∈ U := z.2
    exact h_mem_u.1
  set L : U.toScheme ⟶ (affine_space_reindex_inl k M q ⁻¹ᵁ U₀).toScheme :=
    IsOpenImmersion.lift (affine_space_reindex_inl k M q ⁻¹ᵁ U₀).ι G hsub with hessian_def
  have reindex_eq_g : L ≫ (affine_space_reindex_inl k M q ⁻¹ᵁ U₀).ι = G :=
    IsOpenImmersion.lift_fac _ _ hsub
  have h_smooth_13 : Smooth G := by
    rw [h_zero]
    have := hsmooth
    infer_instance
  have smooth_inst : Smooth L := by
    refine smooth_descends_open_immersion L (affine_space_reindex_inl k M q ⁻¹ᵁ U₀).ι ?_
    rw [reindex_eq_g]; exact h_smooth_13
  set P : (affine_space_reindex_inl k M q ⁻¹ᵁ U₀).toScheme ⟶ affine_space k (ULift.{u, 0} (Fin c ⊕ Fin q)) :=
    affine_space_hom_extension k M q c U₀ q₀ with h_p_def_3
  have h_smooth_9 : Smooth P := hom_extension_smooth aeval_homogeneous_scaling_span_integrality_transcendence k M q c U₀ q₀ term_csxlzc
  set invert_coordinate : U.toScheme ⟶ affine_space k (ULift.{u, 0} (Fin (c + q))) :=
    L ≫ P ≫ (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} c q) (Spec (CommRingCat.of k))).hom
    with with_hyp
  refine ⟨U, ⟨h_pair_in_s_2, pair_in_set⟩, invert_coordinate, ?_, ?_, ?_⟩
  · have := smooth_inst
    have := h_smooth_9
    rw [with_hyp]
    infer_instance
  · rw [with_hyp, Category.assoc, Category.assoc,
      reindex_iso_compat_spec_zero_section, h_p_def_3, hom_extension_commutes_with_projection, ← Category.assoc,
      reindex_eq_g, h_zero, Category.assoc, affine_space_extension_compatibility, ← Category.assoc, Scheme.homOfLE_ι]
  · have hA : (coordinate_ideal_sheaf_data k c Finset.univ).comap (L ≫ P ≫ affine_space_reindex_inl k c q)
        = (Scheme.Hom.ker ρ).comap (U.ι ≫ affine_space_reindex_inl k M n) := by
      rw [h_p_def_3, ← hom_extension_restricts_correctly k M q c U₀ q₀ term_csxlzc,
        Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, ← obtain_result_5,
        ideal_sheaf_data_restrict_eq_comap, ← Scheme.IdealSheafData.comap_comp,
        ← Scheme.IdealSheafData.comap_comp, Category.assoc, morphismRestrict_ι,
        ← Category.assoc, reindex_eq_g, h_reindex_eq_2]
    have hB : (coordinate_ideal_sheaf_data k q Finset.univ).comap (L ≫ P ≫ affine_space_reindex_inr k c q)
        = (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap U.ι := by
      rw [h_p_def_3, hom_extension_commutes_with_coprojection, ← Category.assoc, reindex_eq_g, h_zero, Category.assoc,
        Scheme.IdealSheafData.comap_comp, h_finite_dim_2, ← Scheme.IdealSheafData.comap_comp,
        Scheme.homOfLE_ι]
    have key : (coordinate_ideal_sheaf_data k (c + q) Finset.univ).comap invert_coordinate
        = (coordinate_ideal_sheaf_data k c Finset.univ).comap (L ≫ P ≫ affine_space_reindex_inl k c q)
          ⊔ (coordinate_ideal_sheaf_data k q Finset.univ).comap (L ≫ P ≫ affine_space_reindex_inr k c q) := by
      rw [with_hyp, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp,
        coordinate_comap_decomposition, Scheme.IdealSheafData.comap_sup,
        Scheme.IdealSheafData.comap_sup]
      simp only [← Scheme.IdealSheafData.comap_comp]
    have graded_eigenvector_fixed : ideal_sheaf_data_restrict (Scheme.Hom.ker ρ') U
        = (Scheme.Hom.ker ρ).comap (U.ι ≫ affine_space_reindex_inl k M n)
          ⊔ (Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range F))).comap U.ι := by
      rw [ideal_sheaf_data_restrict_eq_comap, additive_surjective_kernel_lattice, Scheme.IdealSheafData.comap_sup,
        ← Scheme.IdealSheafData.comap_comp]
    rw [graded_eigenvector_fixed, key, hA, hB]

theorem smooth_closed_immersion_extension_from_affine_smooth (aeval_homogeneous_scaling_span_integrality_transcendence : affine_space_smooth_ideal_sheaf_smooth_resolution_4.{u})
    (hgr : smooth_local_embedding_statement.{u}) : smooth_closed_immersion_extension_prop.{u} := by
  intro k _ _ X Y A weierstrassP_toK indexed_family_pullback_along_sigma analytic_apply_shift _ _ _ _ i _ hi M c ρ _ hρ h_teichmuller_mem r h _ hh y
  obtain ⟨V, hyV, h_affine_open_4, A', h_admissibility, h_witness_96, h_witness_91, obtain_result, h_last_witness_3, g, h_g_exists, h_obtain_2, j, h_j_bound_4,
    h_decomp_tuple, n, q, decomp_component_2, σ, h_extra_71, h_component_2, F, Δ, h_sigma_additive, galois_stab_snd, h_delta_bound_3⟩ :=
      hgr k X Y A weierstrassP_toK indexed_family_pullback_along_sigma analytic_apply_shift i hi M ρ hρ r h hh y
  have := h_witness_96
  have := h_extra_71
  refine ⟨V, hyV, h_affine_open_4, A', h_admissibility, h_witness_96, h_witness_91, obtain_result, h_last_witness_3, g, h_g_exists, h_obtain_2, j, h_j_bound_4, h_decomp_tuple,
    n, by omega, ?_⟩
  intro N hN
  obtain ⟨p, rfl⟩ : ∃ p, N = n + p := ⟨N - n, by omega⟩
  rw [show M + (n + p) = M + n + p from by omega,
    show c + (n + p - r) = c + q + p from by omega]
  have hcc : smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin M ⊕ Fin n)))
      σ (c + q) :=
    smoothness_extension_closed_immersion aeval_homogeneous_scaling_span_integrality_transcendence k M c n q ρ h_teichmuller_mem g σ h_component_2 F Δ h_sigma_additive galois_stab_snd h_delta_bound_3
  have h_smooth_restriction : smooth_restriction_kernel_properties (affine_space_projection k (ULift.{u, 0} (Fin (M + n))))
      (σ ≫ (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} M n) (Spec (CommRingCat.of k))).hom)
      (c + q) :=
    smooth_restriction_kernel_properties.property_isomorphism_transport hcc
      (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} M n) (Spec (CommRingCat.of k)))
      (affine_space_projection k (ULift.{u, 0} (Fin (M + n))))
      (reindex_iso_compat_spec_zero_section k (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} M n))
  have : IsClosedImmersion
      (σ ≫ (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} M n) (Spec (CommRingCat.of k))).hom) :=
    inferInstance
  have h_r_a_bound := smooth_restriction_kernel_properties.property_preserved_under_composed_extension aeval_homogeneous_scaling_span_integrality_transcendence k
      (σ ≫ (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} M n) (Spec (CommRingCat.of k))).hom) p h_smooth_restriction
  refine ⟨(σ ≫ (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} M n) (Spec (CommRingCat.of k))).hom) ≫
      affine_space_incl_left k (M + n) p ≫
        (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} (M + n) p) (Spec (CommRingCat.of k))).hom,
    inferInstance, ?_, h_r_a_bound⟩
  have forall_index_leq : affine_space_incl_left k (M + n) p ≫
      (affine_space_reindex_iso_ideal_sheaf_smooth_resolution_3 (fin_sum_fin_equiv_ideal_sheaf_smooth_resolution_3.{u} (M + n) p) (Spec (CommRingCat.of k))).hom ≫
        affine_space_projection k (ULift.{u, 0} (Fin (M + n + p)))
      = affine_space_projection k (ULift.{u, 0} (Fin (M + n))) := by
    rw [reindex_iso_compat_spec_zero_section, incl_left_comp_proj]
  simp only [Category.assoc]
  rw [forall_index_leq, reindex_iso_compat_spec_zero_section, ← reindex_inl_comp_forget, ← Category.assoc,
    h_component_2, Category.assoc, hρ, h_obtain_2]

end ideal_sheaf_smooth_resolution

end
