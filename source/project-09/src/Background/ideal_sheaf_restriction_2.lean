import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.scheme_ideal_coprod
import Background.ideal_sheaf_lifting
import Background.locally_principal_ideal_sheaf
import Background.proper_ideal_sheaf_cover
import Background.blowup_factorization
import Background.difference_ideal_sheaf
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_pullback
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem ideal_sheaf_pullback_membership {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [QuasiCompact (complement_support_inclusion_morphism π Z D)]
    (V : X₁.affineOpens) (t : Γ(X₁, V.1))
    (ht : (Z.comap π).ideal V = Ideal.span {t}) (f : Γ(X₁, V.1))
    (hf : t * f ∈ (ideal_sheaf_data_ker_of_morphism π Z D).ideal V) :
    f ∈ (ideal_sheaf_data_ker_of_morphism π Z D).ideal V := by
  obtain ⟨n, hn⟩ := (pushforward_colon_ideal_membership_iff_pow π Z D V t ht (t * f)).mp hf
  refine (pushforward_colon_ideal_membership_iff_pow π Z D V t ht f).mpr ⟨n + 1, ?_⟩
  rw [pow_succ, mul_assoc]
  exact hn

private theorem ideal_sheaf_locally_principal_restriction {X : Scheme.{u}} (I : X.IdealSheafData)
    (U V : X.affineOpens) (e : (V : X.Opens) ≤ (U : X.Opens)) (t : Γ(X, (U : X.Opens)))
    (ht : I.ideal U = Ideal.span {t}) :
    ∃ t' : Γ(X, (V : X.Opens)), I.ideal V = Ideal.span {t'} := by
  have e' : (V : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) := e
  have h := Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict I (𝟙 X) U V e'
  rw [Scheme.IdealSheafData.comap_id] at h
  refine ⟨(Scheme.Hom.appLE (𝟙 X) (U : X.Opens) (V : X.Opens) e').hom t, ?_⟩
  rw [h, ht, Ideal.map_span, Set.image_singleton]

private theorem nonzero_divisor_basic_open_restriction {W : Scheme.{u}} (P : W.affineOpens)
    (d : Γ(W, (P : W.Opens))) {u : Γ(W, (P : W.Opens))}
    (hu : u ∈ nonZeroDivisors Γ(W, (P : W.Opens))) :
    (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
      ∈ nonZeroDivisors Γ(W, W.basicOpen d) := by
  have := P.2.isLocalization_basicOpen d
  have halg : (algebraMap Γ(W, (P : W.Opens)) Γ(W, W.basicOpen d))
      = (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom := rfl
  have h : algebraMap Γ(W, (P : W.Opens)) Γ(W, W.basicOpen d) u
      ∈ nonZeroDivisors Γ(W, W.basicOpen d) :=
    IsLocalization.nonZeroDivisors_le_comap (M := Submonoid.powers d)
      (S := Γ(W, W.basicOpen d)) hu
  rwa [halg] at h

private theorem divisor_of_nonzero_divisor {R : Type u} [CommRing R] {a b : R}
    (hb : b ∈ nonZeroDivisors R) (hab : a ∣ b) : a ∈ nonZeroDivisors R := by
  obtain ⟨c, hc⟩ := hab
  have key : ∀ z : R, a * z = 0 → z = 0 := by
    intro z hz
    refine (mem_nonZeroDivisors_iff.mp hb).1 z ?_
    rw [hc, mul_assoc, mul_comm c z, ← mul_assoc, hz, zero_mul]
  exact mem_nonZeroDivisors_iff.mpr ⟨key, fun z hz => key z (by rw [mul_comm]; exact hz)⟩

private theorem section_vanishing_on_cover {W : Scheme.{u}} (U : W.Opens) (x : Γ(W, U))
    (h : ∀ w ∈ U, ∃ (P : W.Opens) (hP : P ≤ U), w ∈ P ∧
      (W.presheaf.map (homOfLE hP).op).hom x = 0) : x = 0 := by
  classical
  choose P hP hmem house_zero_eq_zero_house_function_and_theta_polynomials using h
  refine TopCat.Sheaf.eq_of_locally_eq' W.sheaf
    (fun w : { w : ↥W // w ∈ U } => P w.1 w.2) U
    (fun w => homOfLE (hP w.1 w.2)) ?_ x 0 ?_
  · exact fun w hw => Opens.mem_iSup.mpr ⟨⟨w, hw⟩, hmem w hw⟩
  · intro w
    rw [map_zero]
    exact house_zero_eq_zero_house_function_and_theta_polynomials w.1 w.2

theorem ideal_sheaf_kernel_le_pullback_kernel {X X₁ S : Scheme.{u}}
    (j : S ⟶ X) (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    j.ker ≤ ((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι ≫ π).ker := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    Scheme.IdealSheafData.le_map_iff_comap_le]
  exact comap_ideal_le_ideal_sheaf_map π Z j.ker

theorem ideal_sheaf_closed_immersion_factorization {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    ∃ q : (ideal_sheaf_data_ker_of_morphism π Z j.ker).subscheme ⟶ S,
      q ≫ j = (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι ≫ π :=
  ⟨AlgebraicGeometry.IsClosedImmersion.lift j ((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι ≫ π)
      (ideal_sheaf_kernel_le_pullback_kernel j π Z),
    AlgebraicGeometry.IsClosedImmersion.lift_fac j _ _⟩

def ideal_sheaf_pullback_to_closed_subscheme {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    (ideal_sheaf_data_ker_of_morphism π Z j.ker).subscheme ⟶ S :=
  (ideal_sheaf_closed_immersion_factorization j π Z).choose

theorem ideal_sheaf_pullback_commutes {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] (π : X₁ ⟶ X) (Z : X.IdealSheafData) :
    ideal_sheaf_pullback_to_closed_subscheme j π Z ≫ j = (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι ≫ π :=
  (ideal_sheaf_closed_immersion_factorization j π Z).choose_spec

theorem ideal_sheaf_pullback_preserves_property {X X₁ S : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [AlgebraicGeometry.IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (h : normalized_blowup π Z) :
    normalized_blowup (ideal_sheaf_pullback_to_closed_subscheme j π Z) (Z.comap j) := by
  have : QuasiCompact (complement_support_inclusion_morphism π Z j.ker) :=
    ideal_sheaf_smooth_resolution.pullback_ideal_quasi_compact_locally_noetherian π Z j.ker
  have hcomap : (Z.comap j).comap (ideal_sheaf_pullback_to_closed_subscheme j π Z)
      = (Z.comap π).comap (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι := by
    rw [← Scheme.IdealSheafData.comap_comp, ideal_sheaf_pullback_commutes,
      Scheme.IdealSheafData.comap_comp]
  refine ⟨?_, ?_⟩
  · rw [hcomap]
    intro x
    obtain ⟨V, t, hxV, -, h_weight_bound_8⟩ := h.1 ((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι.base x)
    refine ⟨⟨(ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens),
      V.2.preimage (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι⟩,
      ((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t, hxV, ?_, ?_⟩
    · have key : ∀ z : Γ((ideal_sheaf_data_ker_of_morphism π Z j.ker).subscheme,
          (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens)),
          z * ((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t = 0 → z = 0 := by
        intro z hz
        have hinj : Function.Injective
            ⇑(((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeObjIso V).hom.hom) := by
          intro A B hAB
          have h1 : ((((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeObjIso V).hom ≫
              ((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeObjIso V).inv).hom) A
              = ((((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeObjIso V).hom ≫
              ((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeObjIso V).inv).hom) B := by
            simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply, hAB]
          simpa using h1
        have h_sheaf_ker_app : ((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι.app (V : X₁.Opens))
            ≫ ((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeObjIso V).hom
            = CommRingCat.ofHom (Ideal.Quotient.mk ((ideal_sheaf_data_ker_of_morphism π Z j.ker).ideal V)) := by
          rw [Scheme.IdealSheafData.subschemeι_app, Category.assoc, Iso.inv_hom_id,
            Category.comp_id]
        have hft : (((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeObjIso V).hom.hom)
            (((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t)
            = Ideal.Quotient.mk ((ideal_sheaf_data_ker_of_morphism π Z j.ker).ideal V) t := by
          have h2 : ((((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι.app (V : X₁.Opens))
              ≫ ((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeObjIso V).hom).hom) t
              = (((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeObjIso V).hom.hom)
                (((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t) := by
            rw [CommRingCat.hom_comp]; rfl
          rw [← h2, h_sheaf_ker_app]
          rfl
        obtain ⟨z₀, hz₀⟩ := Ideal.Quotient.mk_surjective
          ((((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeObjIso V).hom.hom) z)
        have h1 : (((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeObjIso V).hom.hom) z *
            (((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeObjIso V).hom.hom)
              (((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι.app (V : X₁.Opens)).hom t) = 0 := by
          rw [← map_mul, hz, map_zero]
        rw [hft, ← hz₀] at h1
        have h2 : Ideal.Quotient.mk ((ideal_sheaf_data_ker_of_morphism π Z j.ker).ideal V) (z₀ * t) = 0 := by
          rw [map_mul]; exact h1
        have h3 : z₀ * t ∈ (ideal_sheaf_data_ker_of_morphism π Z j.ker).ideal V :=
          (Ideal.Quotient.eq_zero_iff_mem).mp h2
        have h4 : z₀ ∈ (ideal_sheaf_data_ker_of_morphism π Z j.ker).ideal V :=
          ideal_sheaf_pullback_membership π Z j.ker V t h_weight_bound_8 z₀ (by rwa [mul_comm] at h3)
        have h5 : (((ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeObjIso V).hom.hom) z = 0 := by
          rw [← hz₀]
          exact (Ideal.Quotient.eq_zero_iff_mem).mpr h4
        refine hinj ?_
        rw [h5, map_zero]
      rw [mem_nonZeroDivisors_iff]
      exact ⟨fun z hz => key z (by rw [mul_comm]; exact hz), key⟩
    · rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict (Z.comap π)
          (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι V
          ⟨(ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι ⁻¹ᵁ (V : X₁.Opens),
            V.2.preimage (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι⟩ le_rfl,
        h_weight_bound_8, Ideal.map_span, Scheme.Hom.appLE_eq_app, Set.image_singleton]
  · intro W g hg
    have locally_principal : locally_principal_ideal (Z.comap (g ≫ j)) := by
      rw [Scheme.IdealSheafData.comap_comp]
      exact hg
    obtain ⟨a, h_witness_47⟩ : ∃ a : W ⟶ X₁, a ≫ π = g ≫ j :=
      ⟨h.lift (g ≫ j) locally_principal, h.lift_factors_through_pi (g ≫ j) locally_principal⟩
    have h_comap_eq_3 : (Z.comap j).comap g = (Z.comap π).comap a := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h_witness_47]
    have h_log_deriv_zero_2 : (j.ker).comap π ≤ Scheme.Hom.ker a := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le, ← Scheme.Hom.ker_comp, h_witness_47]
      apply Scheme.Hom.le_ker_comp
    have h_det_exists : ideal_sheaf_data_ker_of_morphism π Z j.ker ≤ Scheme.Hom.ker a := by
      have existence_of_differentiable_determinant_function : Scheme.Hom.ker a = Scheme.IdealSheafData.ofIdeals
          (fun U : X₁.affineOpens => RingHom.ker ((a.app (U : X₁.Opens)).hom)) := rfl
      rw [existence_of_differentiable_determinant_function, Scheme.IdealSheafData.le_ofIdeals_iff]
      intro V s hs
      rw [RingHom.mem_ker]
      refine section_vanishing_on_cover (a ⁻¹ᵁ (V : X₁.Opens)) ((a.app (V : X₁.Opens)).hom s) ?_
      intro w hw
      obtain ⟨V₀, t₀, h_open, -, h_v0_exists⟩ := h.1 (a.base w)
      obtain ⟨c, hcle, h_not_mem⟩ :=
        V.2.exists_basicOpen_le (⟨a.base w, h_open⟩ : ↥(V₀ : X₁.Opens)) hw
      obtain ⟨P₀, u, hg_witness, h_prop_7, h_decomposition_2⟩ := hg w
      have hwc : w ∈ a ⁻¹ᵁ (X₁.basicOpen c) := h_not_mem
      obtain ⟨d, h_moller_cond, hdmem⟩ :=
        P₀.2.exists_basicOpen_le (⟨w, hwc⟩ : ↥(a ⁻¹ᵁ (X₁.basicOpen c))) hg_witness
      have h_affine_basic_open : ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
          ≤ ((V₀ : X₁.affineOpens) : X₁.Opens) := hcle
      have affine_basic_open : ((W.affineBasicOpen d : W.affineOpens) : W.Opens)
          ≤ a ⁻¹ᵁ ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens) := h_moller_cond
      have h_extend_scheme_4 : ((W.affineBasicOpen d : W.affineOpens) : W.Opens) ≤ a ⁻¹ᵁ (V : X₁.Opens) :=
        fun z hz => X₁.basicOpen_le c (h_moller_cond hz)
      have h_exists_8 : ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens) ≤ (V : X₁.Opens) :=
        X₁.basicOpen_le c
      obtain ⟨t', ht'⟩ :=
        ideal_sheaf_locally_principal_restriction (Z.comap π) V₀ (X₁.affineBasicOpen c) h_affine_basic_open t₀ h_v0_exists
      have hs₁ : (X₁.presheaf.map (homOfLE h_exists_8).op).hom s
          ∈ (ideal_sheaf_data_ker_of_morphism π Z j.ker).ideal (X₁.affineBasicOpen c) := by
        rw [← Scheme.IdealSheafData.map_ideal_basicOpen]
        exact Ideal.mem_map_of_mem _ hs
      obtain ⟨n, hn⟩ := (pushforward_colon_ideal_membership_iff_pow π Z j.ker (X₁.affineBasicOpen c) t' ht'
        ((X₁.presheaf.map (homOfLE h_exists_8).op).hom s)).mp hs₁
      have h_hom_2 : (a.app ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)).hom
          (t' ^ n * (X₁.presheaf.map (homOfLE h_exists_8).op).hom s) = 0 := by
        have h1 := (Scheme.IdealSheafData.le_def.mp h_log_deriv_zero_2) (X₁.affineBasicOpen c) hn
        exact RingHom.mem_ker.mp (Scheme.Hom.ideal_ker_le a _ h1)
      have hφ : Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) affine_basic_open
          = a.app ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ≫ W.presheaf.map (homOfLE affine_basic_open).op := rfl
      have h_app_le_3 : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) affine_basic_open).hom
          (t' ^ n * (X₁.presheaf.map (homOfLE h_exists_8).op).hom s) = 0 := by
        rw [hφ, CommRingCat.hom_comp, RingHom.comp_apply, h_hom_2, map_zero]
      have h_app_le : ((Scheme.Hom.appLE a
              ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) affine_basic_open).hom t') ^ n *
          (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) affine_basic_open).hom
            ((X₁.presheaf.map (homOfLE h_exists_8).op).hom s) = 0 := by
        rw [← map_pow, ← map_mul]
        exact h_app_le_3
      have h_coeff_in_span : ((Z.comap π).comap a).ideal (W.affineBasicOpen d)
          = Ideal.span {(W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u} := by
        rw [← Scheme.IdealSheafData.map_ideal_basicOpen, ← h_comap_eq_3, h_decomposition_2, Ideal.map_span,
          Set.image_singleton]
      have comap_ideal_2 : ((Z.comap π).comap a).ideal (W.affineBasicOpen d)
          = Ideal.span {(Scheme.Hom.appLE a
              ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) affine_basic_open).hom t'} := by
        rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict (Z.comap π) a
            (X₁.affineBasicOpen c) (W.affineBasicOpen d) affine_basic_open, ht', Ideal.map_span,
          Set.image_singleton]
      have h_presheaf_map : (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
          ∈ nonZeroDivisors _ := nonzero_divisor_basic_open_restriction P₀ d h_prop_7
      have hdvd : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) affine_basic_open).hom t' ∣
          (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u := by
        have hmem : (W.presheaf.map (homOfLE (W.basicOpen_le d)).op).hom u
            ∈ Ideal.span {(Scheme.Hom.appLE a
                ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
                ((W.affineBasicOpen d : W.affineOpens) : W.Opens) affine_basic_open).hom t'} := by
          rw [← comap_ideal_2, h_coeff_in_span]
          exact Ideal.mem_span_singleton_self _
        exact Ideal.mem_span_singleton.mp hmem
      have h_divisor_prop := divisor_of_nonzero_divisor h_presheaf_map hdvd
      have h_pow_mem := Submonoid.pow_mem (nonZeroDivisors _) h_divisor_prop n
      have h_aux_3 : (Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
            ((W.affineBasicOpen d : W.affineOpens) : W.Opens) affine_basic_open).hom
          ((X₁.presheaf.map (homOfLE h_exists_8).op).hom s) = 0 :=
        (mem_nonZeroDivisors_iff.mp h_pow_mem).1 _ h_app_le
      refine ⟨((W.affineBasicOpen d : W.affineOpens) : W.Opens), h_extend_scheme_4, hdmem, ?_⟩
      have hsplit := Scheme.Hom.map_appLE a affine_basic_open (homOfLE h_exists_8).op
      have h0 : ((X₁.presheaf.map (homOfLE h_exists_8).op
            ≫ Scheme.Hom.appLE a ((X₁.affineBasicOpen c : X₁.affineOpens) : X₁.Opens)
                ((W.affineBasicOpen d : W.affineOpens) : W.Opens) affine_basic_open).hom) s = 0 := by
        rw [CommRingCat.hom_comp, RingHom.comp_apply]
        exact h_aux_3
      rw [hsplit] at h0
      have q_exists : (W.presheaf.map (homOfLE h_extend_scheme_4).op).hom ((a.app (V : X₁.Opens)).hom s)
          = (Scheme.Hom.appLE a (V : X₁.Opens)
              ((W.affineBasicOpen d : W.affineOpens) : W.Opens) h_extend_scheme_4).hom s := rfl
      rw [q_exists]
      exact h0
    have h_ker_eq_3 : Scheme.Hom.ker (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι
        ≤ Scheme.Hom.ker a := by
      rwa [Scheme.IdealSheafData.ker_subschemeι]
    have h_closed_immersion : AlgebraicGeometry.IsClosedImmersion.lift
        (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι a h_ker_eq_3
        ≫ (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι = a :=
      AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
    refine ⟨AlgebraicGeometry.IsClosedImmersion.lift
      (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι a h_ker_eq_3, ?_, ?_⟩
    · have hfac : (AlgebraicGeometry.IsClosedImmersion.lift
          (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι a h_ker_eq_3
          ≫ ideal_sheaf_pullback_to_closed_subscheme j π Z) ≫ j = g ≫ j := by
        rw [Category.assoc, ideal_sheaf_pullback_commutes, ← Category.assoc, h_closed_immersion, h_witness_47]
      exact (cancel_mono j).mp hfac
    · intro y hy
      have h1 : (y ≫ (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι) ≫ π = g ≫ j := by
        rw [Category.assoc, ← ideal_sheaf_pullback_commutes, ← Category.assoc, hy]
      have h2 : ((AlgebraicGeometry.IsClosedImmersion.lift
          (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι a h_ker_eq_3)
          ≫ (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι) ≫ π = g ≫ j := by
        rw [h_closed_immersion, h_witness_47]
      have h3 := h.lifting_uniqueness_ideal_sheaf_smooth_resolution locally_principal h1 h2
      exact (cancel_mono (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι).mp h3

theorem locally_noetherian_of_property {X X₁ : Scheme.{u}}
    [AlgebraicGeometry.IsLocallyNoetherian X] (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (h : normalized_blowup π Z) : AlgebraicGeometry.IsLocallyNoetherian X₁ := by
  have : AlgebraicGeometry.IsProper π := normalized_blowup_is_proper X X₁ π Z h
  exact AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian π

theorem main_result_47 : existence_of_factorization_through_closed_immersion.{u} := by
  intro X X₁ S hX j hj π Z hπ _
  have := hX
  have := hj
  have := locally_noetherian_of_property π Z hπ
  exact ⟨ideal_sheaf_pullback_to_closed_subscheme j π Z, ideal_sheaf_pullback_commutes j π Z,
    ideal_sheaf_pullback_preserves_property j π Z hπ⟩

theorem ideal_sheaf_factorization_property {X X₁ S T : Scheme.{u}} (j : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [AlgebraicGeometry.IsLocallyNoetherian X₁]
    (π : X₁ ⟶ X) (Z : X.IdealSheafData) (hπ : normalized_blowup π Z)
    (ι : T ⟶ X₁) [AlgebraicGeometry.IsClosedImmersion ι]
    (hι : ι.ker = ideal_sheaf_data_ker_of_morphism π Z j.ker) (ψ : T ⟶ S)
    (hψ : ψ ≫ j = ι ≫ π) :
    normalized_blowup ψ (Z.comap j) := by
  have h_ker_eq_3 : Scheme.Hom.ker (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι = Scheme.Hom.ker ι := by
    rw [Scheme.IdealSheafData.ker_subschemeι, hι]
  have hu : AlgebraicGeometry.IsClosedImmersion.lift
      (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι ι (le_of_eq h_ker_eq_3)
      ≫ (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι = ι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have boolean_component_weight : AlgebraicGeometry.IsClosedImmersion.lift ι
      (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι (le_of_eq h_ker_eq_3.symm) ≫ ι
      = (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  have : CategoryTheory.IsIso (AlgebraicGeometry.IsClosedImmersion.lift
      (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι ι (le_of_eq h_ker_eq_3)) := by
    refine ⟨AlgebraicGeometry.IsClosedImmersion.lift ι
      (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι (le_of_eq h_ker_eq_3.symm), ?_, ?_⟩
    · refine (cancel_mono ι).mp ?_
      rw [Category.assoc, boolean_component_weight, hu, Category.id_comp]
    · refine (cancel_mono (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι).mp ?_
      rw [Category.assoc, hu, boolean_component_weight, Category.id_comp]
  refine iso_transfer ψ (ideal_sheaf_pullback_to_closed_subscheme j π Z)
    (AlgebraicGeometry.IsClosedImmersion.lift
      (ideal_sheaf_data_ker_of_morphism π Z j.ker).subschemeι ι (le_of_eq h_ker_eq_3)) ?_ (Z.comap j)
    (ideal_sheaf_pullback_preserves_property j π Z hπ)
  refine (cancel_mono j).mp ?_
  rw [Category.assoc, ideal_sheaf_pullback_commutes, ← Category.assoc, hu, hψ]

theorem identity_satisfies_property_trivial_ideal {W : Scheme.{u}} (J : W.IdealSheafData) (left_kernel_of_one_minus_eps : J = ⊤) :
    normalized_blowup (𝟙 W) J := by
  subst left_kernel_of_one_minus_eps
  refine ⟨?_, ?_⟩
  · rw [Scheme.IdealSheafData.comap_id]
    exact top_ideal_sheaf_satisfies_property W
  · intro V g hg
    refine ⟨g, Category.comp_id g, ?_⟩
    intro y hy
    rw [Category.comp_id] at hy
    exact hy

end ideal_sheaf_smooth_resolution

end
