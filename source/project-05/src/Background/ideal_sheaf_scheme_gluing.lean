import Mathlib
import Background.blowup_scheme_morphism
import Background.scheme_ideal_sheaf
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_spec
import Background.ideal_sheaf_lifting
import Background.locally_principal_ideal_sheaf
import Background.ideal_sheaf_pullback
import Background.congruent_mod_ideal
import Background.ideal_sheaf_pullback_iso
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem ideal_sheaf_mul_le_right_ideal_sheaf_smooth_resolution_4 {X : Scheme.{u}} (I J : X.IdealSheafData) :
    I * J ≤ J := by
  rw [Scheme.IdealSheafData.le_def]
  intro V
  rw [Scheme.IdealSheafData.ideal_mul]
  exact Ideal.mul_le_inf.trans inf_le_right

private theorem open_immersion_monic {X : Scheme.{u}} (U : X.Opens) {W : Scheme.{u}}
    {a b : W ⟶ U.toScheme} (h : a ≫ U.ι = b ≫ U.ι) : a = b := by
  have : Mono U.ι := inferInstance
  exact (cancel_mono U.ι).mp h

private theorem sheaf_morphism_gluing_opens {X Y : Scheme.{u}} {ι : Type u} (W : ι → X.Opens)
    (hW : ∀ x : ↥X, ∃ i, x ∈ W i) (a b : X ⟶ Y)
    (h : ∀ i, (W i).ι ≫ a = (W i).ι ≫ b) : a = b := by
  refine (Scheme.Cover.mkOfCovers ι (fun i => (W i).toScheme) (fun i => (W i).ι) ?_ ?_).hom_ext
    a b ?_
  · intro x
    obtain ⟨i, hi⟩ := hW x
    have hx : x ∈ Set.range ⇑(W i).ι := by
      rw [Scheme.Opens.range_ι]
      exact hi
    obtain ⟨y, hy⟩ := hx
    exact ⟨i, y, hy⟩
  · intro i
    infer_instance
  · intro i
    exact h i

private theorem affine_open_is_spec {P : Scheme.{u}} {U : P.Opens}
    (hU : IsAffineOpen U) :
    ∃ (R : Type u) (_ : CommRing R), Nonempty (U.toScheme ≅ Spec (CommRingCat.of R)) :=
  ⟨↥Γ(P, U), inferInstance, ⟨hU.isoSpec⟩⟩

theorem ideal_sheaf_comap_mul {X U : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f]
    (I J : X.IdealSheafData) :
    (I * J).comap f = I.comap f * J.comap f := by
  refine Scheme.IdealSheafData.ext (funext fun V => ?_)
  have hV : IsAffineOpen (f ''ᵁ (V : U.Opens)) := V.2.image_of_isOpenImmersion f
  have he : (V : U.Opens) ≤ f ⁻¹ᵁ (f ''ᵁ (V : U.Opens)) := by
    simp [Scheme.Hom.preimage_image_eq]
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  rw [Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict I f ⟨_, hV⟩ V he,
    Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict J f ⟨_, hV⟩ V he,
    Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict (I * J) f ⟨_, hV⟩ V he]
  simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
  rw [Ideal.map_mul]

theorem ideal_sheaf_on_spec_surjective (R : Type u) [CommRing R]
    (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    ∃ J : Ideal R, ideal_sheaf_data_of_ideal J = I := by
  refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
    (I.ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩), ?_⟩
  have h := (Scheme.IdealSheafData.equivOfIsAffine
      (X := Spec (CommRingCat.of R))).symm_apply_apply I
  rw [Scheme.IdealSheafData.equivOfIsAffine_apply,
    Scheme.IdealSheafData.equivOfIsAffine_symm_apply] at h
  rw [ideal_sheaf_data_of_ideal_unfold, Ideal.map_map, ← CommRingCat.hom_comp,
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id, CommRingCat.hom_id, Ideal.map_id]
  exact h

theorem ideal_sheaf_comap_subscheme_eq {X Y P : Scheme.{u}} (f : X ⟶ Y) (u v : Y ⟶ P)
    (𝔟 : Y.IdealSheafData) (h_log_height_bound_11 : 𝔟.subschemeι ≫ u = 𝔟.subschemeι ≫ v) :
    (𝔟.comap f).subschemeι ≫ f ≫ u = (𝔟.comap f).subschemeι ≫ f ≫ v := by
  obtain ⟨t, ht⟩ : ∃ t : (𝔟.comap f).subscheme ⟶ 𝔟.subscheme,
      (𝔟.comap f).subschemeι ≫ f = t ≫ 𝔟.subschemeι :=
    ⟨(𝔟.comapIso f).hom ≫ Limits.pullback.snd f 𝔟.subschemeι, by
      rw [Category.assoc, ← Limits.pullback.condition, ← Category.assoc,
        Scheme.IdealSheafData.comapIso_hom_fst]⟩
  calc (𝔟.comap f).subschemeι ≫ f ≫ u
      = t ≫ 𝔟.subschemeι ≫ u := by rw [← Category.assoc, ht, Category.assoc]
    _ = t ≫ 𝔟.subschemeι ≫ v := by rw [h_log_height_bound_11]
    _ = (𝔟.comap f).subschemeι ≫ f ≫ v := by rw [← Category.assoc, ← ht, Category.assoc]

theorem ideal_sheaf_factor_subscheme_eq {V V₁ P : Scheme.{u}} (f : V₁ ⟶ V) (u v : V ⟶ P)
    (𝔟 : V.IdealSheafData) (h_log_height_bound_11 : 𝔟.subschemeι ≫ u = 𝔟.subschemeι ≫ v)
    (e ideal_sheaf_data : V₁.IdealSheafData) (hmul : e * ideal_sheaf_data = 𝔟.comap f) :
    ideal_sheaf_data.subschemeι ≫ f ≫ u = ideal_sheaf_data.subschemeι ≫ f ≫ v := by
  have hle : 𝔟.comap f ≤ ideal_sheaf_data := by
    rw [← hmul]
    exact ideal_sheaf_mul_le_right_ideal_sheaf_smooth_resolution_4 e ideal_sheaf_data
  obtain ⟨t, ht⟩ : ∃ t : ideal_sheaf_data.subscheme ⟶ (𝔟.comap f).subscheme,
      t ≫ (𝔟.comap f).subschemeι = ideal_sheaf_data.subschemeι :=
    ⟨Scheme.IdealSheafData.inclusion hle, Scheme.IdealSheafData.inclusion_subschemeι hle⟩
  have h3 := ideal_sheaf_comap_subscheme_eq f u v 𝔟 h_log_height_bound_11
  calc ideal_sheaf_data.subschemeι ≫ f ≫ u
      = (t ≫ (𝔟.comap f).subschemeι) ≫ f ≫ u := by rw [ht]
    _ = t ≫ ((𝔟.comap f).subschemeι ≫ f ≫ u) := by rw [Category.assoc]
    _ = t ≫ ((𝔟.comap f).subschemeι ≫ f ≫ v) := by rw [h3]
    _ = (t ≫ (𝔟.comap f).subschemeι) ≫ f ≫ v := by rw [Category.assoc]
    _ = ideal_sheaf_data.subschemeι ≫ f ≫ v := by rw [ht]

theorem ideal_sheaf_lift_subscheme_eq {R : Type u} [CommRing R] {B W : Scheme.{u}}
    (p : B ⟶ Spec (CommRingCat.of R)) (J : (Spec (CommRingCat.of R)).IdealSheafData)
    (hp : normalized_blowup p J) (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 ideal_sheaf_data : W.IdealSheafData)
    (h_log_height_bound_11 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (pullback_pos_def_instance : J.comap ρ = J.comap ρ')
    (h_locally_principal_4 : locally_principal_ideal (J.comap ρ))
    (hfac : J.comap ρ * ideal_sheaf_data = 𝔞)
    (h h' : W ⟶ B) (hh : h ≫ p = ρ) (hh' : h' ≫ p = ρ') :
    ideal_sheaf_data.subschemeι ≫ h = ideal_sheaf_data.subschemeι ≫ h' := by
  obtain ⟨I, rfl⟩ := ideal_sheaf_on_spec_surjective R J
  have hq : normalized_blowup (blowup_to_spec_2.blowup_to_spec I) (ideal_sheaf_data_of_ideal I) := closed_immersion_is_closed_embedding I
  obtain ⟨β, hβ⟩ := hq.ring_hom_factorization_derivation_valuation_restriction_tools_dup p hp.1
  obtain ⟨α, hα⟩ := hp.ring_hom_factorization_derivation_valuation_restriction_tools_dup (blowup_to_spec_2.blowup_to_spec I) hq.1
  have hβα : β ≫ α = 𝟙 B := by
    refine hp.lift_injective_chain_submodule_lifts hp.1 ?_ ?_
    · rw [Category.assoc, hα, hβ]
    · rw [Category.id_comp]
  have key := lift_uniqueness_after_composition I ρ ρ' 𝔞 ideal_sheaf_data (h ≫ β) (h' ≫ β) h_log_height_bound_11 pullback_pos_def_instance h_locally_principal_4 hfac
    (by rw [Category.assoc, hβ, hh]) (by rw [Category.assoc, hβ, hh'])
  have hfin := congrArg (fun m => m ≫ α) key
  simp only [Category.assoc, hβα, Category.comp_id] at hfin
  exact hfin

theorem ideal_sheaf_local_subscheme_eq {P P₁ V V₁ : Scheme.{u}} (π : P₁ ⟶ P)
    (Z : P.IdealSheafData) (hπ : normalized_blowup π Z) (ψ ψ' : V ⟶ P)
    (morphism_evaluation_at_points : Z.comap ψ = Z.comap ψ') (ρ : V₁ ⟶ V)
    (h_locally_principal_4 : locally_principal_ideal ((Z.comap ψ).comap ρ))
    (ψ₁ morphism : V₁ ⟶ P₁) (hψ₁ : ψ₁ ≫ π = ρ ≫ ψ) (h_composition_eq : morphism ≫ π = ρ ≫ ψ')
    (𝔟 : V.IdealSheafData) (h_log_height_bound_11 : 𝔟.subschemeι ≫ ψ = 𝔟.subschemeι ≫ ψ')
    (ideal_sheaf_data : V₁.IdealSheafData) (hfac : (Z.comap ψ).comap ρ * ideal_sheaf_data = 𝔟.comap ρ)
    (U : P.Opens) (hU : IsAffineOpen U) (O : V₁.Opens)
    (hO : O ≤ (Opens.map (ρ ≫ ψ).base).obj U)
    (h_comap_bound : O ≤ (Opens.map (ρ ≫ ψ').base).obj U) :
    (ideal_sheaf_data.comap O.ι).subschemeι ≫ O.ι ≫ ψ₁ = (ideal_sheaf_data.comap O.ι).subschemeι ≫ O.ι ≫ morphism := by
  obtain ⟨R, hR, ⟨e⟩⟩ := affine_open_is_spec hU
  let _ : CommRing R := hR
  have hres : (ρ ≫ ψ).resLE U O hO ≫ U.ι = O.ι ≫ (ρ ≫ ψ) := by
    rw [Scheme.Hom.resLE_comp_ι]
  have h_residue_eq : (ρ ≫ ψ').resLE U O h_comap_bound ≫ U.ι = O.ι ≫ (ρ ≫ ψ') := by
    rw [Scheme.Hom.resLE_comp_ι]
  have h_normalized_blowup : normalized_blowup (Limits.pullback.snd π U.ι ≫ e.hom) ((Z.comap U.ι).comap e.inv) :=
    (hπ.lifting_property_open_immersion_stable U.ι).lifting_property_iso_invariance e
  have h_nondeg_jacobian_lift : ∀ (χ : V ⟶ P) (hχ : O ≤ (Opens.map (ρ ≫ χ).base).obj U),
      ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ χ).resLE U O hχ ≫ e.hom)
        = ((Z.comap χ).comap ρ).comap O.ι := by
    intro χ hχ
    simp only [← Scheme.IdealSheafData.comap_comp]
    congr 1
    simp [Scheme.Hom.resLE_comp_ι]
  have locally_principal_3 : locally_principal_ideal (((Z.comap U.ι).comap e.inv).comap
      ((ρ ≫ ψ).resLE U O hO ≫ e.hom)) := by
    rw [h_nondeg_jacobian_lift ψ hO]
    exact h_locally_principal_4.open_immersion_preserves_gen_generic O.ι
  have h_comap_chain : ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ ψ).resLE U O hO ≫ e.hom)
      = ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ ψ').resLE U O h_comap_bound ≫ e.hom) := by
    rw [h_nondeg_jacobian_lift ψ hO, h_nondeg_jacobian_lift ψ' h_comap_bound, morphism_evaluation_at_points]
  have comap_chain : ((Z.comap U.ι).comap e.inv).comap ((ρ ≫ ψ).resLE U O hO ≫ e.hom)
      * ideal_sheaf_data.comap O.ι = (𝔟.comap ρ).comap O.ι := by
    rw [h_nondeg_jacobian_lift ψ hO, ← ideal_sheaf_comap_mul O.ι, hfac]
  have subscheme_composition : ((𝔟.comap ρ).comap O.ι).subschemeι ≫ ((ρ ≫ ψ).resLE U O hO ≫ e.hom)
      = ((𝔟.comap ρ).comap O.ι).subschemeι ≫ ((ρ ≫ ψ').resLE U O h_comap_bound ≫ e.hom) := by
    have mixed_sub := ideal_sheaf_comap_subscheme_eq ρ ψ ψ' 𝔟 h_log_height_bound_11
    have second_order_expansion_identity_derivation_extension := ideal_sheaf_comap_subscheme_eq O.ι (ρ ≫ ψ) (ρ ≫ ψ') (𝔟.comap ρ) mixed_sub
    have step3 : (((𝔟.comap ρ).comap O.ι).subschemeι ≫ (ρ ≫ ψ).resLE U O hO) ≫ U.ι
        = (((𝔟.comap ρ).comap O.ι).subschemeι ≫ (ρ ≫ ψ').resLE U O h_comap_bound) ≫ U.ι := by
      rw [Category.assoc, Category.assoc, hres, h_residue_eq]
      exact second_order_expansion_identity_derivation_extension
    have step4 := open_immersion_monic U step3
    rw [← Category.assoc, ← Category.assoc, step4]
  have h_nilpotent_3 : (O.ι ≫ ψ₁) ≫ π = (ρ ≫ ψ).resLE U O hO ≫ U.ι := by
    rw [hres, Category.assoc, hψ₁]
  have term_tiywpg : (O.ι ≫ morphism) ≫ π = (ρ ≫ ψ').resLE U O h_comap_bound ≫ U.ι := by
    rw [h_residue_eq, Category.assoc, h_composition_eq]
  have hh : Limits.pullback.lift (O.ι ≫ ψ₁) ((ρ ≫ ψ).resLE U O hO) h_nilpotent_3
      ≫ (Limits.pullback.snd π U.ι ≫ e.hom) = (ρ ≫ ψ).resLE U O hO ≫ e.hom := by
    rw [← Category.assoc, Limits.pullback.lift_snd]
  have hh' : Limits.pullback.lift (O.ι ≫ morphism) ((ρ ≫ ψ').resLE U O h_comap_bound) term_tiywpg
      ≫ (Limits.pullback.snd π U.ι ≫ e.hom) = (ρ ≫ ψ').resLE U O h_comap_bound ≫ e.hom := by
    rw [← Category.assoc, Limits.pullback.lift_snd]
  have key := ideal_sheaf_lift_subscheme_eq (R := R)
    (Limits.pullback.snd π U.ι ≫ e.hom) ((Z.comap U.ι).comap e.inv) h_normalized_blowup
    ((ρ ≫ ψ).resLE U O hO ≫ e.hom) ((ρ ≫ ψ').resLE U O h_comap_bound ≫ e.hom)
    ((𝔟.comap ρ).comap O.ι) (ideal_sheaf_data.comap O.ι) subscheme_composition h_comap_chain locally_principal_3 comap_chain
    (Limits.pullback.lift (O.ι ≫ ψ₁) ((ρ ≫ ψ).resLE U O hO) h_nilpotent_3)
    (Limits.pullback.lift (O.ι ≫ morphism) ((ρ ≫ ψ').resLE U O h_comap_bound) term_tiywpg) hh hh'
  have hfin := congrArg (fun m => m ≫ Limits.pullback.fst π U.ι) key
  simpa only [Category.assoc, Limits.pullback.lift_fst] using hfin

private theorem ideal_sheaf_open_restriction_factor {T : Scheme.{u}} (c : T.IdealSheafData)
    (O : T.Opens) :
    ∃ k : (c.subschemeι ⁻¹ᵁ O).toScheme ⟶ (c.comap O.ι).subscheme,
      k ≫ (c.comap O.ι).subschemeι ≫ O.ι = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι := by
  obtain ⟨s, hs⟩ : ∃ s : Limits.pullback O.ι c.subschemeι ⟶ (c.comap O.ι).subscheme,
      s ≫ (c.comap O.ι).subschemeι = Limits.pullback.fst O.ι c.subschemeι :=
    ⟨(c.comapIso O.ι).inv, Scheme.IdealSheafData.comapIso_inv_subschemeι c O.ι⟩
  have hres : c.subschemeι.resLE O (c.subschemeι ⁻¹ᵁ O) le_rfl ≫ O.ι
      = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι := Scheme.Hom.resLE_comp_ι _ _
  obtain ⟨k, hk⟩ : ∃ k : (c.subschemeι ⁻¹ᵁ O).toScheme ⟶ Limits.pullback O.ι c.subschemeι,
      k ≫ Limits.pullback.fst O.ι c.subschemeι
        = c.subschemeι.resLE O (c.subschemeι ⁻¹ᵁ O) le_rfl :=
    ⟨Limits.pullback.lift _ _ hres, Limits.pullback.lift_fst _ _ _⟩
  refine ⟨k ≫ s, ?_⟩
  calc (k ≫ s) ≫ (c.comap O.ι).subschemeι ≫ O.ι
      = k ≫ (s ≫ (c.comap O.ι).subschemeι) ≫ O.ι := by simp only [Category.assoc]
    _ = k ≫ Limits.pullback.fst O.ι c.subschemeι ≫ O.ι := by rw [hs]
    _ = (k ≫ Limits.pullback.fst O.ι c.subschemeι) ≫ O.ι := by rw [Category.assoc]
    _ = c.subschemeι.resLE O (c.subschemeι ⁻¹ᵁ O) le_rfl ≫ O.ι := by rw [hk]
    _ = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι := hres

private theorem ideal_sheaf_open_preimage_eq {T Y : Scheme.{u}} (c : T.IdealSheafData) (O : T.Opens)
    (f' g' : T ⟶ Y)
    (reduction_coordinate_height_dichotomy : (c.comap O.ι).subschemeι ≫ O.ι ≫ f' = (c.comap O.ι).subschemeι ≫ O.ι ≫ g') :
    (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ f'
      = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ g' := by
  obtain ⟨k, hk⟩ := ideal_sheaf_open_restriction_factor c O
  calc (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ f'
      = ((c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι) ≫ f' := by rw [Category.assoc]
    _ = (k ≫ (c.comap O.ι).subschemeι ≫ O.ι) ≫ f' := by rw [hk]
    _ = k ≫ ((c.comap O.ι).subschemeι ≫ O.ι ≫ f') := by
        rw [Category.assoc, Category.assoc]
    _ = k ≫ ((c.comap O.ι).subschemeι ≫ O.ι ≫ g') := by rw [reduction_coordinate_height_dichotomy]
    _ = (k ≫ (c.comap O.ι).subschemeι ≫ O.ι) ≫ g' := by
        rw [Category.assoc, Category.assoc]
    _ = ((c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι) ≫ g' := by rw [hk]
    _ = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ g' := by rw [Category.assoc]

theorem main_result_placeholder_ideal_sheaf_smooth_resolution : ideal_sheaf_comap_congruence_prop.{u} := by
  intro X Y S T π Z hπ f g hfg ρ hρ f' g' hf' hg' a h_log_height_bound_11 c hc
  have h_g_dvd_deriv : c.subschemeι ≫ ρ ≫ f = c.subschemeι ≫ ρ ≫ g :=
    ideal_sheaf_factor_subscheme_eq ρ f g a h_log_height_bound_11 ((Z.comap f).comap ρ) c hc
  have main : ∀ x : ↥(c.subscheme), ∃ O : T.Opens, c.subschemeι.base x ∈ O ∧
      (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ f'
        = (c.subschemeι ⁻¹ᵁ O).ι ≫ c.subschemeι ≫ g' := by
    intro x
    have existence_special_eigenvector : (ρ ≫ f).base (c.subschemeι.base x)
        = (ρ ≫ g).base (c.subschemeι.base x) := by
      have h := congrArg (fun m : c.subscheme ⟶ X => m.base x) h_g_dvd_deriv
      simpa using h
    obtain ⟨U, hxU, hU⟩ := X.exists_affine_open_containing_point_basic ((ρ ≫ f).base (c.subschemeι.base x))
    refine ⟨(Opens.map (ρ ≫ f).base).obj U ⊓ (Opens.map (ρ ≫ g).base).obj U, ⟨hxU, ?_⟩, ?_⟩
    · show (ρ ≫ g).base (c.subschemeι.base x) ∈ U
      rw [← existence_special_eigenvector]
      exact hxU
    · refine ideal_sheaf_open_preimage_eq c _ f' g' ?_
      exact ideal_sheaf_local_subscheme_eq π Z hπ f g hfg ρ hρ.1 f' g' hf' hg' a h_log_height_bound_11
        c hc U hU ((Opens.map (ρ ≫ f).base).obj U ⊓ (Opens.map (ρ ≫ g).base).obj U)
        inf_le_left inf_le_right
  choose optional_ordered_pair deriv_pair ordered_pair using main
  refine sheaf_morphism_gluing_opens (fun x : ↥(c.subscheme) => c.subschemeι ⁻¹ᵁ (optional_ordered_pair x)) ?_ _ _ ordered_pair
  intro y
  exact ⟨y, deriv_pair y⟩

end ideal_sheaf_smooth_resolution

end
