import Mathlib
import Background.sigma_desc_pullback_iso

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace ideal_sheaf_smooth_resolution

private def bool_indexed_scheme_pair (X₁ X₂ : Scheme.{u}) : ULift.{u} Bool → Scheme.{u} :=
  fun i => cond i.down X₁ X₂

private def bool_indexed_morphism_pair {X₁ X₂ Y₁ Y₂ : Scheme.{u}} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    ∀ i, bool_indexed_scheme_pair X₁ X₂ i ⟶ bool_indexed_scheme_pair Y₁ Y₂ i
  | ⟨true⟩ => f₁
  | ⟨false⟩ => f₂

private def bool_indexed_morphisms_to_common_target {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    ∀ i, bool_indexed_scheme_pair X₁ X₂ i ⟶ Y
  | ⟨true⟩ => f₁
  | ⟨false⟩ => f₂

private noncomputable def sigma_inl_X1 (X₁ X₂ : Scheme.{u}) : X₁ ⟶ ∐ bool_indexed_scheme_pair X₁ X₂ :=
  Limits.Sigma.ι (bool_indexed_scheme_pair X₁ X₂) ⟨true⟩

private noncomputable def sigma_inr_X2 (X₁ X₂ : Scheme.{u}) : X₂ ⟶ ∐ bool_indexed_scheme_pair X₁ X₂ :=
  Limits.Sigma.ι (bool_indexed_scheme_pair X₁ X₂) ⟨false⟩

private theorem sigma_desc_inl_beta {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    sigma_inl_X1 X₁ X₂ ≫ Limits.Sigma.desc (bool_indexed_morphisms_to_common_target f₁ f₂) = f₁ :=
  Limits.Sigma.ι_desc (bool_indexed_morphisms_to_common_target f₁ f₂) ⟨true⟩

private theorem sigma_desc_inr_beta {X₁ X₂ Y : Scheme.{u}} (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) :
    sigma_inr_X2 X₁ X₂ ≫ Limits.Sigma.desc (bool_indexed_morphisms_to_common_target f₁ f₂) = f₂ :=
  Limits.Sigma.ι_desc (bool_indexed_morphisms_to_common_target f₁ f₂) ⟨false⟩

private theorem sigma_map_inl_commutes {X₁ X₂ P₁ P₂ : Scheme.{u}} (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) :
    sigma_inl_X1 P₁ P₂ ≫ Limits.Sigma.map (bool_indexed_morphism_pair a₁ a₂) = a₁ ≫ sigma_inl_X1 X₁ X₂ :=
  Limits.Sigma.ι_map (bool_indexed_morphism_pair a₁ a₂) ⟨true⟩

private theorem sigma_map_commutes_with_injections {X₁ X₂ P₁ P₂ : Scheme.{u}} (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) :
    sigma_inr_X2 P₁ P₂ ≫ Limits.Sigma.map (bool_indexed_morphism_pair a₁ a₂) = a₂ ≫ sigma_inr_X2 X₁ X₂ :=
  Limits.Sigma.ι_map (bool_indexed_morphism_pair a₁ a₂) ⟨false⟩

private theorem coproduct_morphism_extensionality {X₁ X₂ Z : Scheme.{u}} (f g : (∐ bool_indexed_scheme_pair X₁ X₂) ⟶ Z)
    (ht : sigma_inl_X1 X₁ X₂ ≫ f = sigma_inl_X1 X₁ X₂ ≫ g)
    (hf : sigma_inr_X2 X₁ X₂ ≫ f = sigma_inr_X2 X₁ X₂ ≫ g) : f = g := by
  apply Limits.Sigma.hom_ext
  rintro ⟨(_ | _)⟩
  · exact hf
  · exact ht

private noncomputable def coproduct_iso_sigma (X₁ X₂ : Scheme.{u}) : (X₁ ⨿ X₂) ≅ ∐ bool_indexed_scheme_pair X₁ X₂ where
  hom := coprod.desc (sigma_inl_X1 X₁ X₂) (sigma_inr_X2 X₁ X₂)
  inv := Limits.Sigma.desc (bool_indexed_morphisms_to_common_target (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) (coprod.inr : X₂ ⟶ X₁ ⨿ X₂))
  hom_inv_id := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, sigma_desc_inl_beta, Category.comp_id]
    · rw [coprod.inr_desc_assoc, sigma_desc_inr_beta, Category.comp_id]
  inv_hom_id := by
    apply coproduct_morphism_extensionality
    · rw [← Category.assoc, sigma_desc_inl_beta, coprod.inl_desc, Category.comp_id]
    · rw [← Category.assoc, sigma_desc_inr_beta, coprod.inr_desc, Category.comp_id]

private theorem coproduct_iso_sigma_hom_eq (X₁ X₂ : Scheme.{u}) :
    (coproduct_iso_sigma X₁ X₂).hom = coprod.desc (sigma_inl_X1 X₁ X₂) (sigma_inr_X2 X₁ X₂) := rfl

private noncomputable def coprod_with_empty_right_iso (P : Scheme.{u}) : P ≅ P ⨿ (⊥_ Scheme.{u}) where
  hom := coprod.inl
  inv := coprod.desc (𝟙 P) (initial.to P)
  hom_inv_id := coprod.inl_desc (𝟙 P) (initial.to P)
  inv_hom_id := by
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, Category.id_comp, Category.comp_id]
    · exact initial.hom_ext _ _

private theorem coprod_with_empty_right_iso_hom_eq (P : Scheme.{u}) :
    (coprod_with_empty_right_iso P).hom = (coprod.inl : P ⟶ P ⨿ (⊥_ Scheme.{u})) := rfl

private noncomputable def coprod_with_empty_left_iso (P : Scheme.{u}) : P ≅ (⊥_ Scheme.{u}) ⨿ P where
  hom := coprod.inr
  inv := coprod.desc (initial.to P) (𝟙 P)
  hom_inv_id := coprod.inr_desc (initial.to P) (𝟙 P)
  inv_hom_id := by
    apply coprod.hom_ext
    · exact initial.hom_ext _ _
    · rw [← Category.assoc, coprod.inr_desc, Category.id_comp, Category.comp_id]

private theorem coprod_with_empty_left_iso_hom_eq (P : Scheme.{u}) :
    (coprod_with_empty_left_iso P).hom = (coprod.inr : P ⟶ (⊥_ Scheme.{u}) ⨿ P) := rfl

private noncomputable def empty_scheme_is_initial {X : Scheme.{u}} (h : IsEmpty X) : IsInitial X := by
  haveI := h
  exact isInitialOfIsEmpty

private theorem pullback_iso_transfer {P X Y Z P' X' : Scheme.{u}}
    {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    {prod_fst_instance : P' ⟶ X'} {prod_snd_instance : P' ⟶ Y} {f' : X' ⟶ Z}
    (h : IsPullback fst snd f g) (nonvanishing_product_lambda_action_and_filtration : P' ≅ P) (teichmuller_lift_zero_teichmuller_lift_aggregation : X' ≅ X)
    (h1 : prod_fst_instance ≫ teichmuller_lift_zero_teichmuller_lift_aggregation.hom = nonvanishing_product_lambda_action_and_filtration.hom ≫ fst) (h2 : teichmuller_lift_zero_teichmuller_lift_aggregation.hom ≫ f = f')
    (h3 : nonvanishing_product_lambda_action_and_filtration.hom ≫ snd = prod_snd_instance) : IsPullback prod_fst_instance prod_snd_instance f' g := by
  have bound_a_pow_c : CommSq teichmuller_lift_zero_teichmuller_lift_aggregation.inv f f' (𝟙 Z) := by
    refine ⟨?_⟩
    rw [← h2, Iso.inv_hom_id_assoc, Category.comp_id]
  have hX : IsPullback teichmuller_lift_zero_teichmuller_lift_aggregation.inv f f' (𝟙 Z) := IsPullback.of_horiz_isIso bound_a_pow_c
  have mixed_sub := h.paste_horiz hX
  have card_product_le_bound : CommSq nonvanishing_product_lambda_action_and_filtration.hom (nonvanishing_product_lambda_action_and_filtration.hom ≫ snd) snd (𝟙 Y) := by
    refine ⟨?_⟩
    rw [Category.comp_id]
  have hP : IsPullback nonvanishing_product_lambda_action_and_filtration.hom (nonvanishing_product_lambda_action_and_filtration.hom ≫ snd) snd (𝟙 Y) := IsPullback.of_horiz_isIso card_product_le_bound
  have second_order_expansion_identity_derivation_extension := hP.paste_horiz mixed_sub
  have hfst : prod_fst_instance = nonvanishing_product_lambda_action_and_filtration.hom ≫ fst ≫ teichmuller_lift_zero_teichmuller_lift_aggregation.inv := by
    rw [← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hfst, ← h3]
  simpa using second_order_expansion_identity_derivation_extension

theorem coproduct_pullback_map_desc {X₁ X₂ P₁ P₂ Y Y' : Scheme.{u}}
    (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) (b₁ : P₁ ⟶ Y') (b₂ : P₂ ⟶ Y')
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (u : Y' ⟶ Y)
    (h₁ : IsPullback a₁ b₁ f₁ u) (h₂ : IsPullback a₂ b₂ f₂ u) :
    IsPullback (coprod.map a₁ a₂) (coprod.desc b₁ b₂) (coprod.desc f₁ f₂) u := by
  have hsq : ∀ i : ULift.{u} Bool,
      IsPullback (bool_indexed_morphism_pair a₁ a₂ i) (bool_indexed_morphisms_to_common_target b₁ b₂ i) (bool_indexed_morphisms_to_common_target f₁ f₂ i) u := by
    rintro ⟨(_ | _)⟩
    · exact h₂
    · exact h₁
  have key := sigma_map_desc_pullback u (bool_indexed_scheme_pair X₁ X₂) (bool_indexed_scheme_pair P₁ P₂)
      (bool_indexed_morphism_pair a₁ a₂) (bool_indexed_morphisms_to_common_target b₁ b₂) (bool_indexed_morphisms_to_common_target f₁ f₂) hsq
  have weighted_finsupp_sum_def : coprod.map a₁ a₂ ≫ (coproduct_iso_sigma X₁ X₂).hom
      = (coproduct_iso_sigma P₁ P₂).hom ≫ Limits.Sigma.map (bool_indexed_morphism_pair a₁ a₂) := by
    simp only [coproduct_iso_sigma_hom_eq]
    apply coprod.hom_ext
    · rw [coprod.inl_map_assoc, coprod.inl_desc, coprod.inl_desc_assoc, sigma_map_inl_commutes]
    · rw [coprod.inr_map_assoc, coprod.inr_desc, coprod.inr_desc_assoc, sigma_map_commutes_with_injections]
  have E2 : (coproduct_iso_sigma X₁ X₂).hom ≫ Limits.Sigma.desc (bool_indexed_morphisms_to_common_target f₁ f₂)
      = coprod.desc f₁ f₂ := by
    simp only [coproduct_iso_sigma_hom_eq]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, sigma_desc_inl_beta, coprod.inl_desc]
    · rw [coprod.inr_desc_assoc, sigma_desc_inr_beta, coprod.inr_desc]
  have lie_adjugation_intertwining : (coproduct_iso_sigma P₁ P₂).hom ≫ Limits.Sigma.desc (bool_indexed_morphisms_to_common_target b₁ b₂)
      = coprod.desc b₁ b₂ := by
    simp only [coproduct_iso_sigma_hom_eq]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, sigma_desc_inl_beta, coprod.inl_desc]
    · rw [coprod.inr_desc_assoc, sigma_desc_inr_beta, coprod.inr_desc]
  exact pullback_iso_transfer key (coproduct_iso_sigma P₁ P₂) (coproduct_iso_sigma X₁ X₂) weighted_finsupp_sum_def E2 lie_adjugation_intertwining

theorem coproduct_pullback_desc_map {X₁ X₂ P₁ P₂ Y Y' : Scheme.{u}}
    (a₁ : P₁ ⟶ X₁) (a₂ : P₂ ⟶ X₂) (b₁ : P₁ ⟶ Y') (b₂ : P₂ ⟶ Y')
    (f₁ : X₁ ⟶ Y) (f₂ : X₂ ⟶ Y) (u : Y' ⟶ Y)
    (h₁ : IsPullback a₁ b₁ f₁ u) (h₂ : IsPullback a₂ b₂ f₂ u) :
    IsPullback (coprod.desc b₁ b₂) (coprod.map a₁ a₂) u (coprod.desc f₁ f₂) :=
  (coproduct_pullback_map_desc a₁ a₂ b₁ b₂ f₁ f₂ u h₁ h₂).flip

theorem pullback_from_empty_fibers {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (u : Y' ⟶ Y)
    (h : ∀ (P : Scheme.{u}) (a : P ⟶ X) (b : P ⟶ Y'), a ≫ f = b ≫ u → IsEmpty P) :
    IsPullback (initial.to X) (initial.to Y') f u := by
  have hw : CommSq (initial.to X) (initial.to Y') f u := ⟨initial.hom_ext _ _⟩
  refine IsPullback.of_isLimit' hw (PullbackCone.isLimitAux' _ (fun s => ?_))
  have h_analytic : IsInitial s.pt := empty_scheme_is_initial (h s.pt s.fst s.snd s.condition)
  refine ⟨h_analytic.to _, h_analytic.hom_ext _ _, h_analytic.hom_ext _ _, ?_⟩
  intro m _ _
  exact h_analytic.hom_ext _ _

theorem coproduct_pullback_left_injection {P X Y Y' F : Scheme.{u}}
    (a : P ⟶ X) (b : P ⟶ Y') (q : X ⟶ Y) (u : Y' ⟶ Y) (r : F ⟶ Y)
    (hsq : IsPullback a b q u)
    (hF : ∀ (Q : Scheme.{u}) (c : Q ⟶ F) (d : Q ⟶ Y'), c ≫ r = d ≫ u → IsEmpty Q) :
    IsPullback (a ≫ coprod.inl) b (coprod.desc q r) u := by
  have is_pullback_sq : IsPullback (initial.to F) (initial.to Y') r u :=
    pullback_from_empty_fibers r u hF
  have key := coproduct_pullback_map_desc a (initial.to F) b (initial.to Y') q r u hsq is_pullback_sq
  have weighted_finsupp_sum_def : (a ≫ coprod.inl) ≫ (Iso.refl (X ⨿ F)).hom
      = (coprod_with_empty_right_iso P).hom ≫ coprod.map a (initial.to F) := by
    rw [Iso.refl_hom, Category.comp_id, coprod_with_empty_right_iso_hom_eq, coprod.inl_map]
  have E2 : (Iso.refl (X ⨿ F)).hom ≫ coprod.desc q r = coprod.desc q r := by
    rw [Iso.refl_hom, Category.id_comp]
  have lie_adjugation_intertwining : (coprod_with_empty_right_iso P).hom ≫ coprod.desc b (initial.to Y') = b := by
    rw [coprod_with_empty_right_iso_hom_eq, coprod.inl_desc]
  exact pullback_iso_transfer key (coprod_with_empty_right_iso P) (Iso.refl (X ⨿ F)) weighted_finsupp_sum_def E2 lie_adjugation_intertwining

theorem coproduct_pullback_right_injection {P X Y Y' F : Scheme.{u}}
    (a : P ⟶ X) (b : P ⟶ Y') (q : X ⟶ Y) (u : Y' ⟶ Y) (r : F ⟶ Y)
    (hsq : IsPullback a b q u)
    (hF : ∀ (Q : Scheme.{u}) (c : Q ⟶ F) (d : Q ⟶ Y'), c ≫ r = d ≫ u → IsEmpty Q) :
    IsPullback (a ≫ coprod.inr) b (coprod.desc r q) u := by
  have is_pullback_sq : IsPullback (initial.to F) (initial.to Y') r u :=
    pullback_from_empty_fibers r u hF
  have key := coproduct_pullback_map_desc (initial.to F) a (initial.to Y') b r q u is_pullback_sq hsq
  have weighted_finsupp_sum_def : (a ≫ coprod.inr) ≫ (Iso.refl (F ⨿ X)).hom
      = (coprod_with_empty_left_iso P).hom ≫ coprod.map (initial.to F) a := by
    rw [Iso.refl_hom, Category.comp_id, coprod_with_empty_left_iso_hom_eq, coprod.inr_map]
  have E2 : (Iso.refl (F ⨿ X)).hom ≫ coprod.desc r q = coprod.desc r q := by
    rw [Iso.refl_hom, Category.id_comp]
  have lie_adjugation_intertwining : (coprod_with_empty_left_iso P).hom ≫ coprod.desc (initial.to Y') b = b := by
    rw [coprod_with_empty_left_iso_hom_eq, coprod.inr_desc]
  exact pullback_iso_transfer key (coprod_with_empty_left_iso P) (Iso.refl (F ⨿ X)) weighted_finsupp_sum_def E2 lie_adjugation_intertwining

end ideal_sheaf_smooth_resolution
