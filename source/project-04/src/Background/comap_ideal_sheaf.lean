import Mathlib
import Background.smooth_etale_schemes
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_conditions_2

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

noncomputable def ideal_sheaf_comap_subscheme_map {V W : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData) :
    (D.comap f).subscheme ⟶ D.subscheme :=
  Scheme.IdealSheafData.subschemeMap (D.comap f) D f (D.le_map_comap f)

theorem comap_subscheme_map_commutes {V W : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData) :
    ideal_sheaf_comap_subscheme_map f D ≫ D.subschemeι = (D.comap f).subschemeι ≫ f := by
  simp [ideal_sheaf_comap_subscheme_map]

theorem comap_subscheme_map_commutes_with_composition {V W T : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData)
    (g : W ⟶ T) :
    ideal_sheaf_comap_subscheme_map f D ≫ D.subschemeι ≫ g = (D.comap f).subschemeι ≫ f ≫ g := by
  rw [← Category.assoc, comap_subscheme_map_commutes, Category.assoc]

structure ideal_sheaf_open_immersion_class (k : Type u) [Field k] : Prop where
  h_prop :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (J : W.IdealSheafData),
      gen_generic_preservation J → gen_generic_preservation (J.comap f)
  h_open_immersion_2 :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (D : W.IdealSheafData),
      IsOpenImmersion (ideal_sheaf_comap_subscheme_map f D)
  open_immersion :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f]
      (p : W ⟶ Spec (CommRingCat.of k)) (D : W.IdealSheafData),
      ideal_sheaf_smooth_over_field p D → ideal_sheaf_smooth_over_field (f ≫ p) (D.comap f)

private theorem comap_support_equals_preimage {V W : Scheme.{u}} (f : V ⟶ W) (Z : W.IdealSheafData) :
    ((Z.comap f).support : Set ↥V) = ⇑f.base ⁻¹' ((Z.support : Set ↥W)) := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

private theorem base_preimage_composition_ideal_sheaf_smooth_resolution_2 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (S : Set ↥C) :
    ⇑(a ≫ b).base ⁻¹' S = ⇑a.base ⁻¹' (⇑b.base ⁻¹' S) := by
  ext w
  exact Iff.rfl

private theorem base_preimage_equal_under_commuting_square {A B C D : Scheme.{u}} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C}
    {d : C ⟶ D} (e : a ≫ b = c ≫ d) (S : Set ↥D) :
    ⇑a.base ⁻¹' (⇑b.base ⁻¹' S) = ⇑c.base ⁻¹' (⇑d.base ⁻¹' S) := by
  rw [← base_preimage_composition_ideal_sheaf_smooth_resolution_2, ← base_preimage_composition_ideal_sheaf_smooth_resolution_2, e]

private theorem respects_equality_ideal_sheaf_smooth_resolution_3 {k : Type u} [Field k] {A : Scheme.{u}}
    {p₁ p₂ : A ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : A.IdealSheafData} {m : ℕ}
    {set_a_elem s1_2 : Set ↥A} {Z₁ Z₂ : A.IdealSheafData}
    (h : ideal_sheaf_relation A p₁ I₁ m set_a_elem Z₁) (hp : p₁ = p₂) (hI : I₁ = I₂) (hM : set_a_elem = s1_2)
    (morphism_evaluation_at_points : Z₁ = Z₂) : ideal_sheaf_relation A p₂ I₂ m s1_2 Z₂ := by
  subst hp; subst hI; subst hM; subst morphism_evaluation_at_points; exact h

private theorem respects_equality_ideal_sheaf_smooth_resolution_4 {k : Type u} [Field k] {A : Scheme.{u}}
    {p₁ p₂ : A ⟶ Spec (CommRingCat.of k)} {N₁ N₂ : A.IdealSheafData} {μ : ℕ}
    {set_a_elem s1_2 : Set ↥A} {Z₁ Z₂ : A.IdealSheafData}
    (h : ideal_sheaf_relation_aux A p₁ N₁ μ set_a_elem Z₁) (hp : p₁ = p₂) (hN : N₁ = N₂) (hM : set_a_elem = s1_2)
    (morphism_evaluation_at_points : Z₁ = Z₂) : ideal_sheaf_relation_aux A p₂ N₂ μ s1_2 Z₂ := by
  subst hp; subst hN; subst hM; subst morphism_evaluation_at_points; exact h

private def locally_ideal_sheaf_smooth_resolution_2 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ (V : Scheme.{u}) (f : V ⟶ W), IsOpenImmersion f →
    ideal_sheaf_relation V (f ≫ p) (I.comap f) m (⇑f.base ⁻¹' Mem) (Z.comap f)

private def locally_ideal_sheaf_smooth_resolution_3 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ (V : Scheme.{u}) (f : V ⟶ W), IsOpenImmersion f →
    ideal_sheaf_relation_aux V (f ≫ p) (N.comap f) μ (⇑f.base ⁻¹' Mem) (Z.comap f)

private theorem locally_from_support_containment_ideal_sheaf_smooth_resolution_2 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : ((Z.support : Set ↥W)) ⊆ Mem) :
    locally_ideal_sheaf_smooth_resolution_2 W p I m Mem Z := by
  intro V f _hf
  refine ideal_sheaf_relation.mk_3 ?_
  rw [comap_support_equals_preimage]
  exact Set.preimage_mono h

private theorem locally_from_support_containment_ideal_sheaf_smooth_resolution_3 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : ((Z.support : Set ↥W)) ⊆ Mem) :
    locally_ideal_sheaf_smooth_resolution_3 W p N μ Mem Z := by
  intro V f _hf
  refine ideal_sheaf_relation_aux.mk_3 ?_
  rw [comap_support_equals_preimage]
  exact Set.preimage_mono h

private theorem base_case_ideal_approximation {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (hm : 2 ≤ m) : locally_ideal_sheaf_smooth_resolution_2 W p I m Mem Z := by
  intro V f _hf
  exact ideal_sheaf_relation.cubic_growth_dominance hm

private theorem base_case_ideal_approximation_aux {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h_mu_bound_2 : 2 ≤ μ) : locally_ideal_sheaf_smooth_resolution_3 W p N μ Mem Z := by
  intro V f _hf
  exact ideal_sheaf_relation_aux.cubic_growth_dominance h_mu_bound_2

private theorem product_decomposition_step {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : ((M.support : Set ↥W)) ⊆ Mem) (h_mu_bound_2 : m ≤ μ)
    (morphism_evaluation_at_points : ((Z.support : Set ↥W)) ⊆ ideal_sheaf_vanishing_set N μ) (ih : locally_ideal_sheaf_smooth_resolution_3 W p N μ Mem Z) :
    locally_ideal_sheaf_smooth_resolution_2 W p I m Mem Z := by
  intro V f hf
  refine ideal_sheaf_relation.ideal_sheaf_rel (M.comap f) (N.comap f) μ ?_ ?_ h_mu_bound_2 ?_ (ih V f hf)
  · rw [hI, Scheme.IdealSheafData.comap_mul]
  · rw [comap_support_equals_preimage]
    exact Set.preimage_mono hM
  · rw [comap_support_equals_preimage]
    intro y hy
    rw [ideal_sheaf_vanishing_set_mem]
    exact le_trans ((ideal_sheaf_vanishing_set_mem N μ (f.base y)).mp (morphism_evaluation_at_points hy))
      (comap_ideal_sheaf_stalk_le f N y)

private theorem open_cover_local_to_global {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      locally_ideal_sheaf_smooth_resolution_2 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    locally_ideal_sheaf_smooth_resolution_2 W p I m Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [comap_support_equals_preimage] at h1
    exact h1
  refine ideal_sheaf_relation.localize (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _) ?_
  intro y hy
  have e1 : (f ∣_ U (f.base y) (hsup y hy)) ≫ (U (f.base y) (hsup y hy)).ι
      = (f ⁻¹ᵁ U (f.base y) (hsup y hy)).ι ≫ f := morphismRestrict_ι ..
  refine respects_equality_ideal_sheaf_smooth_resolution_3 (ih (f.base y) (hsup y hy) _ (f ∣_ U (f.base y) (hsup y hy))
    inferInstance) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, e1, Category.assoc]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  · exact base_preimage_equal_under_commuting_square e1 Mem
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]

private theorem open_cover_local_to_global_2 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      locally_ideal_sheaf_smooth_resolution_3 (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    locally_ideal_sheaf_smooth_resolution_3 W p N μ Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [comap_support_equals_preimage] at h1
    exact h1
  refine ideal_sheaf_relation_aux.ideal_sheaf_relation_aux_intro (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _) ?_
  intro y hy
  have e1 : (f ∣_ U (f.base y) (hsup y hy)) ≫ (U (f.base y) (hsup y hy)).ι
      = (f ⁻¹ᵁ U (f.base y) (hsup y hy)).ι ≫ f := morphismRestrict_ι ..
  refine respects_equality_ideal_sheaf_smooth_resolution_4 (ih (f.base y) (hsup y hy) _ (f ∣_ U (f.base y) (hsup y hy))
    inferInstance) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, e1, Category.assoc]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  · exact base_preimage_equal_under_commuting_square e1 Mem
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]

private theorem pullback_preserves_3 {k : Type u} [Field k] (opaque_X_property_from_group_data : ideal_sheaf_open_immersion_class k)
    {V W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (f : V ⟶ W) [IsOpenImmersion f]
    (U' : W.Opens) (spectral_sl2_analytic : U'.toScheme.IdealSheafData)
    (h : ideal_sheaf_smooth_over_field (U'.ι ≫ p) spectral_sl2_analytic) :
    ideal_sheaf_smooth_over_field ((f ⁻¹ᵁ U').ι ≫ (f ≫ p)) (spectral_sl2_analytic.comap (f ∣_ U')) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have h2 := opaque_X_property_from_group_data.open_immersion (f ∣_ U') (U'.ι ≫ p) spectral_sl2_analytic h
  have bounded_rational_projection_with_lifting_main_implication_chains : (f ∣_ U') ≫ (U'.ι ≫ p) = (f ⁻¹ᵁ U').ι ≫ (f ≫ p) := by
    rw [← Category.assoc, e1, Category.assoc]
  rwa [bounded_rational_projection_with_lifting_main_implication_chains] at h2

private theorem support_subset_pullback {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (spectral_sl2_analytic : U'.toScheme.IdealSheafData) (K : W.IdealSheafData)
    (h : ((K.comap U'.ι).support : Set ↥U'.toScheme) ⊆ ((spectral_sl2_analytic.support : Set ↥U'.toScheme))) :
    ((((K.comap f).comap (f ⁻¹ᵁ U').ι).support : Set ↥(f ⁻¹ᵁ U').toScheme)) ⊆
      (((spectral_sl2_analytic.comap (f ∣_ U')).support : Set ↥(f ⁻¹ᵁ U').toScheme)) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have main_implication_chain_main_implication_chains_2 : (K.comap f).comap (f ⁻¹ᵁ U').ι = (K.comap U'.ι).comap (f ∣_ U') := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  rw [main_implication_chain_main_implication_chains_2, comap_support_equals_preimage (f ∣_ U') (K.comap U'.ι), comap_support_equals_preimage (f ∣_ U') spectral_sl2_analytic]
  exact Set.preimage_mono h

private theorem openness_preserved_under_pullback {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (spectral_sl2_analytic : U'.toScheme.IdealSheafData) (K : W.IdealSheafData)
    (h : IsOpen (⇑spectral_sl2_analytic.subschemeι.base ⁻¹'
      (((K.comap U'.ι).support : Set ↥U'.toScheme)))) :
    IsOpen (⇑(spectral_sl2_analytic.comap (f ∣_ U')).subschemeι.base ⁻¹'
      ((((K.comap f).comap (f ⁻¹ᵁ U').ι).support : Set ↥(f ⁻¹ᵁ U').toScheme))) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have main_implication_chain_main_implication_chains_2 : (K.comap f).comap (f ⁻¹ᵁ U').ι = (K.comap U'.ι).comap (f ∣_ U') := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  rw [main_implication_chain_main_implication_chains_2, comap_support_equals_preimage (f ∣_ U') (K.comap U'.ι),
    base_preimage_equal_under_commuting_square (comap_subscheme_map_commutes (f ∣_ U') spectral_sl2_analytic).symm
      (((K.comap U'.ι).support : Set ↥U'.toScheme))]
  exact h.preimage (ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic).base.hom.continuous

private theorem pullback_preserves {k : Type u} [Field k] (opaque_X_property_from_group_data : ideal_sheaf_open_immersion_class k)
    {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (U' : W.Opens)
    (spectral_sl2_analytic : U'.toScheme.IdealSheafData) (geometric_sum_divisibility : spectral_sl2_analytic.subscheme.IdealSheafData)
    (h : gen_generic_preservation geometric_sum_divisibility) :
    gen_generic_preservation (geometric_sum_divisibility.comap (ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic)) := by
  have : IsOpenImmersion (ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic) :=
    opaque_X_property_from_group_data.h_open_immersion_2 (f ∣_ U') spectral_sl2_analytic
  exact opaque_X_property_from_group_data.h_prop (ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic) geometric_sum_divisibility h

private theorem local_comap_condition_pullback {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (spectral_sl2_analytic : U'.toScheme.IdealSheafData) (N : W.IdealSheafData) (Mem : Set ↥W)
    (geometric_sum_divisibility : spectral_sl2_analytic.subscheme.IdealSheafData)
    (h : ∀ x : ↥spectral_sl2_analytic.subscheme, (spectral_sl2_analytic.subschemeι ≫ U'.ι).base x ∉ Mem →
      ∃ V₀ : spectral_sl2_analytic.subscheme.Opens, x ∈ V₀ ∧
        geometric_sum_divisibility.comap V₀.ι = ((N.comap U'.ι).comap spectral_sl2_analytic.subschemeι).comap V₀.ι)
    (x : ↥(spectral_sl2_analytic.comap (f ∣_ U')).subscheme)
    (hx : ((spectral_sl2_analytic.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x ∉ ⇑f.base ⁻¹' Mem) :
    ∃ V₁ : (spectral_sl2_analytic.comap (f ∣_ U')).subscheme.Opens, x ∈ V₁ ∧
      (geometric_sum_divisibility.comap (ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic)).comap V₁.ι =
        (((N.comap f).comap (f ⁻¹ᵁ U').ι).comap
          (spectral_sl2_analytic.comap (f ∣_ U')).subschemeι).comap V₁.ι := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have e2 : ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic ≫ spectral_sl2_analytic.subschemeι
      = (spectral_sl2_analytic.comap (f ∣_ U')).subschemeι ≫ (f ∣_ U') := comap_subscheme_map_commutes ..
  have eval_rename_sum_inr_eq_aeval_map : ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic ≫ spectral_sl2_analytic.subschemeι ≫ U'.ι
      = (spectral_sl2_analytic.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι ≫ f := by
    rw [← Category.assoc, e2, Category.assoc, e1]
  have h_sub_ne_zero : (spectral_sl2_analytic.subschemeι ≫ U'.ι).base ((ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic).base x)
      = f.base (((spectral_sl2_analytic.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x) :=
    congrArg (fun t : (spectral_sl2_analytic.comap (f ∣_ U')).subscheme ⟶ W => t.base x) eval_rename_sum_inr_eq_aeval_map
  have hx' : (spectral_sl2_analytic.subschemeι ≫ U'.ι).base ((ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic).base x) ∉ Mem := by
    intro hmem
    apply hx
    show f.base (((spectral_sl2_analytic.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x) ∈ Mem
    rw [← h_sub_ne_zero]
    exact hmem
  obtain ⟨V₀, v0_exists, v_bound⟩ := h _ hx'
  refine ⟨(ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic) ⁻¹ᵁ V₀, v0_exists, ?_⟩
  have hc := congrArg (fun K => Scheme.IdealSheafData.comap K
      ((ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic) ∣_ V₀)) v_bound
  have h_weight_2 : ((ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic) ⁻¹ᵁ V₀).ι ≫ ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic
      = ((ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic) ∣_ V₀) ≫ V₀.ι := (morphismRestrict_ι ..).symm
  have opaque_ten_hypothesis_implication_chain : ((ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic) ⁻¹ᵁ V₀).ι ≫ (spectral_sl2_analytic.comap (f ∣_ U')).subschemeι ≫
        (f ⁻¹ᵁ U').ι ≫ f
      = ((ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic) ∣_ V₀) ≫ V₀.ι ≫ spectral_sl2_analytic.subschemeι ≫ U'.ι := by
    rw [← eval_rename_sum_inr_eq_aeval_map, ← Category.assoc, h_weight_2, Category.assoc]
  simp only [← Scheme.IdealSheafData.comap_comp] at hc ⊢
  rw [h_weight_2, opaque_ten_hypothesis_implication_chain]
  exact hc

private theorem pullback_preserves_2 {k : Type u} [Field k] (opaque_X_property_from_group_data : ideal_sheaf_open_immersion_class k)
    {V W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (f : V ⟶ W) [IsOpenImmersion f]
    (U' : W.Opens) (spectral_sl2_analytic : U'.toScheme.IdealSheafData) (Z : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (geometric_sum_divisibility : spectral_sl2_analytic.subscheme.IdealSheafData)
    (h : locally_ideal_sheaf_smooth_resolution_2 spectral_sl2_analytic.subscheme (spectral_sl2_analytic.subschemeι ≫ (U'.ι ≫ p)) geometric_sum_divisibility μ
      (⇑(spectral_sl2_analytic.subschemeι ≫ U'.ι).base ⁻¹' Mem) ((Z.comap U'.ι).comap spectral_sl2_analytic.subschemeι)) :
    ideal_sheaf_relation (spectral_sl2_analytic.comap (f ∣_ U')).subscheme
      ((spectral_sl2_analytic.comap (f ∣_ U')).subschemeι ≫ ((f ⁻¹ᵁ U').ι ≫ (f ≫ p)))
      (geometric_sum_divisibility.comap (ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic)) μ
      (⇑((spectral_sl2_analytic.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base ⁻¹' (⇑f.base ⁻¹' Mem))
      (((Z.comap f).comap (f ⁻¹ᵁ U').ι).comap (spectral_sl2_analytic.comap (f ∣_ U')).subschemeι) := by
  have hq : IsOpenImmersion (ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic) :=
    opaque_X_property_from_group_data.h_open_immersion_2 (f ∣_ U') spectral_sl2_analytic
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have e2 : ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic ≫ spectral_sl2_analytic.subschemeι
      = (spectral_sl2_analytic.comap (f ∣_ U')).subschemeι ≫ (f ∣_ U') := comap_subscheme_map_commutes ..
  have eval_rename_sum_inr_eq_aeval_map : ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic ≫ spectral_sl2_analytic.subschemeι ≫ U'.ι
      = (spectral_sl2_analytic.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι ≫ f := by
    rw [← Category.assoc, e2, Category.assoc, e1]
  have final_cond : ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic ≫ (spectral_sl2_analytic.subschemeι ≫ U'.ι)
      = ((spectral_sl2_analytic.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι) ≫ f := by
    rw [Category.assoc]; exact eval_rename_sum_inr_eq_aeval_map
  refine respects_equality_ideal_sheaf_smooth_resolution_3 (h _ (ideal_sheaf_comap_subscheme_map (f ∣_ U') spectral_sl2_analytic) hq) ?_ rfl ?_ ?_
  · have h5 := congrArg (fun t : (spectral_sl2_analytic.comap (f ∣_ U')).subscheme ⟶ W => t ≫ p) eval_rename_sum_inr_eq_aeval_map
    simpa only [Category.assoc] using h5
  · exact base_preimage_equal_under_commuting_square final_cond Mem
  · simp only [← Scheme.IdealSheafData.comap_comp]
    rw [eval_rename_sum_inr_eq_aeval_map]

private theorem open_cover_global {k : Type u} [Field k] (opaque_X_property_from_group_data : ideal_sheaf_open_immersion_class k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), ideal_sheaf_smooth_over_field ((U z hz).ι ≫ p) (H z hz))
    (nat_le_mul_height : ∀ (z : ↥W) (hz : z ∈ Z.support),
      (((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
        (((H z hz).support : Set ↥(U z hz).toScheme)))
    (h_restricted_prod : ∀ (z : ↥W) (hz : z ∈ Z.support),
      (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
        (((H z hz).support : Set ↥(U z hz).toScheme)))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
    (h_j_eq_none : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme))))
    (h_ideal_sheaf_7 : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : (H z hz).subscheme.IdealSheafData),
      J z hz = some geometric_sum_divisibility → gen_generic_preservation geometric_sum_divisibility)
    (ideal_sheaf_data_3 : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : (H z hz).subscheme.IdealSheafData),
      J z hz = some geometric_sum_divisibility → ∀ x : ↥(H z hz).subscheme,
        ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
        ∃ V₀ : (H z hz).subscheme.Opens, x ∈ V₀ ∧
          geometric_sum_divisibility.comap V₀.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V₀.ι)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (geometric_sum_divisibility : (H z hz).subscheme.IdealSheafData),
      J z hz = some geometric_sum_divisibility →
      locally_ideal_sheaf_smooth_resolution_2 (H z hz).subscheme ((H z hz).subschemeι ≫ ((U z hz).ι ≫ p)) geometric_sum_divisibility μ
        (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
        ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
    locally_ideal_sheaf_smooth_resolution_3 W p N μ Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [comap_support_equals_preimage] at h1
    exact h1
  refine ideal_sheaf_relation_aux.main_iteration_to (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _)
    (fun y hy => (H (f.base y) (hsup y hy)).comap (f ∣_ U (f.base y) (hsup y hy)))
    (fun y hy => pullback_preserves_3 opaque_X_property_from_group_data f (U (f.base y) (hsup y hy))
      (H (f.base y) (hsup y hy)) (hH _ _))
    (fun y hy => support_subset_pullback f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) N
      (nat_le_mul_height _ _))
    (fun y hy => support_subset_pullback f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z
      (h_restricted_prod _ _))
    (fun y hy => (J (f.base y) (hsup y hy)).map (fun geometric_sum_divisibility =>
      geometric_sum_divisibility.comap (ideal_sheaf_comap_subscheme_map (f ∣_ U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)))))
    ?_ ?_ ?_ ?_
  · intro y hy hnone
    have h_j_le_pow_n : J (f.base y) (hsup y hy) = none := by
      cases left_kernel_of_one_minus_eps : J (f.base y) (hsup y hy) with
      | none => rfl
      | some geometric_sum_divisibility =>
          rw [left_kernel_of_one_minus_eps] at hnone
          simp at hnone
    exact openness_preserved_under_pullback f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z
      (h_j_eq_none _ _ h_j_le_pow_n)
  · intro y hy h_extra_cond hsome
    cases left_kernel_of_one_minus_eps : J (f.base y) (hsup y hy) with
    | none =>
        rw [left_kernel_of_one_minus_eps] at hsome
        simp at hsome
    | some geometric_sum_divisibility =>
        rw [left_kernel_of_one_minus_eps] at hsome
        have j_eq_inv_mul : geometric_sum_divisibility.comap (ideal_sheaf_comap_subscheme_map (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = h_extra_cond := Option.some.inj hsome
        subst j_eq_inv_mul
        exact pullback_preserves opaque_X_property_from_group_data f (U (f.base y) (hsup y hy))
          (H (f.base y) (hsup y hy)) geometric_sum_divisibility (h_ideal_sheaf_7 _ _ geometric_sum_divisibility left_kernel_of_one_minus_eps)
  · intro y hy h_extra_cond hsome x hx
    cases left_kernel_of_one_minus_eps : J (f.base y) (hsup y hy) with
    | none =>
        rw [left_kernel_of_one_minus_eps] at hsome
        simp at hsome
    | some geometric_sum_divisibility =>
        rw [left_kernel_of_one_minus_eps] at hsome
        have j_eq_inv_mul : geometric_sum_divisibility.comap (ideal_sheaf_comap_subscheme_map (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = h_extra_cond := Option.some.inj hsome
        subst j_eq_inv_mul
        exact local_comap_condition_pullback f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) N Mem geometric_sum_divisibility
          (ideal_sheaf_data_3 _ _ geometric_sum_divisibility left_kernel_of_one_minus_eps) x hx
  · intro y hy h_extra_cond hsome
    cases left_kernel_of_one_minus_eps : J (f.base y) (hsup y hy) with
    | none =>
        rw [left_kernel_of_one_minus_eps] at hsome
        simp at hsome
    | some geometric_sum_divisibility =>
        rw [left_kernel_of_one_minus_eps] at hsome
        have j_eq_inv_mul : geometric_sum_divisibility.comap (ideal_sheaf_comap_subscheme_map (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = h_extra_cond := Option.some.inj hsome
        subst j_eq_inv_mul
        exact pullback_preserves_2 opaque_X_property_from_group_data f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z μ Mem
          geometric_sum_divisibility (ih _ _ geometric_sum_divisibility left_kernel_of_one_minus_eps)

private theorem implies_2 {k : Type u} [Field k] (opaque_X_property_from_group_data : ideal_sheaf_open_immersion_class k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : ideal_sheaf_relation W p I m Mem Z) :
    locally_ideal_sheaf_smooth_resolution_2 W p I m Mem Z :=
  ideal_sheaf_relation.rec (motive_1 := fun W p I m Mem Z _ => locally_ideal_sheaf_smooth_resolution_2 W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => locally_ideal_sheaf_smooth_resolution_3 W p N μ Mem Z)
    (fun h => locally_from_support_containment_ideal_sheaf_smooth_resolution_2 h)
    (fun hm => base_case_ideal_approximation hm)
    (fun M N μ hI hM h_mu_bound_2 morphism_evaluation_at_points _ ih => product_decomposition_step M N μ hI hM h_mu_bound_2 morphism_evaluation_at_points ih)
    (fun U hU _ ih => open_cover_local_to_global U hU ih)
    (fun h => locally_from_support_containment_ideal_sheaf_smooth_resolution_3 h)
    (fun h_mu_bound_2 => base_case_ideal_approximation_aux h_mu_bound_2)
    (fun U hU _ ih => open_cover_local_to_global_2 U hU ih)
    (fun U hU H hH nat_le_mul_height h_restricted_prod J h_j_eq_none h_ideal_sheaf_7 ideal_sheaf_data_3 _ ih =>
      open_cover_global opaque_X_property_from_group_data U hU H hH nat_le_mul_height h_restricted_prod J h_j_eq_none h_ideal_sheaf_7 ideal_sheaf_data_3 ih)
    h

private theorem implies_x {k : Type u} [Field k] (opaque_X_property_from_group_data : ideal_sheaf_open_immersion_class k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : ideal_sheaf_relation_aux W p N μ Mem Z) :
    locally_ideal_sheaf_smooth_resolution_3 W p N μ Mem Z :=
  ideal_sheaf_relation_aux.rec (motive_1 := fun W p I m Mem Z _ => locally_ideal_sheaf_smooth_resolution_2 W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => locally_ideal_sheaf_smooth_resolution_3 W p N μ Mem Z)
    (fun h => locally_from_support_containment_ideal_sheaf_smooth_resolution_2 h)
    (fun hm => base_case_ideal_approximation hm)
    (fun M N μ hI hM h_mu_bound_2 morphism_evaluation_at_points _ ih => product_decomposition_step M N μ hI hM h_mu_bound_2 morphism_evaluation_at_points ih)
    (fun U hU _ ih => open_cover_local_to_global U hU ih)
    (fun h => locally_from_support_containment_ideal_sheaf_smooth_resolution_3 h)
    (fun h_mu_bound_2 => base_case_ideal_approximation_aux h_mu_bound_2)
    (fun U hU _ ih => open_cover_local_to_global_2 U hU ih)
    (fun U hU H hH nat_le_mul_height h_restricted_prod J h_j_eq_none h_ideal_sheaf_7 ideal_sheaf_data_3 _ ih =>
      open_cover_global opaque_X_property_from_group_data U hU H hH nat_le_mul_height h_restricted_prod J h_j_eq_none h_ideal_sheaf_7 ideal_sheaf_data_3 ih)
    h

theorem ideal_sheaf_relation.open_immersion_preserves_gen_generic {k : Type u} [Field k]
    (opaque_X_property_from_group_data : ideal_sheaf_open_immersion_class k) {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : ideal_sheaf_relation W p I m Mem Z)
    {V : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] :
    ideal_sheaf_relation V (f ≫ p) (I.comap f) m (f.base ⁻¹' Mem) (Z.comap f) :=
  implies_2 opaque_X_property_from_group_data h V f inferInstance

theorem ideal_sheaf_relation_aux.open_immersion_preserves_gen_generic {k : Type u} [Field k]
    (opaque_X_property_from_group_data : ideal_sheaf_open_immersion_class k) {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : ideal_sheaf_relation_aux W p N μ Mem Z)
    {V : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] :
    ideal_sheaf_relation_aux V (f ≫ p) (N.comap f) μ (f.base ⁻¹' Mem) (Z.comap f) :=
  implies_x opaque_X_property_from_group_data h V f inferInstance

theorem ideal_sheaf_relation.mk_chart_data {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : ideal_sheaf_relation W p I m Mem Z)
    (opaque_X_property_from_group_data : ideal_sheaf_open_immersion_class k) (U : W.Opens) :
    ideal_sheaf_relation U.toScheme (U.ι ≫ p) (I.comap U.ι) m (U.ι.base ⁻¹' Mem) (Z.comap U.ι) :=
  h.open_immersion_preserves_gen_generic opaque_X_property_from_group_data U.ι

theorem ideal_sheaf_relation_aux.mk_chart_data {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : ideal_sheaf_relation_aux W p N μ Mem Z)
    (opaque_X_property_from_group_data : ideal_sheaf_open_immersion_class k) (U : W.Opens) :
    ideal_sheaf_relation_aux U.toScheme (U.ι ≫ p) (N.comap U.ι) μ (U.ι.base ⁻¹' Mem) (Z.comap U.ι) :=
  h.open_immersion_preserves_gen_generic opaque_X_property_from_group_data U.ι

end ideal_sheaf_smooth_resolution
