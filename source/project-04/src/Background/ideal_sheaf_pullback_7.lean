import Mathlib
import Background.etale_pullback_scheme
import Background.ideal_sheaf_localization_4
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.ideal_sheaf_jacobian_2
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_power_iteration
import Background.kaehler_differential_scheme
import Background.ideal_sheaf_restriction
import Background.ideal_sheaf_morphism_3
import Background.scheme_stalk_germ_transfer
import Background.ideal_sheaf_localization_2

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem comap_ideal_sheaf_agree_on_subscheme {A B C : Scheme.{u}} (ι : A ⟶ B) (F G : B ⟶ C)
    (I J : C.IdealSheafData) (h : (I.comap F).comap ι = (J.comap G).comap ι) :
    I.comap (ι ≫ F) = J.comap (ι ≫ G) := by
  have hF : I.comap (ι ≫ F) = (I.comap F).comap ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  have hG : J.comap (ι ≫ G) = (J.comap G).comap ι := by
    simp [Scheme.IdealSheafData.comap_comp]
  rw [hF, hG]
  exact h

private theorem comap_ideal_sheaf_open_embedding {Y Z : Scheme.{u}} (J : Y.IdealSheafData)
    (U : Y.Opens) (g : Z ⟶ U.toScheme) : J.comap (g ≫ U.ι) = (ideal_sheaf_data_restrict J U).comap g := by
  show J.comap (g ≫ U.ι) = (J.comap U.ι).comap g
  simp [Scheme.IdealSheafData.comap_comp]

private theorem comap_ideal_sheaf_induced_morphism_to_subscheme {A B : Scheme.{u}} (f : A ⟶ B) (I : B.IdealSheafData) :
    ∃ θ : (I.comap f).subscheme ⟶ I.subscheme,
      θ ≫ I.subschemeι = (I.comap f).subschemeι ≫ f := by
  have h2 : Scheme.Hom.ker I.subschemeι ≤
      Scheme.Hom.ker ((I.comap f).subschemeι ≫ f) := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.ker_subschemeι]
    exact Scheme.IdealSheafData.le_map_comap I f
  exact ⟨AlgebraicGeometry.IsClosedImmersion.lift I.subschemeι _ h2,
    AlgebraicGeometry.IsClosedImmersion.lift_fac I.subschemeι _ h2⟩

private theorem range_subset_open_preimage {T W Z S : Scheme.{u}} (h_tendsto_11 : T ⟶ W) (h_morphism_6 : W ⟶ Z)
    (θ : T ⟶ S) (σ : S ⟶ Z) (hθ : θ ≫ σ = h_tendsto_11 ≫ h_morphism_6) (h_opens_2 : Z.Opens)
    (hsub : Set.range ⇑h_morphism_6.base ⊆ (h_opens_2 : Set ↥Z)) :
    Set.range ⇑θ.base ⊆ Set.range ⇑((σ ⁻¹ᵁ h_opens_2).ι).base := by
  rw [Scheme.Opens.range_ι]
  rintro z ⟨y, rfl⟩
  show σ.base (θ.base y) ∈ h_opens_2
  have hb : (θ ≫ σ).base y = (h_tendsto_11 ≫ h_morphism_6).base y := by rw [hθ]
  have hb2 : σ.base (θ.base y) = h_morphism_6.base (h_tendsto_11.base y) := hb
  rw [hb2]
  exact hsub ⟨h_tendsto_11.base y, rfl⟩

private theorem cancel_morphism_equality_via_factorization {T W Z S S' Q : Scheme.{u}}
    (h_tendsto_11 : T ⟶ W) (h_morphism_6 : W ⟶ Z) (σ : S ⟶ Z) (j : S' ⟶ S) (θ : T ⟶ S) (δ : T ⟶ S')
    (F G : Z ⟶ Q) (hθ : θ ≫ σ = h_tendsto_11 ≫ h_morphism_6) (hδ : δ ≫ j = θ)
    (heq : j ≫ σ ≫ F = j ≫ σ ≫ G) :
    h_tendsto_11 ≫ h_morphism_6 ≫ F = h_tendsto_11 ≫ h_morphism_6 ≫ G := by
  have h1 : h_tendsto_11 ≫ h_morphism_6 ≫ F = δ ≫ j ≫ σ ≫ F := by
    rw [← Category.assoc h_tendsto_11 h_morphism_6 F, ← hθ, ← hδ]
    simp only [Category.assoc]
  have h2 : h_tendsto_11 ≫ h_morphism_6 ≫ G = δ ≫ j ≫ σ ≫ G := by
    rw [← Category.assoc h_tendsto_11 h_morphism_6 G, ← hθ, ← hδ]
    simp only [Category.assoc]
  rw [h1, h2, heq]

theorem smooth_ideal_sheaf_data_nonempty_comparison (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (A : P.IdealSheafData) {μ : ℕ} (hμ : 1 ≤ μ) (hinv : ideal_sheaf_convergence_condition k p A μ)
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (h_covering_cond_5 : tale_covering_condition p (H₁ :: N)) (h_covering_7 : tale_covering_condition p (H₂ :: N))
    (hadm₁ : ideal_sheaf_local_covering_condition k p A μ H₁)
    (hadm₂ : ideal_sheaf_local_covering_condition k p A μ H₂)
    (pt : P) (existence_special_eigenvector : pt ∈ ideal_sheaf_vanishing_set A μ) :
    Nonempty (tale_pair_structure k p A μ N H₁ H₂ pt) := by
  obtain ⟨V, h_affine_open_4, h_v, n, c₁, c₂, γ, j₀, hH₁, hH₂, h_last_component_7, h_second_component_17, h_represent, h_obtained_10, co_intertwining, h_intertwining_prop,
      _, pair_snd⟩ :=
    admissible_pair_local_chart_existence A hμ N H₁ H₂ h_covering_cond_5 h_covering_7 hadm₁ hadm₂ pt existence_special_eigenvector
  have locally_finite_type_7 : LocallyOfFiniteType (pullback_fst_to_P c₁ c₂ ≫ p) := inferInstance
  have locally_noetherian_instance : IsLocallyNoetherian (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂) :=
    LocallyOfFiniteType.isLocallyNoetherian (f := pullback_fst_to_P c₁ c₂ ≫ p)
  have h_locally_noetherian : IsLocallyNoetherian
      ((iterate_ideal_sheaf_op k p A μ).comap (pullback_fst_to_P c₁ c₂)).subscheme := by
    have : LocallyOfFiniteType
        (((iterate_ideal_sheaf_op k p A μ).comap (pullback_fst_to_P c₁ c₂)).subschemeι ≫
          (pullback_fst_to_P c₁ c₂ ≫ p)) := inferInstance
    exact LocallyOfFiniteType.isLocallyNoetherian
      (f := ((iterate_ideal_sheaf_op k p A μ).comap (pullback_fst_to_P c₁ c₂)).subschemeι ≫
        (pullback_fst_to_P c₁ c₂ ≫ p))
  obtain ⟨h_log_height_bound_9, h_opens_2, obtain_fourth_2, h_stalk_ideal_eq, _, h_last_component_4, h_extra_13, h_witness_43⟩ :=
    local_agreement_with_ideal_comap k p A hμ hinv h_affine_open_4 c₁ c₂ j₀
      (fun i hi => (co_intertwining i hi).symm) pt h_v
      ((cover_element_bounded_iff_section_in_scaled_ideal k p A μ h_affine_open_4 c₁ j₀).mp h_last_component_7)
      ((cover_element_bounded_iff_section_in_scaled_ideal k p A μ h_affine_open_4 c₂ j₀).mp h_second_component_17)
      h_represent h_obtained_10 (vanishing_locus_subset_support k p A hμ existence_special_eigenvector)
  obtain ⟨upper_sub, h_bound_39⟩ : ∃ upper_sub : (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).affineOpens,
      point_in_pullback_fiber c₁ c₂ pt h_v h_log_height_bound_9 ∈ upper_sub.1 := by
    have hx : point_in_pullback_fiber c₁ c₂ pt h_v h_log_height_bound_9 ∈
        (⨆ U : (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).affineOpens, (U : (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).Opens)) := by
      rw [AlgebraicGeometry.iSup_affineOpens_eq_top (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂)]
      trivial
    obtain ⟨U, hU⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨U, hU⟩
  obtain ⟨g, h_valuation_bound_2, h_g_exists_5⟩ :=
    upper_sub.2.exists_basicOpen_le (⟨point_in_pullback_fiber c₁ c₂ pt h_v h_log_height_bound_9, obtain_fourth_2⟩ : h_opens_2) h_bound_39
  have h_last_hypothesis_2 : IsAffineOpen ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g) :=
    ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).affineBasicOpen g).2
  have etale_2 : AlgebraicGeometry.Etale
      (((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι ≫ pullback_fst_to_P c₁ c₂) := inferInstance
  have h_etale_9 : AlgebraicGeometry.Etale
      (((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι ≫ pullback_snd_to_P c₁ c₂) := inferInstance
  have h_smooth_25 : AlgebraicGeometry.Smooth
      (((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι ≫ pullback_fst_to_P c₁ c₂) := inferInstance
  have locally_finite_type_12 : LocallyOfFiniteType
      ((((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι ≫ pullback_fst_to_P c₁ c₂) ≫ p) := inferInstance
  have e1 : H₁.comap (pullback_fst_to_P c₁ c₂)
      = (c₁.pullback_ideal {j₀}).comap (Limits.pullback.fst c₁.map c₂.map) :=
    (comap_ideal_sheaf_open_embedding H₁ V (Limits.pullback.fst c₁.map c₂.map)).trans
      (congrArg (fun K : V.toScheme.IdealSheafData =>
        K.comap (Limits.pullback.fst c₁.map c₂.map)) hH₁)
  have e2 : H₂.comap (pullback_snd_to_P c₁ c₂)
      = (c₂.pullback_ideal {j₀}).comap (Limits.pullback.snd c₁.map c₂.map) :=
    (comap_ideal_sheaf_open_embedding H₂ V (Limits.pullback.snd c₁.map c₂.map)).trans
      (congrArg (fun K : V.toScheme.IdealSheafData =>
        K.comap (Limits.pullback.snd c₁.map c₂.map)) hH₂)
  have eval_rename_sum_inr_eq_aeval_map : H₁.comap (pullback_fst_to_P c₁ c₂) = H₂.comap (pullback_snd_to_P c₁ c₂) :=
    e1.trans (h_extra_13.trans e2.symm)
  refine ⟨{ W := ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).toScheme
          , f₁ := ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι ≫ pullback_fst_to_P c₁ c₂
          , f₂ := ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι ≫ pullback_snd_to_P c₁ c₂
          , w := ⟨point_in_pullback_fiber c₁ c₂ pt h_v h_log_height_bound_9, h_g_exists_5⟩
          , is_affine_open_3 := h_last_hypothesis_2
          , etale_f1 := etale_2
          , h_etale_4 := h_etale_9
          , h_locally_finite_type_19 := locally_finite_type_12
          , base_map := ?_
          , base_map_to_pt := ?_
          , h_comap_eq_4 := ?_
          , comap_eq_2 := ?_
          , comap_eq_3 := ?_
          , comp_p := ?_
          , tale_pair_field := ?_ }⟩
  · exact first_map_base_sends_pullback_point_to_p c₁ c₂ pt h_v h_log_height_bound_9
  · exact second_map_base_sends_pullback_point_to_p c₁ c₂ pt h_v h_log_height_bound_9
  · refine comap_ideal_sheaf_agree_on_subscheme ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι (pullback_fst_to_P c₁ c₂)
      (pullback_snd_to_P c₁ c₂) A A ?_
    exact ideal_sheaf_data_eq_of_stalk_eq_on_open _ _ ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g)
      (fun y hy => h_stalk_ideal_eq y (h_valuation_bound_2 hy))
  · refine comap_ideal_sheaf_agree_on_subscheme ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι (pullback_fst_to_P c₁ c₂)
      (pullback_snd_to_P c₁ c₂) H₁ H₂ ?_
    exact congrArg (fun J : (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).IdealSheafData =>
      J.comap ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι) eval_rename_sum_inr_eq_aeval_map
  · intro J left_kernel_of_one_minus_eps
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp left_kernel_of_one_minus_eps
    have key : (N[i]'hi).comap (pullback_fst_to_P c₁ c₂) = (N[i]'hi).comap (pullback_snd_to_P c₁ c₂) := by
      obtain ⟨hnone, hsome⟩ := h_intertwining_prop i hi
      have comap_pullback_fst : (N[i]'hi).comap (pullback_fst_to_P c₁ c₂)
          = (ideal_sheaf_data_restrict (N[i]'hi) V).comap (Limits.pullback.fst c₁.map c₂.map) :=
        comap_ideal_sheaf_open_embedding _ V _
      have comap_mem : (N[i]'hi).comap (pullback_snd_to_P c₁ c₂)
          = (ideal_sheaf_data_restrict (N[i]'hi) V).comap (Limits.pullback.snd c₁.map c₂.map) :=
        comap_ideal_sheaf_open_embedding _ V _
      rw [comap_pullback_fst, comap_mem]
      cases hγ : γ i with
      | none =>
        rw [hnone hγ, Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.comap_top]
      | some pair_element =>
        have j_eq_j_prime : pair_element ≠ j₀ := by
          intro h
          exact pair_snd i (by rw [hγ, h])
        have h_not_mem_3 : j₀ ∉ ({pair_element} : Finset (Fin n)) := by
          simp only [Finset.mem_singleton]
          exact fun h => j_eq_j_prime h.symm
        rw [hsome pair_element hγ, comap_sections_agree_via_pullback c₁ c₂ {pair_element}, h_witness_43 {pair_element} h_not_mem_3]
    refine comap_ideal_sheaf_agree_on_subscheme ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι (pullback_fst_to_P c₁ c₂)
      (pullback_snd_to_P c₁ c₂) (N[i]'hi) (N[i]'hi) ?_
    exact congrArg (fun J : (pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).IdealSheafData =>
      J.comap ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι) key
  · have hcs := equalizer_maps_agree_after_composition c₁ c₂
    simp only [Category.assoc] at hcs ⊢
    rw [hcs]
  · have iterate_ideal : iterate_ideal_sheaf_op k
          ((((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι ≫ pullback_fst_to_P c₁ c₂) ≫ p)
          (A.comap (((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι ≫ pullback_fst_to_P c₁ c₂)) μ
        = ((iterate_ideal_sheaf_op k p A μ).comap (pullback_fst_to_P c₁ c₂)).comap
            ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι := by
      simp only [iterate_ideal_sheaf_op_unfold]
      rw [smooth_rank_stratification_comap k p
        (((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι ≫ pullback_fst_to_P c₁ c₂) (μ - 1) A]
      simp [Scheme.IdealSheafData.comap_comp]
    rw [iterate_ideal]
    obtain ⟨θ, hθ⟩ :=
      comap_ideal_sheaf_induced_morphism_to_subscheme ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι
        ((iterate_ideal_sheaf_op k p A μ).comap (pullback_fst_to_P c₁ c₂))
    have hsub : Set.range ⇑(((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι).base ⊆
        (h_opens_2 : Set ↥(pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂)) := by
      rw [Scheme.Opens.range_ι]
      intro z hz
      exact h_valuation_bound_2 hz
    have hrange := range_subset_open_preimage
      ((((iterate_ideal_sheaf_op k p A μ).comap (pullback_fst_to_P c₁ c₂)).comap
        ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι).subschemeι)
      ((pullback_scheme_ideal_sheaf_smooth_resolution c₁ c₂).basicOpen g).ι θ
      (((iterate_ideal_sheaf_op k p A μ).comap (pullback_fst_to_P c₁ c₂)).subschemeι) hθ h_opens_2 hsub
    exact cancel_morphism_equality_via_factorization _ _ _
      ((((iterate_ideal_sheaf_op k p A μ).comap (pullback_fst_to_P c₁ c₂)).subschemeι ⁻¹ᵁ h_opens_2).ι)
      θ (IsOpenImmersion.lift _ θ hrange) (pullback_fst_to_P c₁ c₂) (pullback_snd_to_P c₁ c₂)
      hθ (IsOpenImmersion.lift_fac _ θ hrange) h_last_component_4

theorem smooth_etal_cover_agreeing_ideal_sheaf_data (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [LocallyOfFiniteType p] [QuasiCompact p]
    (A : P.IdealSheafData) {μ : ℕ} (hμ : 1 ≤ μ) (hinv : ideal_sheaf_convergence_condition k p A μ)
    (h_ideal_sheaf_bound_2 : ∀ x : P, ideal_sheaf_order A x ≤ (μ : ℕ∞))
    (N : List P.IdealSheafData) (H₁ H₂ : P.IdealSheafData)
    (h_covering_cond_5 : tale_covering_condition p (H₁ :: N)) (h_covering_7 : tale_covering_condition p (H₂ :: N))
    (hadm₁ : ideal_sheaf_local_covering_condition k p A μ H₁)
    (hadm₂ : ideal_sheaf_local_covering_condition k p A μ H₂) :
    ∃ (V : Scheme.{u}) (g₁ : V ⟶ P) (g₂ : V ⟶ P) (_ : Etale g₁) (_ : Etale g₂)
      (_ : QuasiCompact (g₁ ≫ p)) (h_intro_96 : LocallyOfFiniteType (g₁ ≫ p)),
      g₁ ≫ p = g₂ ≫ p ∧
      ideal_sheaf_vanishing_set A μ ⊆ Set.range ⇑g₁.base ∧
      ideal_sheaf_vanishing_set A μ ⊆ Set.range ⇑g₂.base ∧
      A.comap g₁ = A.comap g₂ ∧
      H₁.comap g₁ = H₂.comap g₂ ∧
      N.map (fun J => J.comap g₁) = N.map (fun J => J.comap g₂) ∧
      (@iterate_ideal_sheaf_op k _ _ V (g₁ ≫ p) h_intro_96 (A.comap g₁) μ).subschemeι ≫ g₁ =
        (@iterate_ideal_sheaf_op k _ _ V (g₁ ≫ p) h_intro_96 (A.comap g₁) μ).subschemeι ≫ g₂ :=
  global_etale_covering_with_compatible_ideal_sheaves k p A μ N H₁ H₂
    (fun pt existence_special_eigenvector =>
      smooth_ideal_sheaf_data_nonempty_comparison k p A hμ hinv N H₁ H₂ h_covering_cond_5 h_covering_7 hadm₁ hadm₂ pt existence_special_eigenvector)

end ideal_sheaf_smooth_resolution
