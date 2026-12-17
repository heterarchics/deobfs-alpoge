import Mathlib
import Background.scheme_ideal_sheaf_2
import Background.blowup_factorization
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support_2
import Background.ideal_sheaf_comap_support
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem comap_eq_ker_of_mono {U V : Scheme.{u}} (j : U ⟶ V) [Mono j]
    (I : V.IdealSheafData) (lam : I.subscheme ⟶ U) (is_homogeneous_2 : lam ≫ j = I.subschemeι) :
    I.comap j = Scheme.Hom.ker lam := by
  have hc : I.comap j = Scheme.Hom.ker (Limits.pullback.fst j I.subschemeι) := rfl
  have hcomm : lam ≫ j = 𝟙 I.subscheme ≫ I.subschemeι := by rw [is_homogeneous_2, Category.id_comp]
  obtain ⟨e, h_e_exists_4, h_morphism_5⟩ : ∃ e : I.subscheme ⟶ Limits.pullback j I.subschemeι,
      e ≫ Limits.pullback.fst j I.subschemeι = lam ∧
        e ≫ Limits.pullback.snd j I.subschemeι = 𝟙 I.subscheme :=
    ⟨Limits.pullback.lift lam (𝟙 I.subscheme) hcomm, Limits.pullback.lift_fst _ _ _,
      Limits.pullback.lift_snd _ _ _⟩
  have h_snd_comp : Limits.pullback.snd j I.subschemeι ≫ lam
      = Limits.pullback.fst j I.subschemeι := by
    rw [← cancel_mono j, Category.assoc, is_homogeneous_2, ← Limits.pullback.condition]
  have : IsIso e := by
    refine ⟨Limits.pullback.snd j I.subschemeι, h_morphism_5, ?_⟩
    refine Limits.pullback.hom_ext ?_ ?_
    · rw [Category.assoc, h_e_exists_4, h_snd_comp, Category.id_comp]
    · rw [Category.assoc, h_morphism_5, Category.comp_id, Category.id_comp]
  rw [hc]
  exact (ker_eq_of_iso_factor lam (Limits.pullback.fst j I.subschemeι) e h_e_exists_4).symm

theorem map_eq_ker_compose {U V : Scheme.{u}} (j : U ⟶ V) (K : U.IdealSheafData) :
    K.map j = Scheme.Hom.ker (K.subschemeι ≫ j) := by
  rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]

theorem comap_map_ker_eq_of_closed_immersion {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) (K : U.IdealSheafData)
    (hK : K = L.comap j) :
    Scheme.Hom.ker (K.subschemeι ≫ j) = L := by
  have hle : Scheme.Hom.ker j ≤ Scheme.Hom.ker L.subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact hL
  have hfac : IsClosedImmersion.lift j L.subschemeι hle ≫ j = L.subschemeι := by
    rw [IsClosedImmersion.lift_fac]
  have hcomap : L.comap j = Scheme.Hom.ker (IsClosedImmersion.lift j L.subschemeι hle) :=
    comap_eq_ker_of_mono j L (IsClosedImmersion.lift j L.subschemeι hle) hfac
  rw [hK, hcomap, Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
    ← Scheme.Hom.ker_comp, hfac, Scheme.IdealSheafData.ker_subschemeι]

theorem comap_map_eq_of_closed_immersion {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) :
    (L.comap j).map j = L := by
  rw [map_eq_ker_compose j (L.comap j),
    comap_map_ker_eq_of_closed_immersion j L hL (L.comap j) rfl]

theorem comap_map_eq_of_closed_immersion_variant {U V : Scheme.{u}} (j : U ⟶ V) [IsClosedImmersion j]
    (L : V.IdealSheafData) (hL : Scheme.Hom.ker j ≤ L) (K : U.IdealSheafData)
    (hK : K = L.comap j) : K.map j = L := by
  rw [map_eq_ker_compose j K, comap_map_ker_eq_of_closed_immersion j L hL K hK]

theorem fiber_ideal_eq_ker_comap {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) :
    ideal_sheaf_data_ker_of_morphism π Z D =
      Scheme.Hom.ker
        (((D.comap π).comap (Scheme.Opens.ι (complement_support_open π Z))).subschemeι ≫
          Scheme.Opens.ι (complement_support_open π Z)) := by
  rw [ideal_sheaf_data_ker_of_morphism_eq, ideal_sheaf_data_complement_support_morphism_eq, ideal_sheaf_data_complement_support_eq,
    ← complement_support_open_unfold]
  exact kernel_preimage_compose_eq (D.comap π) (complement_support_open π Z)

theorem fiber_ideal_open_map_compat {A A' A₁ a_one : Scheme.{u}} (j : A ⟶ A') [IsClosedImmersion j]
    (Z : A.IdealSheafData) (π : A₁ ⟶ A) (π' : a_one ⟶ A') (j₁ : A₁ ⟶ a_one)
    (hsq : j₁ ≫ π' = π ≫ j) :
    (Opens.map j₁.base).obj (complement_support_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) =
      complement_support_open π Z := by
  have key : ((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').comap j₁ = Z.comap π := by
    rw [← Scheme.IdealSheafData.comap_comp, hsq, Scheme.IdealSheafData.comap_comp,
      ← map_eq_ker_compose, ideal_sheaf_data_map_comap_eq]
  have h2 : ((Z.comap π).support : Set A₁)
      = ⇑j₁.base ⁻¹'
        ((((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').support : Set a_one)) := by
    rw [← key, Scheme.IdealSheafData.support_comap
      ((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π') j₁]
    rfl
  apply TopologicalSpace.Opens.ext
  have h1 : (((Opens.map j₁.base).obj
        (complement_support_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j)))) : Set A₁)
      = ⇑j₁.base ⁻¹' (((Scheme.Hom.ker (Z.subschemeι ≫ j)).comap π').support : Set a_one)ᶜ := rfl
  rw [h1, complement_support_open_as_set, h2, Set.preimage_compl]

private theorem fiber_ideal_map_localized {A A' A₁ a_one : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j]
    (D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : a_one ⟶ A') (j₁ : A₁ ⟶ a_one) [IsClosedImmersion j₁]
    (hsq : j₁ ≫ π' = π ≫ j) (V' : a_one.Opens) [IsClosedImmersion (j₁ ∣_ V')]
    (h_ker_le_2 : Scheme.Hom.ker (j₁ ∣_ V') ≤
      ((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι) :
    (Scheme.Hom.ker (((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ⁻¹ᵁ V').ι)).map j₁
      = Scheme.Hom.ker
          ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).subschemeι ≫ V'.ι) := by
  have hm : (j₁ ∣_ V') ≫ V'.ι ≫ π' = (j₁ ⁻¹ᵁ V').ι ≫ π ≫ j := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, hsq]
  have h_statement_2 :
      ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).comap (j₁ ∣_ V'))
        = (D.comap π).comap (j₁ ⁻¹ᵁ V').ι := by
    calc ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).comap (j₁ ∣_ V'))
        = (Scheme.Hom.ker (D.subschemeι ≫ j)).comap ((j₁ ∣_ V') ≫ V'.ι ≫ π') := by
          rw [Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j))
              (j₁ ∣_ V') (V'.ι ≫ π'),
            Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j)) V'.ι π']
      _ = (Scheme.Hom.ker (D.subschemeι ≫ j)).comap ((j₁ ⁻¹ᵁ V').ι ≫ π ≫ j) := by rw [hm]
      _ = (D.comap π).comap (j₁ ⁻¹ᵁ V').ι := by
          rw [Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j))
              (j₁ ⁻¹ᵁ V').ι (π ≫ j),
            Scheme.IdealSheafData.comap_comp (Scheme.Hom.ker (D.subschemeι ≫ j)) π j,
            ← map_eq_ker_compose j D, ideal_sheaf_data_map_comap_eq j D]
  have centralizer_adjoin_approx : ((((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ⁻¹ᵁ V').ι) ≫ j₁)
      = ((((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ∣_ V')) ≫ V'.ι) := by
    simp only [Category.assoc, morphismRestrict_ι]
  rw [← Scheme.Hom.ker_comp, centralizer_adjoin_approx,
    Scheme.Hom.ker_comp (((D.comap π).comap (j₁ ⁻¹ᵁ V').ι).subschemeι ≫ (j₁ ∣_ V')) V'.ι,
    comap_map_ker_eq_of_closed_immersion (j₁ ∣_ V')
      (((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι) h_ker_le_2
      ((D.comap π).comap (j₁ ⁻¹ᵁ V').ι) h_statement_2.symm,
    Scheme.Hom.ker_comp
      ((((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap V'.ι).subschemeι) V'.ι,
    Scheme.IdealSheafData.ker_subschemeι]

theorem fiber_ideal_ker_compat {A A' A₁ a_one : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j] (Z D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : a_one ⟶ A') (j₁ : A₁ ⟶ a_one)
    [IsClosedImmersion j₁] [IsNoetherian A₁] [IsNoetherian a_one]
    (hsq : j₁ ≫ π' = π ≫ j)
    (existence_of_differentiable_determinant_function : Scheme.Hom.ker j₁ =
      ideal_sheaf_data_ker_of_morphism π' (Scheme.Hom.ker (Z.subschemeι ≫ j)) (Scheme.Hom.ker j)) :
    Scheme.Hom.ker ((ideal_sheaf_data_ker_of_morphism π Z D).subschemeι ≫ j₁) =
      ideal_sheaf_data_ker_of_morphism π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
        (Scheme.Hom.ker (D.subschemeι ≫ j)) := by
  have : IsClosedImmersion
      (j₁ ∣_ complement_support_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) := inferInstance
  have h_obtain_mid : Scheme.Hom.ker j ≤ Scheme.Hom.ker (D.subschemeι ≫ j) := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      ← Scheme.IdealSheafData.map_bot j]
    exact Scheme.IdealSheafData.map_mono j bot_le
  have h_decomposition_3 : j₁ ⁻¹ᵁ complement_support_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
      = complement_support_open π Z := fiber_ideal_open_map_compat j Z π π' j₁ hsq
  have h_ker_le_2 : Scheme.Hom.ker (j₁ ∣_ complement_support_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j)))
      ≤ ((Scheme.Hom.ker (D.subschemeι ≫ j)).comap π').comap
          (complement_support_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j))).ι := by
    rw [← hom_ker_comap_eq_restriction_ker j₁
        (complement_support_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j))), existence_of_differentiable_determinant_function,
      comap_agree_on_complement_support π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
        (Scheme.Hom.ker j)]
    exact Scheme.IdealSheafData.comap_mono
      (complement_support_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j))).ι
      (Scheme.IdealSheafData.comap_mono π' h_obtain_mid)
  have h_t_eq_3 : Scheme.Hom.ker ((ideal_sheaf_data_ker_of_morphism π Z D).subschemeι ≫ j₁)
      = (ideal_sheaf_data_ker_of_morphism π Z D).map j₁ := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι]
  rw [h_t_eq_3, fiber_ideal_eq_ker_comap π Z D, ← h_decomposition_3,
    fiber_ideal_map_localized j D π π' j₁ hsq
      (complement_support_open π' (Scheme.Hom.ker (Z.subschemeι ≫ j))) h_ker_le_2]
  exact (fiber_ideal_eq_ker_comap π' (Scheme.Hom.ker (Z.subschemeι ≫ j))
    (Scheme.Hom.ker (D.subschemeι ≫ j))).symm

theorem fiber_ideal_map_compat {A A' A₁ a_one : Scheme.{u}} (j : A ⟶ A')
    [IsClosedImmersion j] (Z D : A.IdealSheafData) (π : A₁ ⟶ A) (π' : a_one ⟶ A') (j₁ : A₁ ⟶ a_one)
    [IsClosedImmersion j₁] [IsNoetherian A₁] [IsNoetherian a_one]
    (hsq : j₁ ≫ π' = π ≫ j)
    (existence_of_differentiable_determinant_function : Scheme.Hom.ker j₁ = ideal_sheaf_data_ker_of_morphism π' (Z.map j) (Scheme.Hom.ker j)) :
    (ideal_sheaf_data_ker_of_morphism π Z D).map j₁ = ideal_sheaf_data_ker_of_morphism π' (Z.map j) (D.map j) := by
  have morphism_evaluation_at_points : Z.map j = Scheme.Hom.ker (Z.subschemeι ≫ j) := map_eq_ker_compose j Z
  have hD : D.map j = Scheme.Hom.ker (D.subschemeι ≫ j) := map_eq_ker_compose j D
  have hT : (ideal_sheaf_data_ker_of_morphism π Z D).map j₁
      = Scheme.Hom.ker ((ideal_sheaf_data_ker_of_morphism π Z D).subschemeι ≫ j₁) :=
    map_eq_ker_compose j₁ (ideal_sheaf_data_ker_of_morphism π Z D)
  rw [hT, hD, morphism_evaluation_at_points]
  exact fiber_ideal_ker_compat j Z D π π' j₁ hsq (by rw [existence_of_differentiable_determinant_function, morphism_evaluation_at_points])

end ideal_sheaf_smooth_resolution
