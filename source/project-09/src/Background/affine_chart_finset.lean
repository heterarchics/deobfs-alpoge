import Mathlib
import Background.affine_space_evaluation
import Background.constant_rank_morphism
import Background.ideal_sheaf_localization_4
import Background.etale_presheaf_compat
import Background.affine_scheme_ideal_maps
import Background.ideal_sheaf_pullback
import Background.affine_space_smoothness

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def fin_inl_finset (c d : ℕ) : Finset (Fin (c + d)) :=
  (Finset.univ : Finset (Fin c)).image (Fin.castAdd d)

theorem fin_inl_finset_unfold (c d : ℕ) :
    fin_inl_finset c d = (Finset.univ : Finset (Fin c)).image (Fin.castAdd d) := rfl

theorem fin_inl_finset_card (c d : ℕ) : (fin_inl_finset c d).card = c := by
  have hinj : Function.Injective (Fin.castAdd d : Fin c → Fin (c + d)) := by
    intro a b hab
    have boolean_component_weight : ((Fin.castAdd d a : Fin (c + d)) : ℕ) = ((Fin.castAdd d b : Fin (c + d)) : ℕ) :=
      congrArg (fun z : Fin (c + d) => (z : ℕ)) hab
    exact Fin.ext boolean_component_weight
  rw [fin_inl_finset_unfold, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin]

private theorem open_subset_membership {X' : Scheme.{u}} (U : X'.Opens)
    (V : U.toScheme.Opens) (y : X') (hy : y ∈ U) (h : (⟨y, hy⟩ : ↥U) ∈ V) :
    y ∈ U.ι ''ᵁ V := by
  exact ⟨⟨y, hy⟩, h, rfl⟩

private theorem range_composition_inclusion {X' : Scheme.{u}} (U : X'.Opens) (V : U.toScheme.Opens) :
    Set.range ((V.ι ≫ U.ι).base) = (↑(U.ι ''ᵁ V) : Set ↥X') := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, w.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

private def affine_space_top_open_chart (k : Type u) [Field k] (c : ℕ) :
    tale_chart_data (affine_space_structure_morphism k c) (⊤ : (affine_space_scheme k c).Opens) c where
  map := (⊤ : (affine_space_scheme k c).Opens).ι
  tale_chart_commute := rfl
  etale_map := inferInstance

private theorem affine_space_top_open_chart_map (k : Type u) [Field k] (c : ℕ) :
    (affine_space_top_open_chart k c).map = (⊤ : (affine_space_scheme k c).Opens).ι := rfl

private theorem affine_space_top_open_chart_section (k : Type u) [Field k] (c : ℕ) :
    ideal_sheaf_data_restrict (coordinate_ideal_sheaf_data k c (Finset.univ : Finset (Fin c)))
      (⊤ : (affine_space_scheme k c).Opens) = (affine_space_top_open_chart k c).pullback_ideal Finset.univ := by
  rw [ideal_sheaf_data_restrict_eq_comap, tale_chart_data.pullback_ideal_eq, affine_space_top_open_chart_map]

theorem ideal_sheaf_data_factorization {X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (U : X'.Opens) (V : U.toScheme.Opens) (n : ℕ)
    (ch : tale_chart_data (U.ι ≫ p) V n) (D : X'.IdealSheafData) (S : Finset (Fin n))
    (h : ideal_sheaf_data_restrict (ideal_sheaf_data_restrict D U) V = ch.pullback_ideal S) :
    ∃ ch' : tale_chart_data p (U.ι ''ᵁ V) n, ideal_sheaf_data_restrict D (U.ι ''ᵁ V) = ch'.pullback_ideal S := by
  have hr : Set.range ((U.ι ''ᵁ V).ι).base = Set.range ((V.ι ≫ U.ι).base) := by
    rw [Scheme.Opens.range_ι, ← range_composition_inclusion]
  let φ : (U.ι ''ᵁ V).toScheme ≅ V.toScheme :=
    AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq ((U.ι ''ᵁ V).ι) (V.ι ≫ U.ι) hr
  have hfac : φ.hom ≫ (V.ι ≫ U.ι) = (U.ι ''ᵁ V).ι :=
    AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr
  have hcs : (φ.hom ≫ ch.map) ≫ affine_space_structure_morphism k n = (U.ι ''ᵁ V).ι ≫ p := by
    calc (φ.hom ≫ ch.map) ≫ affine_space_structure_morphism k n
        = φ.hom ≫ (ch.map ≫ affine_space_structure_morphism k n) := Category.assoc _ _ _
      _ = φ.hom ≫ (V.ι ≫ (U.ι ≫ p)) := by rw [ch.tale_chart_commute]
      _ = (φ.hom ≫ (V.ι ≫ U.ι)) ≫ p := by simp only [Category.assoc]
      _ = (U.ι ''ᵁ V).ι ≫ p := by rw [hfac]
  have : AlgebraicGeometry.Etale ch.map := ch.etale_map
  have v_le_bound_expr : (D.comap U.ι).comap V.ι = (coordinate_ideal_sheaf_data k n S).comap ch.map := by
    rw [← ideal_sheaf_data_restrict_eq_comap, ← ideal_sheaf_data_restrict_eq_comap, h, tale_chart_data.pullback_ideal_eq]
  refine ⟨⟨φ.hom ≫ ch.map, hcs, inferInstance⟩, ?_⟩
  rw [ideal_sheaf_data_restrict_eq_comap, tale_chart_data.pullback_ideal_eq]
  calc D.comap (U.ι ''ᵁ V).ι
      = ((D.comap U.ι).comap V.ι).comap φ.hom := by
        rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    _ = ((coordinate_ideal_sheaf_data k n S).comap ch.map).comap φ.hom := by rw [v_le_bound_expr]
    _ = (coordinate_ideal_sheaf_data k n S).comap (φ.hom ≫ ch.map) := by
        rw [Scheme.IdealSheafData.comap_comp]

theorem local_smooth_chart_kernel_factorization
    {X X' : Scheme.{u}} {k : Type u} [Field k] (p : X' ⟶ Spec (CommRingCat.of k))
    (τ : X ⟶ X') (c : ℕ) (U : X'.Opens) (q : U.toScheme ⟶ affine_space_scheme k c)
    [AlgebraicGeometry.Smooth q] (hq : q ≫ affine_space_structure_morphism k c = U.ι ≫ p)
    (existence_of_differentiable_determinant_function : ideal_sheaf_data_restrict τ.ker U =
      (coordinate_ideal_sheaf_data k c (Finset.univ : Finset (Fin c))).comap q)
    (x : X) (hx : τ.base x ∈ U) :
    ∃ (V : U.toScheme.Opens) (_ : IsAffineOpen V) (_ : (⟨τ.base x, hx⟩ : ↥U) ∈ V) (d : ℕ)
      (ch : tale_chart_data (U.ι ≫ p) V (c + d)),
      ideal_sheaf_data_restrict (ideal_sheaf_data_restrict τ.ker U) V = ch.pullback_ideal (fin_inl_finset c d) := by
  have : AlgebraicGeometry.Smooth (affine_space_structure_morphism k c) := affine_space_smoothness ..
  obtain ⟨V, hVU, d, ch, h_affine_open_4, hyV, hypothesis_name⟩ :=
    smooth_local_chart_coordinate_compatibility (affine_space_structure_morphism k c) q (affine_space_top_open_chart k c)
      (⟨τ.base x, hx⟩ : ↥U) (by trivial)
  have ideal_sheaf_data_9 : (coordinate_ideal_sheaf_data k c (Finset.univ : Finset (Fin c))).ideal
      ⟨⊤, isAffineOpen_top (affine_space_scheme k c)⟩
      = Ideal.span ((affine_space_top_open_chart k c).mv_polynomial_var_image ''
          ((Finset.univ : Finset (Fin c)) : Set (Fin c))) :=
    tale_chart_data.ideal_sheaf_data_span (affine_space_top_open_chart k c) (isAffineOpen_top (affine_space_scheme k c))
      (coordinate_ideal_sheaf_data k c (Finset.univ : Finset (Fin c))) Finset.univ
      (affine_space_top_open_chart_section k c)
  have ideal_comap_mem : (ideal_sheaf_data_restrict τ.ker U).ideal ⟨V, h_affine_open_4⟩
      = Ideal.span (ch.mv_polynomial_var_image ''
          ((fin_inl_finset c d : Finset (Fin (c + d))) : Set (Fin (c + d)))) := by
    rw [existence_of_differentiable_determinant_function,
      Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict
        (coordinate_ideal_sheaf_data k c (Finset.univ : Finset (Fin c))) q
        ⟨⊤, isAffineOpen_top (affine_space_scheme k c)⟩ ⟨V, h_affine_open_4⟩ hVU,
      ideal_sheaf_data_9, Ideal.map_span]
    congr 1
    rw [Set.image_image, fin_inl_finset_unfold, Finset.coe_image, Set.image_image]
    exact Set.image_congr (fun j _ => (hypothesis_name j).symm)
  have hcs : ch.map ≫ affine_space_structure_morphism k (c + d) = V.ι ≫ (U.ι ≫ p) := by
    rw [ch.tale_chart_commute, hq]
  refine ⟨V, h_affine_open_4, hyV, d, ⟨ch.map, hcs, ch.etale_map⟩, ?_⟩
  exact ideal_sheaf_data_from_span h_affine_open_4 _ _ (fin_inl_finset c d) ideal_comap_mem

theorem pointwise_smooth_chart_implies_global_codimension {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (τ : X ⟶ X') (c : ℕ)
    (h : ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (q : U.toScheme ⟶ affine_space_scheme k c),
      AlgebraicGeometry.Smooth q ∧ q ≫ affine_space_structure_morphism k c = U.ι ≫ p ∧
        ideal_sheaf_data_restrict τ.ker U =
          (coordinate_ideal_sheaf_data k c (Finset.univ : Finset (Fin c))).comap q) :
    constant_rank_condition p τ c := by
  intro x
  obtain ⟨U, hxU, q, h_diff_det_3, hqc, existence_of_differentiable_determinant_function⟩ := h x
  have := h_diff_det_3
  obtain ⟨V, h_affine_open_4, hxV, d, ch, hch⟩ :=
    local_smooth_chart_kernel_factorization p τ c U q hqc existence_of_differentiable_determinant_function x hxU
  obtain ⟨ch', h_second_component_5⟩ :=
    ideal_sheaf_data_factorization p U V (c + d) ch τ.ker (fin_inl_finset c d) hch
  exact ⟨U.ι ''ᵁ V, open_subset_membership U V (τ.base x) hxU hxV, c + d, ch',
    fin_inl_finset c d, fin_inl_finset_card c d, h_second_component_5⟩

end ideal_sheaf_smooth_resolution

end
