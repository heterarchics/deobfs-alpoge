import Mathlib
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.stalk_ideal_transform
import Background.ideal_sheaf_jacobian_2
import Background.ideal_sheaf_pullback

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

private theorem enat_nat_trichotomy (a : ℕ∞) (r : ℕ) :
    a ≤ (r : ℕ∞) ∨ ((r + 1 : ℕ) : ℕ∞) ≤ a := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact Or.inr le_top
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 ha
    rcases Nat.lt_or_ge r m with hm | hm
    · exact Or.inr (by exact_mod_cast hm)
    · exact Or.inl (by exact_mod_cast hm)

private theorem germ_appLE_stalkMap_commute {X Y : Scheme.{u}} (h : Y ⟶ X) (U : X.Opens) (V : Y.Opens)
    (e : V ≤ h ⁻¹ᵁ U) (y : Y) (hy : y ∈ V) :
    (Y.presheaf.germ V y hy).hom.comp (h.appLE U V e).hom
      = (h.stalkMap y).hom.comp (X.presheaf.germ U (h.base y) (e hy)).hom := by
  have key : h.appLE U V e ≫ Y.presheaf.germ V y hy
      = X.presheaf.germ U (h.base y) (e hy) ≫ h.stalkMap y := by
    simp only [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
    exact (Scheme.Hom.germ_stalkMap ..).symm
  simpa only [CommRingCat.hom_comp] using congrArg CommRingCat.Hom.hom key

theorem ideal_sheaf_comap_stalk_eq {X Y : Scheme.{u}} (h : Y ⟶ X) (I : X.IdealSheafData) (y : Y) :
    stalk_ideal (I.comap h) y =
      Ideal.map (h.stalkMap y).hom (stalk_ideal I (h.base y)) := by
  obtain ⟨U, hU, hxU, -⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
      (show h.base y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨V, hV, hyV, e⟩ :=
    AlgebraicGeometry.exists_isAffineOpen_mem_and_subset (show y ∈ h ⁻¹ᵁ U from hxU)
  have hcomp : (Y.presheaf.germ V y hyV).hom.comp (h.appLE U V e).hom
      = (h.stalkMap y).hom.comp (X.presheaf.germ U (h.base y) hxU).hom :=
    germ_appLE_stalkMap_commute h U V e y hyV
  rw [stalk_ideal_eq_germ_image (I.comap h) y ⟨V, hV⟩ hyV,
    stalk_ideal_eq_germ_image I (h.base y) ⟨U, hU⟩ hxU,
    Scheme.IdealSheafData.comap_ideal_eq_ideal_map_restrict I h ⟨U, hU⟩ ⟨V, hV⟩ e,
    Ideal.map_map, Ideal.map_map]
  exact congrArg (fun φ => Ideal.map φ (I.ideal ⟨U, hU⟩)) hcomp

theorem comap_ideal_sheaf_stalk_le {X Y : Scheme.{u}} (h : Y ⟶ X) (I : X.IdealSheafData) (y : Y) :
    ideal_sheaf_order I (h.base y) ≤ ideal_sheaf_order (I.comap h) y := by
  refine ENat.forall_natCast_le_iff_le.mp fun n hn => ?_
  rw [le_ideal_sheaf_order_iff_pow_le_stalk] at hn ⊢
  rw [ideal_sheaf_comap_stalk_eq]
  have hmono : Ideal.map (h.stalkMap y).hom (stalk_ideal I (h.base y))
      ≤ Ideal.map (h.stalkMap y).hom
        (IsLocalRing.maximalIdeal (X.presheaf.stalk (h.base y)) ^ n) := Ideal.map_mono hn
  exact le_trans hmono
    (le_trans (Ideal.map_pow ..).le
      (Ideal.pow_right_mono (IsLocalRing.map_maximalIdeal_le ..) n))

private theorem comap_ideal_sheaf_order_ge_one_implies_base {X Y : Scheme.{u}} (h : Y ⟶ X) (J : X.IdealSheafData)
    (y : Y) (hy : (1 : ℕ∞) ≤ ideal_sheaf_order (J.comap h) y) : (1 : ℕ∞) ≤ ideal_sheaf_order J (h.base y) := by
  have h1 : ((1 : ℕ) : ℕ∞) ≤ ideal_sheaf_order (J.comap h) y := by exact_mod_cast hy
  suffices hs : ((1 : ℕ) : ℕ∞) ≤ ideal_sheaf_order J (h.base y) by exact_mod_cast hs
  rw [le_ideal_sheaf_order_iff_pow_le_stalk] at h1 ⊢
  rw [ideal_sheaf_comap_stalk_eq, pow_one] at h1
  rw [pow_one]
  simpa only [IsLocalRing.maximalIdeal_comap] using
    Ideal.le_comap_map.trans (Ideal.comap_mono h1)

theorem smooth_comap_ideal_sheaf_stalk_eq (k : Type u) [Field k] [CharZero k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (I : X.IdealSheafData) (y : Y) :
    ideal_sheaf_order (I.comap h) y = ideal_sheaf_order I (h.base y) := by
  have : LocallyOfFiniteType p := inferInstance
  have : LocallyOfFiniteType (h ≫ p) := inferInstance
  refine le_antisymm ?_ (comap_ideal_sheaf_stalk_le h I y)
  rcases eq_or_ne (ideal_sheaf_order I (h.base y)) ⊤ with hI | hI
  · rw [hI]; exact le_top
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.1 hI
  rw [← hr]
  rcases enat_nat_trichotomy (ideal_sheaf_order (I.comap h) y) r with hle | hlt
  · exact hle
  exfalso
  have h1 : ((1 : ℕ) : ℕ∞) ≤ ideal_sheaf_order (iterated_integral_closure k (h ≫ p) r (I.comap h)) y :=
    order_bound_under_iterated_ideal_transform k (h ≫ p) (I.comap h) y 1 r (by
      rw [Nat.add_comm]; exact hlt)
  rw [smooth_rank_stratification_comap k p h r I] at h1
  have h2 : (1 : ℕ∞) ≤ ideal_sheaf_order ((iterated_integral_closure k p r I).comap h) y := by exact_mod_cast h1
  have h3 := comap_ideal_sheaf_order_ge_one_implies_base h (iterated_integral_closure k p r I) y h2
  have h4 : ideal_sheaf_order (iterated_integral_closure k p r I) (h.base y) = ((r - r : ℕ) : ℕ∞) :=
    jet_order_decreases_under_truncation k p I (h.base y) hr.symm (le_refl r)
  rw [h4, Nat.sub_self] at h3
  simp at h3

theorem smooth_comap_ideal_sheaf_sing_locus_pullback (k : Type u) [Field k] [CharZero k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] (I : X.IdealSheafData) (m : ℕ) :
    ideal_sheaf_vanishing_set (I.comap h) m = ⇑h.base ⁻¹' ideal_sheaf_vanishing_set I m := by
  ext y
  simp only [Set.mem_preimage, ideal_sheaf_vanishing_set_mem, smooth_comap_ideal_sheaf_stalk_eq k p h I y]

end ideal_sheaf_smooth_resolution
