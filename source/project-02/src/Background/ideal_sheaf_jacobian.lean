import Mathlib
import Background.affine_space_evaluation
import Background.kahler_differential_basis
import Background.ideal_sheaf_localization_4
import Background.differential_ideal_closure
import Background.scheme_structure_morphism
import Background.ideal_sheaf_localization_3
import Background.stalk_ideal_germ
import Background.stalk_ideal_transform
import Background.ideal_sheaf_power_iteration
import Background.kaehler_differential_scheme
import Background.ideal_sheaf_lcm_bound
import Background.weighted_sum_ideal_sheaf

universe u

open AlgebraicGeometry CategoryTheory

namespace ideal_sheaf_smooth_resolution

private theorem ideal_sheaf_data_list_prod_ideal {X : Scheme.{u}} (g : ℕ → X.IdealSheafData) (l : List ℕ)
    (U : X.affineOpens) :
    ((l.map g).prod).ideal U = (l.map (fun j => (g j).ideal U)).prod := by
  induction l with
  | nil =>
      simp only [List.map_nil, List.prod_nil, Scheme.IdealSheafData.one_eq_top,
        Scheme.IdealSheafData.ideal_top]
      exact Ideal.one_eq_top.symm
  | cons a t ih =>
      have hmul : ((g a) * (t.map g).prod).ideal U
          = (g a).ideal U * ((t.map g).prod).ideal U := by
        simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, hmul, ih]

private theorem ideal_map_finite_prod {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    (g : ℕ → Ideal R) (n : ℕ) :
    Ideal.map φ (∏ j ∈ Finset.range n, g j) = ∏ j ∈ Finset.range n, Ideal.map φ (g j) :=
  map_prod (Ideal.mapHom φ) g (Finset.range n)

private theorem ideal_map_commutes_with_ideal_power_product (k : Type u) [CommRing k] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (φ : R →+* S) (J : Ideal R) (m : ℕ)
    (c : ℕ → ℕ)
    (h : ∀ j : ℕ, Ideal.map φ (jacobic_iterate k j J) = jacobic_iterate k j (Ideal.map φ J)) :
    Ideal.map φ (ideal_power_product k J m c) = ideal_power_product k (Ideal.map φ J) m c := by
  rw [ideal_power_product_unfold, ideal_power_product_unfold, ideal_map_finite_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Ideal.map_pow, h j]

private theorem ideal_map_commutes_with_ideal_sup_weighted_product (k : Type u) [CommRing k] {R S : Type u}
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (φ : R →+* S) (J : Ideal R) (m s : ℕ)
    (h : ∀ j : ℕ, Ideal.map φ (jacobic_iterate k j J) = jacobic_iterate k j (Ideal.map φ J)) :
    Ideal.map φ (ideal_sup_weighted_product k J m s) = ideal_sup_weighted_product k (Ideal.map φ J) m s := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap]
    refine (ordinary_power_le_iff k J m s _).mpr ?_
    intro c hc
    rw [← Ideal.map_le_iff_le_comap, ideal_map_commutes_with_ideal_power_product k φ J m c h]
    exact indexed_ideal_le_ordinary_power k (Ideal.map φ J) m s c hc
  · refine (ordinary_power_le_iff k (Ideal.map φ J) m s _).mpr ?_
    intro c hc
    rw [← ideal_map_commutes_with_ideal_power_product k φ J m c h]
    exact Ideal.map_mono (indexed_ideal_le_ordinary_power k J m s c hc)

private theorem power_of_jacobian_iterate_le_sup_weighted_product (k : Type u) [CommRing k] {S : Type u}
    [CommRing S] [Algebra k S] (J : Ideal S) (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    (jacobic_iterate k (m - 1) J) ^ t ≤ ideal_sup_weighted_product k J m t := by
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have h1 : m - (m - 1) = 1 := by omega
  have hmono : ideal_power_product k J m (fun j => if j = m - 1 then t else 0)
      = (jacobic_iterate k (m - 1) J) ^ t := by
    rw [ideal_power_product_unfold]
    refine (Finset.prod_eq_single (m - 1) (fun b _ hb => by simp [hb])
      (fun h => absurd hmem h)).trans ?_
    simp
  have hw : weighted_sum_ideal_sheaf_smooth_resolution m (fun j => if j = m - 1 then t else 0) = t := by
    rw [weighted_sum_unfold]
    refine (Finset.sum_eq_single (m - 1) (fun b _ hb => by simp [hb])
      (fun h => absurd hmem h)).trans ?_
    simp [h1]
  rw [← hmono]
  exact indexed_ideal_le_ordinary_power k J m t _ (le_of_eq hw.symm)

private theorem ideal_sheaf_data_prod_equals_ideal_power_product (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (c : ℕ → ℕ) (U : X.affineOpens) :
    (((List.range m).map (fun j => iterated_integral_closure k p j I ^ (c j))).prod).ideal U =
      @ideal_power_product k _ _ _ (structure_morphism_algebra k p U.1) (I.ideal U) m c := by
  have house_pow_le_pow_house : ∀ (J : X.IdealSheafData) (n : ℕ), (J ^ n).ideal U = (J.ideal U) ^ n := by
    intro J n
    exact congrFun (show (J ^ n).ideal = J.ideal ^ n by
      rw [Scheme.IdealSheafData.ideal_pow]) U
  have key : ((List.range m).map
        (fun j =>
          (@jacobic_iterate k _ Γ(X, U.1) _ (structure_morphism_algebra k p U.1) j (I.ideal U)) ^ c j)).prod
      = @ideal_power_product k _ Γ(X, U.1) _ (structure_morphism_algebra k p U.1) (I.ideal U) m c :=
    list_prod_eq_finset_prod _ m
  simp only [ideal_sheaf_data_list_prod_ideal, house_pow_le_pow_house, iterated_integral_closure_ideal_apply]
  exact key

private theorem ideal_sheaf_data_localization_compat_sup_weighted_product (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    ∀ (U : X.affineOpens) (f : Γ(X, U.1)),
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@ideal_sup_weighted_product k _ _ _ (structure_morphism_algebra k p U.1) (I.ideal U) m s) =
        @ideal_sup_weighted_product k _ _ _ (structure_morphism_algebra k p (X.affineBasicOpen f).1)
          (I.ideal (X.affineBasicOpen f)) m s := by
  intro U f
  let algebraicity_via_dual_derivations : Algebra k Γ(X, U.1) := structure_morphism_algebra k p U.1
  let alg_morphism_5 : Algebra k Γ(X, X.basicOpen f) := structure_morphism_algebra k p (X.basicOpen f)
  have hI : Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U) =
      I.ideal (X.affineBasicOpen f) := I.map_ideal_basicOpen U f
  have hd : ∀ j : ℕ,
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom
          (@jacobic_iterate k _ Γ(X, U.1) _ algebraicity_via_dual_derivations j (I.ideal U)) =
        @jacobic_iterate k _ Γ(X, X.basicOpen f) _ alg_morphism_5 j
          (Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U)) := by
    intro j
    have h1 := (iterated_integral_closure k p j I).map_ideal_basicOpen U f
    rw [iterated_integral_closure_ideal_apply, iterated_integral_closure_ideal_apply] at h1
    exact h1.trans (congrArg (@jacobic_iterate k _ Γ(X, X.basicOpen f) _ alg_morphism_5 j) hI.symm)
  have h2 := @ideal_map_commutes_with_ideal_sup_weighted_product k _ Γ(X, U.1) Γ(X, X.basicOpen f) _ _ algebraicity_via_dual_derivations alg_morphism_5
    (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom (I.ideal U) m s hd
  exact h2.trans (congrArg (fun J : Ideal Γ(X, X.basicOpen f) =>
    @ideal_sup_weighted_product k _ Γ(X, X.basicOpen f) _ alg_morphism_5 J m s) hI)

private noncomputable def ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_3 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    X.IdealSheafData where
  ideal U := @ideal_sup_weighted_product k _ _ _ (structure_morphism_algebra k p U.1) (I.ideal U) m s
  map_ideal_basicOpen := ideal_sheaf_data_localization_compat_sup_weighted_product k p I m s

@[simp] theorem ideal_sheaf_power_supremum_ideal_eval (k : Type u) [CommRing k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData)
    (m s : ℕ) (U : X.affineOpens) :
    (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s).ideal U =
      @ideal_sup_weighted_product k _ _ _ (structure_morphism_algebra k p U.1) (I.ideal U) m s := by
  refine le_antisymm ?_ ?_
  · have hle : ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s ≤ ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_3 k p I m s := by
      rw [mul_ideal_eq_sup_prod]
      refine iSup_le fun c => ?_
      have key : ∀ V : X.affineOpens,
          (((List.range m).map (fun j => iterated_integral_closure k p j I ^ (c.1 j))).prod).ideal V ≤
            (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_3 k p I m s).ideal V := by
        intro V
        rw [ideal_sheaf_data_prod_equals_ideal_power_product k p I m c.1 V]
        exact @indexed_ideal_le_ordinary_power k _ Γ(X, V.1) _ (structure_morphism_algebra k p V.1)
          (I.ideal V) m s c.1 c.2
      exact key
    exact hle U
  · refine (@ordinary_power_le_iff k _ Γ(X, U.1) _ (structure_morphism_algebra k p U.1)
      (I.ideal U) m s _).mpr ?_
    intro c hc
    rw [← ideal_sheaf_data_prod_equals_ideal_power_product k p I m c U]
    have hmono : ((List.range m).map (fun j => iterated_integral_closure k p j I ^ (c j))).prod ≤
        ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s := by
      rw [mul_ideal_eq_sup_prod]
      exact le_iSup (fun d : {d : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * d j} =>
        ((List.range m).map (fun j => iterated_integral_closure k p j I ^ (d.1 j))).prod) ⟨c, hc⟩
    exact hmono U

private theorem power_le_ideal_sheaf_data (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    (iterated_integral_closure k p (m - 1) I) ^ t ≤ ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m t := by
  have h : ∀ U : X.affineOpens,
      ((iterated_integral_closure k p (m - 1) I) ^ t).ideal U ≤ (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m t).ideal U := by
    intro U
    have house_pow_le_pow_house : ((iterated_integral_closure k p (m - 1) I) ^ t).ideal U
        = ((iterated_integral_closure k p (m - 1) I).ideal U) ^ t :=
      congrFun (show ((iterated_integral_closure k p (m - 1) I) ^ t).ideal
          = (iterated_integral_closure k p (m - 1) I).ideal ^ t by
        rw [Scheme.IdealSheafData.ideal_pow]) U
    rw [house_pow_le_pow_house, iterated_integral_closure_ideal_apply, ideal_sheaf_power_supremum_ideal_eval]
    exact @power_of_jacobian_iterate_le_sup_weighted_product k _ Γ(X, U.1) _ (structure_morphism_algebra k p U.1)
      (I.ideal U) m hm t
  exact h

private theorem ideal_sheaf_data_at_one (k : Type u) [CommRing k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) :
    ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m 1 = iterated_integral_closure k p (m - 1) I := by
  refine le_antisymm ?_ ?_
  · have h : ∀ U : X.affineOpens,
        (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m 1).ideal U ≤ (iterated_integral_closure k p (m - 1) I).ideal U := by
      intro U
      rw [ideal_sheaf_power_supremum_ideal_eval, iterated_integral_closure_ideal_apply]
      exact @w_ideal_le_shifted_ideal k _ Γ(X, U.1) _ (structure_morphism_algebra k p U.1) (I.ideal U) m hm
    exact h
  · have h := power_le_ideal_sheaf_data k p I m hm 1
    rwa [pow_one] at h

theorem main_theorem_44 : adjunction_identity_property.{u} := by
  intro k _ _ _ X p _ _ I m hm hmax s
  refine le_antisymm ?_ ?_
  · have h : ∀ U : X.affineOpens,
        (ideal_sheaf_integral_closure k p (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (s + 1))).ideal U ≤
          (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s).ideal U := by
      intro U
      rw [ideal_sheaf_integral_closure_ideal_apply, ideal_sheaf_power_supremum_ideal_eval, ideal_sheaf_power_supremum_ideal_eval]
      exact @integral_closure_ordinary_power_le k _ Γ(X, U.1) _ (structure_morphism_algebra k p U.1)
        (I.ideal U) m s
    exact h
  · rw [ideal_sheaf_le_iff_pointwise]
    intro x
    have add_order_eq_n : ideal_sheaf_order I x ≤ (m : ℕ∞) := hmax.invariant_preservation_second x
    rcases eq_or_lt_of_le add_order_eq_n with heq | hlt
    · obtain ⟨U, hU, hxU, n, c, j, unitary_inverse_product, -⟩ := exists_cover_element_with_germ_in_maximal_ideal k p I hm x heq
      have hypothesis_name : c.mv_polynomial_var_image j ∈ (iterate_ideal_sheaf_op k p I m).ideal ⟨U, hU⟩ :=
        (cover_element_bounded_iff_section_in_scaled_ideal k p I m hU c j).mp unitary_inverse_product
      rw [iterate_ideal_sheaf_op_on_affine_open] at hypothesis_name
      have hle : @ideal_sup_weighted_product k _ Γ(X, U) _ (structure_morphism_algebra k p U) (I.ideal ⟨U, hU⟩) m s ≤
          @derivation_closure_ideal k _ Γ(X, U) _ (structure_morphism_algebra k p U)
            (@ideal_sup_weighted_product k _ Γ(X, U) _ (structure_morphism_algebra k p U)
              (I.ideal ⟨U, hU⟩) m (s + 1)) := by
        let algebraicity_via_dual_derivations : Algebra k Γ(X, U) := structure_morphism_algebra k p U
        let algebraic_from_polynomial_swap : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.algebra
        have : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) := c.chart_scalar_tower
        have : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, U) :=
          c.chart_algebra_formally_etale hU
        let algebra_instance_4 : Algebra ℚ Γ(X, U) :=
          RingHom.toAlgebra ((algebraMap k Γ(X, U)).comp (algebraMap ℚ k))
        have hδ : integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up j)
            (c.mv_polynomial_var_image j) = 1 := by
          rw [← tale_chart_data.chart_aeval_eq c j]
          exact integral_closure_kahler_differential.kaehler_differential_derivation_diagonal k (ULift.{u} (Fin n)) Γ(X, U)
            (ULift.up j)
        exact w_ideal_le_radical_shifted k (I.ideal ⟨U, hU⟩) m hm hypothesis_name
          (integral_closure_kahler_differential.kaehler_differential_derivation k (ULift.{u} (Fin n)) Γ(X, U) (ULift.up j)) hδ s
      rw [stalk_ideal_eq_germ_image (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s) x ⟨U, hU⟩ hxU,
        stalk_ideal_eq_germ_image (ideal_sheaf_integral_closure k p (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (s + 1))) x ⟨U, hU⟩ hxU]
      refine Ideal.map_mono ?_
      simp only [ideal_sheaf_power_supremum_ideal_eval, ideal_sheaf_integral_closure_ideal_apply]
      exact hle
    · have h_not_in_support_6 : x ∉ (iterated_integral_closure k p (m - 1) I).support := by
        intro hc
        have hmem : x ∈ ideal_sheaf_vanishing_set I m := by
          rw [← support_truncation_equals_order_locus k p I hm]
          exact hc
        exact absurd ((ideal_sheaf_vanishing_set_mem I m x).mp hmem) (not_le.mpr hlt)
      have htop : stalk_ideal (iterated_integral_closure k p (m - 1) I) x = ⊤ :=
        not_not.mp fun hne2 => h_not_in_support_6 ((mem_support_iff_stalk_ne_top _ x).mpr hne2)
      have h1 : stalk_ideal ((iterated_integral_closure k p (m - 1) I) ^ (s + 1)) x = ⊤ := by
        rw [stalk_map_pow, htop, ← Ideal.one_eq_top, one_pow]
      have h2 : stalk_ideal (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (s + 1)) x ≤
          stalk_ideal (ideal_sheaf_integral_closure k p (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (s + 1))) x :=
        stalk_ideal_monotone (ideal_sheaf_le_integral_closure k p (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (s + 1))) x
      have h3 : (⊤ : Ideal _) ≤
          stalk_ideal (ideal_sheaf_integral_closure k p (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (s + 1))) x := by
        rw [← h1]
        exact le_trans
          (stalk_ideal_monotone (power_le_ideal_sheaf_data k p I m hm (s + 1)) x) h2
      exact le_trans le_top h3

theorem boundary_ideal_identity_main_result : boundary_ideal_identity_property.{u} := by
  intro k _ _ _ X p _ _ I m hm hmax s hs
  have h3 : ∀ t : ℕ, ideal_sheaf_integral_closure k p (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (t + 1)) = ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m t :=
    main_theorem_44 k X p I m hm hmax
  have step : ∀ j t : ℕ, j ≤ t →
      iterated_integral_closure k p j (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m t) = ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (t - j) := by
    intro j
    induction j with
    | zero =>
        intro t _
        rw [iterated_integral_closure_zero, Nat.sub_zero]
    | succ n ih =>
        intro t ht
        obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
        have hn : n ≤ t' := by omega
        have he : t' + 1 - (n + 1) = t' - n := by omega
        rw [he, iterated_integral_closure_add k p n 1 (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m (t' + 1)),
          iterated_integral_closure_one, h3 t', ih t' hn]
  have reduce_polynomial_identity_to_S := step (s - 1) s (by omega)
  have e2_intertwining : s - (s - 1) = 1 := by omega
  rw [reduce_polynomial_identity_to_S, e2_intertwining, ideal_sheaf_data_at_one k p I m hm]

theorem product_bound_property_holds :
    product_bound_property_ideal_sheaf_smooth_resolution.{u} := by
  intro k _ _ _ X p _ _ I m _ _ s hs
  have key : ∀ U : X.affineOpens,
      ((iterated_integral_closure k p (s - 1) (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s)) *
          ideal_sheaf_integral_closure k p (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s)).ideal U ≤
        (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s).ideal U := by
    intro U
    have hmul : ((iterated_integral_closure k p (s - 1) (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s)) *
          ideal_sheaf_integral_closure k p (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s)).ideal U =
        (iterated_integral_closure k p (s - 1) (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s)).ideal U *
          (ideal_sheaf_integral_closure k p (ideal_sheaf_power_supremum_ideal_sheaf_smooth_resolution_2 k p I m s)).ideal U := by
      simp only [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply]
    rw [hmul, iterated_integral_closure_ideal_apply, ideal_sheaf_integral_closure_ideal_apply, ideal_sheaf_power_supremum_ideal_eval]
    exact @frobenius_integral_closure_ordinary_power_bound k _ Γ(X, U.1) _ (structure_morphism_algebra k p U.1) (I.ideal U) m s hs
  exact key

end ideal_sheaf_smooth_resolution
