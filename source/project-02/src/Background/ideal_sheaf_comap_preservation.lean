import Mathlib
import Background.toric_affine_patch_morphism
import Background.ideal_sheaf_operations
import Background.scheme_ideal_sheaf_support
import Background.ideal_sheaf_pullback
import Background.cartier_divisor_ideal_sheaf
import Background.monomial_ideal_sheaf

open AlgebraicGeometry CategoryTheory

universe u

namespace ideal_sheaf_smooth_resolution

variable {X Y : Scheme.{u}}

private theorem ideal_sheaf_prod_comap_ideal_sheaf_smooth_resolution {ι : Type*} (s : Finset ι) (F : ι → X.IdealSheafData)
    (h : Y ⟶ X) : (∏ i ∈ s, F i).comap h = ∏ i ∈ s, (F i).comap h := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Scheme.IdealSheafData.comap_mul, ih]

theorem ideal_sheaf_comap_comap_open (h : Y ⟶ X) (J : X.IdealSheafData) (U : X.Opens) :
    (J.comap h).comap (h ⁻¹ᵁ U).ι = (J.comap U.ι).comap (h ∣_ U) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]

theorem comap_support_covered (h : Y ⟶ X) (E : List X.IdealSheafData)
    (M : X.IdealSheafData) (hM : (M.support : Set X) ⊆ ⋃ D ∈ E, (D.support : Set X)) :
    ((M.comap h).support : Set Y) ⊆
      ⋃ D ∈ E.map (fun D : X.IdealSheafData => D.comap h), (D.support : Set Y) := by
  intro y hy
  have hy' : h.base y ∈ (M.support : Set X) := Scheme.IdealSheafData.comap_support_iff.mp hy
  obtain ⟨D, hD, h_approx_growth⟩ := Set.mem_iUnion₂.mp (hM hy')
  refine Set.mem_iUnion₂.mpr ⟨D.comap h, List.mem_map.mpr ⟨D, hD, rfl⟩, ?_⟩
  exact Scheme.IdealSheafData.comap_support_iff.mpr h_approx_growth

theorem monomial_ideal_sheaf.reindex_T {E : List X.IdealSheafData} {M : X.IdealSheafData}
    (hM : monomial_ideal_sheaf E M) (h : Y ⟶ X) :
    monomial_ideal_sheaf (E.map (fun D : X.IdealSheafData => D.comap h)) (M.comap h) := by
  intro y
  obtain ⟨U, hU, a, ha⟩ := hM (h.base y)
  have hlen : (E.map (fun D : X.IdealSheafData => D.comap h)).length = E.length := by simp
  refine ⟨h ⁻¹ᵁ U, hU, fun i => a (Fin.cast hlen i), ?_⟩
  have exists_index_x : ∀ i : Fin (E.map (fun D : X.IdealSheafData => D.comap h)).length,
      (E.map (fun D : X.IdealSheafData => D.comap h)).get i
        = (E.get (Fin.cast hlen i)).comap h := by
    intro i
    simp [List.get_eq_getElem]
  have log_height_bound : ∀ i : Fin E.length,
      (((E.get i).comap U.ι) ^ a i).comap (h ∣_ U)
        = ((E.get i).comap h).comap (h ⁻¹ᵁ U).ι ^ a i := by
    intro i
    rw [Scheme.IdealSheafData.comap_pow, ← ideal_sheaf_comap_comap_open h (E.get i) U]
  have H_product_rule : (∏ i : Fin E.length, (((E.get i).comap U.ι) ^ a i).comap (h ∣_ U))
      = ∏ i : Fin E.length, ((E.get i).comap h).comap (h ⁻¹ᵁ U).ι ^ a i :=
    Finset.prod_congr rfl (fun i _ => log_height_bound i)
  rw [ideal_sheaf_comap_comap_open h M U, ha, ideal_sheaf_prod_comap_ideal_sheaf_smooth_resolution, H_product_rule,
    ← Fin.prod_congr'
      (fun j : Fin E.length => ((E.get j).comap h).comap (h ⁻¹ᵁ U).ι ^ a j) hlen]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [exists_index_x i]

theorem irreducible_not_in_comap_support (h : Y ⟶ X) (hg : GeneralizingMap (fun y : Y => h.base y))
    (E : List X.IdealSheafData) (N : X.IdealSheafData)
    (hN : ∀ D ∈ E, ∀ C : Set X, IsIrreducible C → C ⊆ (D.support : Set X) →
      (∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C) →
      ¬ C ⊆ (N.support : Set X)) :
    ∀ D ∈ E.map (fun D : X.IdealSheafData => D.comap h), ∀ C : Set Y, IsIrreducible C →
      C ⊆ (D.support : Set Y) →
      (∀ C' : Set Y, IsIrreducible C' → C' ⊆ (D.support : Set Y) → C ⊆ C' → C' ⊆ C) →
      ¬ C ⊆ ((N.comap h).support : Set Y) := by
  rintro D' hD' C hC h_c_subset_support weight_bound_2 h_c0_le_n
  obtain ⟨D, hD, h_d_mul_d_inv⟩ := List.mem_map.mp hD'
  have h_eq_16 : D' = D.comap h := h_d_mul_d_inv.symm
  subst h_eq_16
  have h_max_is_closed : IsClosed C := by
    rw [← closure_subset_iff_isClosed]
    exact weight_bound_2 (closure C) hC.closure
      (closure_minimal h_c_subset_support (D.comap h).support.isClosed) subset_closure
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC h_max_is_closed
  have h_mem_closure_3 : ξ ∈ C := by
    rw [← hξ]
    exact subset_closure (Set.mem_singleton ξ)
  have hxD : h.base ξ ∈ (D.support : Set X) :=
    Scheme.IdealSheafData.comap_support_iff.mp (h_c_subset_support h_mem_closure_3)
  have h_alpha_coord_eq : h.base ξ ∈ (N.support : Set X) :=
    Scheme.IdealSheafData.comap_support_iff.mp (h_c0_le_n h_mem_closure_3)
  refine hN D hD (closure ({h.base ξ} : Set X)) isIrreducible_singleton.closure
    (closure_minimal (Set.singleton_subset_iff.mpr hxD) D.support.isClosed) ?_
    (closure_minimal (Set.singleton_subset_iff.mpr h_alpha_coord_eq) N.support.isClosed)
  intro C'' hC'' term_mmmnyf hsub
  obtain ⟨η, hη⟩ := QuasiSober.sober hC''.closure isClosed_closure
  have eta_exists : η ∈ closure C'' := by
    rw [← hη]
    exact subset_closure (Set.mem_singleton η)
  have generic_point_support : η ∈ (D.support : Set X) :=
    closure_minimal term_mmmnyf D.support.isClosed eta_exists
  have h_eta_prop_2 : η ⤳ h.base ξ := by
    refine specializes_iff_mem_closure.mpr ?_
    rw [hη]
    exact subset_closure (hsub (subset_closure (Set.mem_singleton _)))
  obtain ⟨index_map_2, hg_result, h_g_result⟩ := hg h_eta_prop_2
  have base_eq_eta : h.base index_map_2 = η := h_g_result
  have in_comap_support : index_map_2 ∈ ((D.comap h).support : Set Y) := by
    refine Scheme.IdealSheafData.comap_support_iff.mpr ?_
    rw [base_eq_eta]
    exact generic_point_support
  have h_forall_i_5 : closure ({index_map_2} : Set Y) ⊆ ((D.comap h).support : Set Y) :=
    closure_minimal (Set.singleton_subset_iff.mpr in_comap_support) (D.comap h).support.isClosed
  have c_subset_closure_2 : C ⊆ closure ({index_map_2} : Set Y) := by
    rw [← hξ]
    exact closure_minimal
      (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hg_result)) isClosed_closure
  have h_aux_7 : closure ({index_map_2} : Set Y) ⊆ C :=
    weight_bound_2 (closure ({index_map_2} : Set Y)) isIrreducible_singleton.closure h_forall_i_5 c_subset_closure_2
  have in_c : index_map_2 ∈ C := h_aux_7 (subset_closure (Set.mem_singleton _))
  have hspec : ξ ⤳ index_map_2 := by
    refine specializes_iff_mem_closure.mpr ?_
    rw [hξ]
    exact in_c
  have h_spec_map : h.base ξ ⤳ h.base index_map_2 := hspec.map h.continuous
  have h_eta_in_closure : η ∈ closure ({h.base ξ} : Set X) := by
    rw [← base_eq_eta]
    exact specializes_iff_mem_closure.mp h_spec_map
  intro z hz
  have coeff_complex_height_bound : z ∈ closure C'' := subset_closure hz
  rw [← hη] at coeff_complex_height_bound
  exact closure_minimal (Set.singleton_subset_iff.mpr h_eta_in_closure) isClosed_closure coeff_complex_height_bound

theorem preserved_under_comap_ideal_sheaf_smooth_resolution_4 (h : Y ⟶ X)
    (hg : GeneralizingMap (fun y : Y => h.base y)) {E : List X.IdealSheafData}
    {I M N : X.IdealSheafData} (hs : factorization_with_support_condition E I M N) :
    factorization_with_support_condition (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) where
  eq_mul := by rw [hs.eq_mul, Scheme.IdealSheafData.comap_mul]
  support_subset_union_2 := comap_support_covered h E M hs.support_subset_union_2
  monomial := hs.monomial.reindex_T h
  h_support_condition := irreducible_not_in_comap_support h hg E N hs.h_support_condition

theorem flat_implies_generalizing_map_ideal_sheaf_smooth_resolution_2 (h : Y ⟶ X) [AlgebraicGeometry.Flat h] :
    GeneralizingMap (fun y : Y => h.base y) :=
  AlgebraicGeometry.Flat.generalizingMap h

theorem preserved_under_flat_comap (h : Y ⟶ X) [AlgebraicGeometry.Flat h]
    {E : List X.IdealSheafData} {I M N : X.IdealSheafData} (hs : factorization_with_support_condition E I M N) :
    factorization_with_support_condition (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) :=
  preserved_under_comap_ideal_sheaf_smooth_resolution_4 h (flat_implies_generalizing_map_ideal_sheaf_smooth_resolution_2 h) hs

theorem preserved_under_smooth_comap (h : Y ⟶ X) [AlgebraicGeometry.Smooth h]
    {E : List X.IdealSheafData} {I M N : X.IdealSheafData} (hs : factorization_with_support_condition E I M N) :
    factorization_with_support_condition (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) := by
  have : AlgebraicGeometry.Flat h := inferInstance
  exact preserved_under_flat_comap h hs

namespace factorization_with_support_condition

theorem smooth_comap_reordered {E : List X.IdealSheafData} {I M N : X.IdealSheafData}
    (hs : factorization_with_support_condition E I M N) (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] :
    factorization_with_support_condition (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) :=
  preserved_under_smooth_comap h hs

end factorization_with_support_condition

end ideal_sheaf_smooth_resolution
