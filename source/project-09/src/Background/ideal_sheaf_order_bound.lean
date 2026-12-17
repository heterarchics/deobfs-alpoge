import Mathlib
import Background.etale_coordinate_radical
import Background.stalk_ideal_germs
import Background.etale_regular_localization
import Background.affine_space_evaluation
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.local_ring_krull_dim

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

variable {X : Scheme.{u}} {k : Type u} [Field k] (p : X ⟶ Spec (CommRingCat.of k))

private theorem ennotwo_not_le_implies_le_one {a : ℕ∞} (h : ¬ ((2 : ℕ) : ℕ∞) ≤ a) : a ≤ 1 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · exact absurd le_top h
  · obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha
    have hm : ¬ (2 ≤ m) := fun hh => h (by exact_mod_cast hh)
    have hm1 : m ≤ 1 := by omega
    exact_mod_cast hm1

theorem germ_not_in_maximal_ideal_squared {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : tale_chart_data p V n) (j : Fin n) (y : X) (hy : y ∈ V)
    (hmem : c.mv_polynomial_var_image j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal) :
    (X.presheaf.germ V y hy).hom (c.mv_polynomial_var_image j) ∉
      IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ 2 := by
  classical
  let h_local_ring : Algebra (mv_polynomial_fin k n) Γ(X, V) := c.algebra
  have chart_etale_instance : Algebra.Etale (mv_polynomial_fin k n) Γ(X, V) :=
    tale_chart_data.chart_algebra_etale_via_instance c hV
  let stalk_algebra_3 : Algebra Γ(X, V) (X.presheaf.stalk y) :=
    (X.presheaf.germ V y hy).hom.toAlgebra
  have hloc : IsLocalization (hV.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      (X.presheaf.stalk y) := hV.isLocalization_stalk ⟨y, hy⟩
  have hreg : IsRegularLocalRing (X.presheaf.stalk y) :=
    etale_localization_over_poly_is_regular k n Γ(X, V)
      (hV.primeIdealOf ⟨y, hy⟩).asIdeal (X.presheaf.stalk y)
  have hypothesis_name : ∀ i : Fin n, algebra_map_X_variable k n Γ(X, V) i = c.mv_polynomial_var_image i := fun i =>
    tale_chart_data.eval_ring_hom_X_maps_to_coord c i
  have left_kernel_of_one_minus_eps : ∀ i ∈ ({j} : Finset (Fin n)),
      algebra_map_X_variable k n Γ(X, V) i ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal := by
    intro i hi
    have hij : i = j := Finset.mem_singleton.mp hi
    rw [hij, hypothesis_name j]
    exact hmem
  have comap_eq_p : ∀ i ∈ ({j} : Finset (Fin n)),
      algebraMap Γ(X, V) (X.presheaf.stalk y) (algebra_map_X_variable k n Γ(X, V) i)
        ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) := by
    intro i hi
    have hij : i = j := Finset.mem_singleton.mp hi
    rw [hij, hypothesis_name j]
    exact (germ_in_maximal_ideal_iff_prime_ideal hV y hy (c.mv_polynomial_var_image j)).mpr hmem
  have hli := etale_coordinates_linear_independent k n Γ(X, V)
    (hV.primeIdealOf ⟨y, hy⟩).asIdeal (X.presheaf.stalk y) ({j} : Finset (Fin n)) left_kernel_of_one_minus_eps comap_eq_p
  have hnot := IsRegularLocalRing.lin_ind_implies_not_in_square
    (fun i : {x : Fin n // x ∈ ({j} : Finset (Fin n))} =>
      algebraMap Γ(X, V) (X.presheaf.stalk y) (algebra_map_X_variable k n Γ(X, V) (i : Fin n)))
    (fun i => comap_eq_p (i : Fin n) i.2) hli ⟨j, Finset.mem_singleton_self j⟩
  intro hcon
  have h2 : algebraMap Γ(X, V) (X.presheaf.stalk y) (algebra_map_X_variable k n Γ(X, V) j)
      ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk y) ^ 2 := by
    rw [hypothesis_name j]
    exact hcon
  exact hnot h2

private theorem ideal_sheaf_data_order_le_one_finset {V : X.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : tale_chart_data p V n) (S : Finset (Fin n)) (j : Fin n) (hj : j ∈ S) (D : X.IdealSheafData)
    (hD : ideal_sheaf_data_restrict D V = c.pullback_ideal S) (y : X) (hy : y ∈ V) :
    ideal_sheaf_order D y ≤ 1 := by
  classical
  by_cases unique_derivation_implies_homogeneous_irreducibility : y ∈ D.support
  · have germ_eq_f : (X.presheaf.germ V y hy).hom (c.mv_polynomial_var_image j) ∈ stalk_ideal D y := by
      refine germ_of_section_in_stalk_ideal D y ⟨V, hV⟩ hy ?_
      rw [tale_chart_data.ideal_sheaf_data_span c hV D S hD]
      exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
    have hmax : stalk_ideal D y ≤ IsLocalRing.maximalIdeal (X.presheaf.stalk y) :=
      (mem_support_iff_stalk_le_maximal_ideal D y).mp unique_derivation_implies_homogeneous_irreducibility
    have hmem : c.mv_polynomial_var_image j ∈ (hV.primeIdealOf ⟨y, hy⟩).asIdeal :=
      (germ_in_maximal_ideal_iff_prime_ideal hV y hy (c.mv_polynomial_var_image j)).mp (hmax germ_eq_f)
    refine ennotwo_not_le_implies_le_one ?_
    intro h2
    rw [le_ideal_sheaf_order_iff_pow_le_stalk] at h2
    exact germ_not_in_maximal_ideal_squared p hV c j y hy hmem (h2 germ_eq_f)
  · rw [(multiplicity_zero_iff_not_support D y).mpr unique_derivation_implies_homogeneous_irreducibility]
    exact zero_le_one

theorem ideal_sheaf_data_order_le_one_singleton {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : tale_chart_data p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : ideal_sheaf_data_restrict D V = c.pullback_ideal {j}) (y : X) (hy : y ∈ V) :
    ideal_sheaf_order D y ≤ 1 :=
  ideal_sheaf_data_order_le_one_finset p hV c {j} j (Finset.mem_singleton_self j) D hD y hy

theorem ideal_sheaf_data_order_eq_one_on_support {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : tale_chart_data p V n) (j : Fin n) (D : X.IdealSheafData)
    (hD : ideal_sheaf_data_restrict D V = c.pullback_ideal {j}) (y : X) (hy : y ∈ V) (unique_derivation_implies_homogeneous_irreducibility : y ∈ D.support) :
    ideal_sheaf_order D y = 1 :=
  le_antisymm (ideal_sheaf_data_order_le_one_finset p hV c {j} j (Finset.mem_singleton_self j) D hD y hy)
    ((multiplicity_pos_iff_support D y).mpr unique_derivation_implies_homogeneous_irreducibility)

theorem ideal_sheaf_data_order_le_one_finset_v2 {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : tale_chart_data p V n) (S : Finset (Fin n)) (j : Fin n)
    (hj : j ∈ S) (D : X.IdealSheafData) (hD : ideal_sheaf_data_restrict D V = c.pullback_ideal S)
    (y : X) (hy : y ∈ V) :
    ideal_sheaf_order D y ≤ 1 :=
  ideal_sheaf_data_order_le_one_finset p hV c S j hj D hD y hy

theorem ideal_sheaf_data_order_eq_one_on_support_v2 {V : X.Opens}
    (hV : IsAffineOpen V) {n : ℕ} (c : tale_chart_data p V n) (S : Finset (Fin n)) (j : Fin n)
    (hj : j ∈ S) (D : X.IdealSheafData) (hD : ideal_sheaf_data_restrict D V = c.pullback_ideal S)
    (y : X) (hy : y ∈ V) (unique_derivation_implies_homogeneous_irreducibility : y ∈ D.support) :
    ideal_sheaf_order D y = 1 :=
  le_antisymm (ideal_sheaf_data_order_le_one_finset p hV c S j hj D hD y hy)
    ((multiplicity_pos_iff_support D y).mpr unique_derivation_implies_homogeneous_irreducibility)

end ideal_sheaf_smooth_resolution
