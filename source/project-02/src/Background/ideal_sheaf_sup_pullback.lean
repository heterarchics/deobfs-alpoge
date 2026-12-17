import Mathlib
import Background.ideal_sheaf_lifting
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.smooth_composition_preserved
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_smooth_pullback
import Background.ideal_sheaf_scheme_properties
import Background.ideal_sheaf_affine
import Background.scheme_structure_morphism
import Background.derivation_ideal_closure
import Background.colon_ideal_sheaf
import Background.closed_immersion_pullback
import Background.ideal_sheaf_tower
import Background.normalized_blowup_sequence

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace ideal_sheaf_smooth_resolution

private noncomputable def ideal_sheaf_data_iSup {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData) :
    Y.IdealSheafData where
  ideal U := ⨆ i, (J i).ideal U
  map_ideal_basicOpen := by
    intro U f
    simp only [Ideal.map_iSup]
    exact iSup_congr fun i => (J i).map_ideal_basicOpen U f

private theorem ideal_sheaf_data_iSup_ideal_eq {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData)
    (U : Y.affineOpens) : (ideal_sheaf_data_iSup J).ideal U = ⨆ i, (J i).ideal U := rfl

private theorem ideal_sheaf_data_iSup_le {Y : Scheme.{u}} {ι : Sort v} (J : ι → Y.IdealSheafData)
    (U : Y.affineOpens) : (⨆ i, J i).ideal U ≤ ⨆ i, (J i).ideal U := by
  have h : (⨆ i, J i) ≤ ideal_sheaf_data_iSup J := by
    refine iSup_le fun i => Scheme.IdealSheafData.le_def.mpr fun V => ?_
    rw [ideal_sheaf_data_iSup_ideal_eq J V]
    exact le_iSup (fun i' => (J i').ideal V) i
  have h2 := Scheme.IdealSheafData.le_def.mp h U
  rwa [ideal_sheaf_data_iSup_ideal_eq J U] at h2

private theorem ideal_sheaf_data_mul_monotone {Y : Scheme.{u}} (F : Y.IdealSheafData)
    {A B : Y.IdealSheafData} (h : A ≤ B) : F * A ≤ F * B := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  have e1 : (F * A).ideal U = F.ideal U * A.ideal U := rfl
  have e2 : (F * B).ideal U = F.ideal U * B.ideal U := rfl
  rw [e1, e2]
  exact Ideal.mul_mono le_rfl (Scheme.IdealSheafData.le_def.mp h U)

theorem iSup_le_ideal_sheaf_smooth_resolution_2 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData)
    {ι : Sort v} (J : ι → Y.IdealSheafData) :
    colon_ideal_sheaf k p P (⨆ i, J i) ≤ ⨆ i, colon_ideal_sheaf k p P (J i) := by
  refine Scheme.IdealSheafData.le_def.mpr fun U => ?_
  refine le_trans (@colon_monotone k _ _ _ (structure_morphism_algebra k p U.1) (P.ideal U) _ _
    (ideal_sheaf_data_iSup_le J U)) ?_
  refine le_trans (@colon_iSup_le k _ _ _ (structure_morphism_algebra k p U.1) ι (P.ideal U)
    (fun i => (J i).ideal U)) ?_
  exact iSup_le fun i =>
    Scheme.IdealSheafData.le_def.mp (le_iSup (fun i' => colon_ideal_sheaf k p P (J i')) i) U

theorem iSup_le_ideal_sheaf_smooth_resolution_3 (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData) (r : ℕ)
    {ι : Sort v} (J : ι → Y.IdealSheafData) :
    iterate_colon_ideal_sheaf k p P r (⨆ i, J i) ≤ ⨆ i, iterate_colon_ideal_sheaf k p P r (J i) := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
      have h1 : iterate_colon_ideal_sheaf k p P (r + 1) (⨆ i, J i)
          ≤ ⨆ i, colon_ideal_sheaf k p P (iterate_colon_ideal_sheaf k p P r (J i)) := by
        rw [iterate_colon_succ]
        exact le_trans (monotone_colon_ideal_sheaf k p P ih)
          (iSup_le_ideal_sheaf_smooth_resolution_2 k p P
            (fun i => iterate_colon_ideal_sheaf k p P r (J i)))
      refine h1.trans (iSup_le fun i => le_iSup_of_le i ?_)
      exact le_of_eq (iterate_colon_succ k p P r (J i)).symm

theorem finite_iSup_le (k : Type u) [CommRing k] [IsNoetherianRing k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] (P : Y.IdealSheafData) (r n : ℕ)
    (J : ℕ → Y.IdealSheafData) :
    iterate_colon_ideal_sheaf k p P r (⨆ l, ⨆ _ : l ≤ n, J l) ≤
      ⨆ l, ⨆ _ : l ≤ n, iterate_colon_ideal_sheaf k p P r (J l) := by
  refine le_trans (iSup_le_ideal_sheaf_smooth_resolution_3 k p P r
    (fun l => ⨆ _ : l ≤ n, J l)) ?_
  refine iSup_le fun l => ?_
  refine le_trans (iSup_le_ideal_sheaf_smooth_resolution_3 k p P r (fun _ : l ≤ n => J l)) ?_
  exact iSup_le fun h => le_iSup_of_le l (le_iSup_of_le h le_rfl)

theorem smooth_pullback_ideal_sheaf_estimate
    (k : Type u) [Field k] [CharZero k] {X X₁ : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (π : X₁ ⟶ X) [IsLocallyNoetherian X₁]
    (Z H : X.IdealSheafData) (E : List X.IdealSheafData)
    [QuasiCompact (complement_support_inclusion_morphism π Z H)]
    (h_regular_embedding_2 : locally_generated_by_chart p Z (H :: E)) (h_intro_var_35 : H ≤ Z) (hπ : normalized_blowup π Z)
    (m : ℕ) (K : ℕ → X.IdealSheafData) (hK : ∀ l ≤ m, K l ≤ Z ^ (m - l))
    (hest : ∀ n < m,
      iterated_integral_closure k p n (K 0) ≤
        ⨆ l, ⨆ _ : l ≤ n, iterate_colon_ideal_sheaf k p H (n - l) (K l))
    (K' : ℕ → X₁.IdealSheafData)
    (hK' : ∀ l ≤ m, ideal_sheaf_data_comap π Z ^ (m - l) * K' l = (K l).comap π)
    (n : ℕ) (hn : n < m) :
    haveI : AlgebraicGeometry.Smooth (π ≫ p) := smooth_preserved_under_composition_with_condition h_regular_embedding_2 hπ
    iterated_integral_closure k (π ≫ p) n (K' 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) (n - l) (K' l) := by
  have aeval_homogeneous_scaling_span_integrality_transcendence : AlgebraicGeometry.Smooth (π ≫ p) := smooth_preserved_under_composition_with_condition h_regular_embedding_2 hπ
  show iterated_integral_closure k (π ≫ p) n (K' 0) ≤
      ⨆ l, ⨆ _ : l ≤ n,
        iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) (n - l) (K' l)
  have h_locally_principal_4 : locally_principal_ideal (ideal_sheaf_data_comap π Z) := hπ.1
  have hK0 : K 0 ≤ Z ^ m := by simpa using hK 0 (Nat.zero_le m)
  have hA : ∀ l : ℕ, iterated_integral_closure k p l (K 0) ≤ Z ^ (m - l) := fun l =>
    order_of_vanishing_power_bound k p Z (K 0) (H :: E) h_regular_embedding_2 m hK0 l
  obtain ⟨L, ideal_sheaf_sequence⟩ : ∃ L : ℕ → X₁.IdealSheafData, ∀ l : ℕ,
      ideal_sheaf_data_comap π Z ^ (m - l) * L l = (iterated_integral_closure k p l (K 0)).comap π :=
    ⟨fun l => integral_closure_ideal_ideal_sheaf_smooth_resolution π Z (iterated_integral_closure k p l (K 0)) (m - l) hπ (hA l),
      fun l => integral_closure_mul_eq_comap π Z (iterated_integral_closure k p l (K 0)) (m - l) hπ (hA l)⟩
  have l_pos : L 0 = K' 0 := by
    refine locally_principal_ideal.ideal_sheaf_mul_cancellation_eq (h_locally_principal_4.pow (m - 0)) ?_
    rw [ideal_sheaf_sequence 0, hK' 0 (Nat.zero_le m), iterated_integral_closure_zero]
  have reduce_polynomial_identity_to_S : ∀ l, l ≤ n → L l ≤
      ⨆ j, ⨆ _ : j ≤ l,
        iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) (l - j) (K' j) := by
    intro l hl
    have hlm : l < m := lt_of_le_of_lt hl hn
    have key : ∀ j, j ≤ l → (iterate_colon_ideal_sheaf k p H (l - j) (K j)).comap π ≤
        ideal_sheaf_data_comap π Z ^ (m - l) *
          iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) (l - j) (K' j) := by
      intro j hj
      have hjm : j ≤ m := by omega
      have ha : l - j ≤ m - j := by omega
      have h3 := smooth_pullback_ideal_sheaf_existence_2 k p π Z H E h_regular_embedding_2 h_intro_var_35 hπ
        (K j) (m - j) (hK j hjm) (l - j) ha
      have h4 : K' j = integral_closure_ideal_ideal_sheaf_smooth_resolution π Z (K j) (m - j) hπ (hK j hjm) :=
        integral_closure_unique π Z (K j) (m - j) hπ (hK j hjm) (K' j) (hK' j hjm)
      have combined_real_ineq : m - j - (l - j) = m - l := by omega
      rw [h4, ← combined_real_ineq]
      exact h3
    refine locally_principal_ideal.ideal_sheaf_mul_cancellation_le (h_locally_principal_4.pow (m - l)) ?_
    rw [ideal_sheaf_sequence l]
    refine le_trans (Scheme.IdealSheafData.comap_mono π (hest l hlm)) ?_
    refine le_trans (le_of_eq (ideal_sheaf_comap_commutes_with_sup π l
      (fun j => iterate_colon_ideal_sheaf k p H (l - j) (K j)))) ?_
    refine iSup_le fun j => iSup_le fun hj => ?_
    exact le_trans (key j hj) (ideal_sheaf_data_mul_monotone _
      (le_iSup_of_le j (le_iSup_of_le hj le_rfl)))
  have log_bound_2 := smooth_pullback_ideal_approximation_global
    k p π Z H E h_regular_embedding_2 h_intro_var_35 hπ (K 0) m L (fun l _ => ideal_sheaf_sequence l) n hn.le
  rw [l_pos] at log_bound_2
  refine le_trans log_bound_2 (iSup_le fun l => iSup_le fun hl => ?_)
  refine le_trans (monotone_iterate_colon k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) (n - l)
    (reduce_polynomial_identity_to_S l hl)) ?_
  refine le_trans (finite_iSup_le k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H)
    (n - l) l
    (fun j => iterate_colon_ideal_sheaf k (π ≫ p) (ideal_sheaf_data_ker_of_morphism π Z H) (l - j) (K' j))) ?_
  refine iSup_le fun j => iSup_le fun hj => ?_
  rw [← iterate_colon_add]
  have index_arith_eq : n - l + (l - j) = n - j := by omega
  rw [index_arith_eq]
  exact le_iSup_of_le j (le_iSup_of_le (le_trans hj hl) le_rfl)

end ideal_sheaf_smooth_resolution
