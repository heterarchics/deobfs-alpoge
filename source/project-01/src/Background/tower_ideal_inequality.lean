import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_operations
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_7
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_power_iteration
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.ideal_sheaf_tower
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace scheme_tower

private theorem tower_ideal_power_inequality {X : Scheme.{u}} (d : scheme_tower X)
    (K A : X.IdealSheafData) (m l : ℕ) (hbase : K ^ m ≤ A ^ (m - l)) (t : ℕ)
    (ht : t ≤ d.length)
    (h_ideal_sheaf_exists : ∀ i < t, ∃ B : (d.obj (i + 1)).IdealSheafData,
      ideal_sheaf_data_comap (d.map i) (d.center i) ^ m * B = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution A m i).comap (d.map i))
    (h_ideal_exists : ∀ i < t, ∃ B : (d.obj (i + 1)).IdealSheafData,
      ideal_sheaf_data_comap (d.map i) (d.center i) ^ (m - l) * B =
        (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution K (m - l) i).comap (d.map i)) :
    d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution K (m - l) t ^ m ≤ d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution A m t ^ (m - l) := by
  revert ht h_ideal_sheaf_exists h_ideal_exists
  induction t with
  | zero =>
      intro _ _ _
      rw [scheme_tower.iterated_ideal_base_case, scheme_tower.iterated_ideal_base_case,
        ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_pow]
      exact Scheme.IdealSheafData.comap_mono (f := d.isoZero.hom) hbase
  | succ n ih =>
      intro ht h_ideal_sheaf_exists h_ideal_exists
      have hn : n < d.length := lt_of_lt_of_le (Nat.lt_succ_self n) ht
      have h_locally_principal_4 : locally_principal_ideal (ideal_sheaf_data_comap (d.map n) (d.center n)) :=
        invertible_pullback (d.blowup_map n hn)
      exact tower_ideal_inequality_step d K A m l n h_locally_principal_4
        (h_ideal_exists n (Nat.lt_succ_self n)) (h_ideal_sheaf_exists n (Nat.lt_succ_self n))
        (ih (le_of_lt hn) (fun i hi => h_ideal_sheaf_exists i (Nat.lt_succ_of_lt hi))
          (fun i hi => h_ideal_exists i (Nat.lt_succ_of_lt hi)))

theorem tower_ideal_divisibility_smooth {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (d : scheme_tower X) (p : X ⟶ Spec (CommRingCat.of k)) (A : X.IdealSheafData) (n t : ℕ)
    (ht : t < d.length) [AlgebraicGeometry.IsLocallyNoetherian (d.obj (t + 1))]
    [AlgebraicGeometry.Smooth (d.proj t ≫ p)]
    (E : List (d.obj t).IdealSheafData)
    (hE : locally_generated_by_chart (d.proj t ≫ p) (d.center t) E)
    (add_order_eq_n_2 : ↑(d.center t).support ⊆ ideal_sheaf_vanishing_set (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution A n t) n) :
    ∃ B : (d.obj (t + 1)).IdealSheafData,
      ideal_sheaf_data_comap (d.map t) (d.center t) ^ n * B = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution A n t).comap (d.map t) := by
  have hle : d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution A n t ≤ d.center t ^ n :=
    smooth_ideal_power_from_list (d.proj t ≫ p) (d.center t) (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution A n t) E hE n add_order_eq_n_2
  obtain ⟨B, hB, -⟩ :=
    comap_factorization_exists_unique_flat (d.map t) (d.center t) (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution A n t) n
      (d.blowup_map t ht) hle
  exact ⟨B, hB⟩

end scheme_tower

namespace ideal_sheaf_boundary_tower

theorem tower_ideal_power_inequality_general
    (hres : existence_of_factorization_through_closed_immersion.{u}) (hno : noetherian_preservation_prop.{u})
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
    (j : ℕ) (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (h_u_exists_4 : ideal_sheaf_power_condition T.base T.stratum_inclusion I₀ T.mult)
    (l : ℕ) (hl : l < T.mult) (t : ℕ) (ht : t ≤ s.length)
    (h_ideal_sheaf_exists : ∀ i < t, ∃ B : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map i)
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult i).comap
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map i))
    (boundary_sheaf_data : ∀ i < t, ∃ B : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map i)
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l i).comap
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map i)) :
    truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
      (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t ^ (T.mult - l) := by
  have ht' : t ≤ (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).length := by
    rw [boundary_subscheme_length_preserved hres hno T j hj I₀ E₀ s hpr]
    exact ht
  exact scheme_tower.tower_ideal_power_inequality (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr)
    (iterated_integral_closure T.base T.stratum_inclusion l I₀) I₀ T.mult l
    (ideal_sheaf_power_condition.two_pow_q_le_C T.base T.stratum_inclusion h_u_exists_4 hl) t ht' h_ideal_sheaf_exists boundary_sheaf_data

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
