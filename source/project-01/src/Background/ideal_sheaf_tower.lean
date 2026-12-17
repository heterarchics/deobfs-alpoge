import Mathlib
import Background.blowup_factorization
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_operations
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.smooth_ideal_order
import Background.ideal_sheaf_pullback
import Background.closed_immersion_pullback
import Background.ideal_sheaf_tower_2
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem ideal_sheaf_sup_nonpositive_eq_zero {Y : Scheme.{u}} (G : ℕ → Y.IdealSheafData) :
    (⨆ l, ⨆ _ : l ≤ 0, G l) = G 0 := by
  simp only [Nat.le_zero]
  exact iSup_iSup_eq_left

namespace scheme_tower

theorem tower_ideal_invariant_under_comap {X : Scheme.{u}} (d : scheme_tower X) (I I' : X.IdealSheafData)
    (h : I.comap (d.proj 0) = I'.comap (d.proj 0)) (m t : ℕ) :
    d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m t = d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I' m t := by
  induction t with
  | zero =>
    rw [iterated_ideal_base_case, iterated_ideal_base_case, ← d.proj_zero_2]
    exact h
  | succ t ih =>
    rw [iterated_ideal_succ_case, iterated_ideal_succ_case, ih]

theorem tower_list_ideal_invariant_under_comap {X : Scheme.{u}} (d : scheme_tower X) (E E' : List X.IdealSheafData)
    (h : List.map (fun D => D.comap (d.proj 0)) E = List.map (fun D => D.comap (d.proj 0)) E')
    (t : ℕ) :
    d.iterated_boundary_list E t = d.iterated_boundary_list E' t := by
  induction t with
  | zero =>
    rw [iterated_boundary_list_zero, iterated_boundary_list_zero, ← d.proj_zero_2]
    exact h
  | succ t ih =>
    rw [iterated_boundary_list_succ, iterated_boundary_list_succ, ih]

theorem tower_ideal_inequality_step {X : Scheme.{u}} (d : scheme_tower X)
    (K A : X.IdealSheafData) (m l t : ℕ)
    (h_locally_principal_4 : locally_principal_ideal (ideal_sheaf_data_comap (d.map t) (d.center t)))
    (hK : ∃ B : (d.obj (t + 1)).IdealSheafData,
      ideal_sheaf_data_comap (d.map t) (d.center t) ^ (m - l) * B =
        (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution K (m - l) t).comap (d.map t))
    (hA : ∃ B : (d.obj (t + 1)).IdealSheafData,
      ideal_sheaf_data_comap (d.map t) (d.center t) ^ m * B = (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution A m t).comap (d.map t))
    (hle : d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution K (m - l) t ^ m ≤ d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution A m t ^ (m - l)) :
    d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution K (m - l) (t + 1) ^ m ≤ d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution A m (t + 1) ^ (m - l) := by
  have hKs := d.iterated_ideal_divisibility K (m - l) t hK
  have hAs := d.iterated_ideal_divisibility A m t hA
  have hcomap : (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution K (m - l) t ^ m).comap (d.map t) ≤
      (d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution A m t ^ (m - l)).comap (d.map t) :=
    Scheme.IdealSheafData.comap_mono _ hle
  rw [Scheme.IdealSheafData.comap_pow, Scheme.IdealSheafData.comap_pow, ← hKs, ← hAs,
    mul_pow, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm (m - l) m] at hcomap
  exact (h_locally_principal_4.pow (m * (m - l))).ideal_sheaf_mul_cancellation_le hcomap

end scheme_tower

theorem smooth_ideal_power_containment (k : Type u) [Field k] [CharZero k]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (K A : Y.IdealSheafData) (l m : ℕ) (hlm : l < m) (h : K ^ m ≤ A ^ (m - l)) :
    ideal_sheaf_vanishing_set A m ⊆ ideal_sheaf_vanishing_set K (m - l) := by
  intro x hx
  rw [ideal_sheaf_vanishing_set_mem] at hx
  rw [ideal_sheaf_vanishing_set_mem]
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by omega)
  have hml : 1 ≤ m - l := by omega
  have h1 : ideal_sheaf_order (A ^ (m - l)) x ≤ ideal_sheaf_order (K ^ m) x := ideal_sheaf_order_antitone h x
  rw [order_function_power k p A (m - l) x, order_function_power k p K m x] at h1
  have h2 : ((m - l : ℕ) : ℕ∞) * ((m : ℕ) : ℕ∞) ≤ ((m - l : ℕ) : ℕ∞) * ideal_sheaf_order A x :=
    (ennreal_mul_cancel_left hml m (ideal_sheaf_order A x)).mpr hx
  have h3 : ((m : ℕ) : ℕ∞) * ((m - l : ℕ) : ℕ∞) ≤ ((m : ℕ) : ℕ∞) * ideal_sheaf_order K x := by
    calc ((m : ℕ) : ℕ∞) * ((m - l : ℕ) : ℕ∞)
        = ((m - l : ℕ) : ℕ∞) * ((m : ℕ) : ℕ∞) := mul_comm _ _
      _ ≤ ((m - l : ℕ) : ℕ∞) * ideal_sheaf_order A x := h2
      _ ≤ ((m : ℕ) : ℕ∞) * ideal_sheaf_order K x := h1
  exact (ennreal_mul_cancel_left hm (m - l) (ideal_sheaf_order K x)).mp h3

theorem ideal_sheaf_comap_commutes_with_sup {Y Y' : Scheme.{u}} (f : Y' ⟶ Y) (n : ℕ) (G : ℕ → Y.IdealSheafData) :
    (⨆ l ≤ n, G l).comap f = ⨆ l ≤ n, (G l).comap f := by
  induction n with
  | zero => rw [ideal_sheaf_sup_nonpositive_eq_zero, ideal_sheaf_sup_nonpositive_eq_zero]
  | succ n ih =>
    rw [Nat.iSup_le_succ, Nat.iSup_le_succ, Scheme.IdealSheafData.comap_sup, ih]

theorem point_in_sup_support_if_in_each {Y : Scheme.{u}} (n : ℕ) (G : ℕ → Y.IdealSheafData) (y : Y)
    (h : ∀ l ≤ n, y ∈ (G l).support) : y ∈ (⨆ l ≤ n, G l).support := by
  revert h
  induction n with
  | zero =>
    intro h
    rw [ideal_sheaf_sup_nonpositive_eq_zero]
    exact h 0 le_rfl
  | succ n ih =>
    intro h
    rw [Nat.iSup_le_succ, mem_support_iff_stalk_le_maximal_ideal, stalk_map_sup]
    refine sup_le ?_ ?_
    · exact (mem_support_iff_stalk_le_maximal_ideal _ _).mp
        (ih fun l hl => h l (hl.trans (Nat.le_succ n)))
    · exact (mem_support_iff_stalk_le_maximal_ideal _ _).mp (h (n + 1) le_rfl)

namespace ideal_sheaf_boundary_tower

variable (hres : existence_of_factorization_through_closed_immersion.{u}) (hno : noetherian_preservation_prop.{u})
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ)
    (hj : j < T.boundary.length) (I₀ : T.scheme.IdealSheafData)
    (E₀ : List T.scheme.IdealSheafData) (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)

noncomputable abbrev boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 : (substitute_boundary_subscheme T j hj I₀ E₀).scheme ⟶ T.scheme :=
  (T.boundary.get ⟨j, hj⟩).subschemeι

noncomputable abbrev truncation_proj_to_base (t : ℕ) :
    (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj t ⟶ Spec (CommRingCat.of T.base) :=
  (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.stratum_inclusion

noncomputable abbrev truncation_ideal_sheaf_data [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
    (l t : ℕ) : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj t).IdealSheafData :=
  (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
    (iterated_integral_closure T.base T.stratum_inclusion l I₀) (T.mult - l) t

theorem proj_compatibility_ideal_sheaf_boundary_tower (t : ℕ) :
    boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫ (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t =
      s.stratum_inclusion t ≫ boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀ := by
  induction t with
  | zero =>
    have h0 : (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).isoZero = Iso.refl T.scheme :=
      lifted_filtration_iso_zero_refl (T.boundary.get ⟨j, hj⟩).subschemeι
        (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr
    rw [scheme_tower.proj_zero_2, h0, tower_zero_morphism_eq_subscheme_inclusion, tower_with_ideal_data.tower_iso_zero_at_zero, Iso.refl_hom]
    exact Category.comp_id _
  | succ t ih =>
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := tower_map_commute_succ hres hno T j hj I₀ E₀ s hpr t
    have forall_index_leq : s.blowup_sequence_step t ≫ s.stratum_inclusion t = s.stratum_inclusion (t + 1) := by
      rw [blowup_sequence.cosimplicial_object_succ_transition]
      exact blowup_sequence.stratum_inclusion_compat s.toblowup_sequence (Nat.le_succ t)
    have e1 : boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj (t + 1) =
        boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t ≫
            (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t) :=
      congrArg (fun f => boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫ f)
        (scheme_tower.proj_succ (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr) t)
    have e2 : boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t ≫
            (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t) =
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t) ≫
            (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t :=
      (Category.assoc _ _ _).symm
    have phi_preserves_sum_condition : (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (t + 1) ≫
          (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t) ≫
            (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t =
        (s.blowup_sequence_step t ≫ boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) ≫
          (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t :=
      congrArg (fun f => f ≫ (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t) map_commutes_homogeneous_component_linear_forms_and_integrality_conditions
    have bounded_rational_projection_from_linear_map : (s.blowup_sequence_step t ≫ boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) ≫
          (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t =
        s.blowup_sequence_step t ≫ (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
          (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t) :=
      Category.assoc _ _ _
    have bounded_height_and_index_main_implication : s.blowup_sequence_step t ≫ (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
          (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t) =
        s.blowup_sequence_step t ≫ (s.stratum_inclusion t ≫ boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀) :=
      congrArg (fun f => s.blowup_sequence_step t ≫ f) ih
    have nonzero_weight_existence_main_implication_chains_2 : s.blowup_sequence_step t ≫ (s.stratum_inclusion t ≫ boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀) =
        (s.blowup_sequence_step t ≫ s.stratum_inclusion t) ≫ boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀ :=
      (Category.assoc _ _ _).symm
    have h_weight_3 : (s.blowup_sequence_step t ≫ s.stratum_inclusion t) ≫ boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀ =
        s.stratum_inclusion (t + 1) ≫ boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀ :=
      congrArg (fun f => f ≫ boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀) forall_index_leq
    exact e1.trans (e2.trans (phi_preserves_sum_condition.trans (bounded_rational_projection_from_linear_map.trans (bounded_height_and_index_main_implication.trans (nonzero_weight_existence_main_implication_chains_2.trans h_weight_3)))))

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
