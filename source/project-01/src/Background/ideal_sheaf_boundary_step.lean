import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.ideal_sheaf_power_iteration
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.ideal_sheaf_tower
import Background.ideal_sheaf_support_4
import Background.ideal_sheaf_boundary_2
import Background.blowup_smoothness_induction
import Background.ideal_sheaf_smooth_tower
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.iso_comap_blowup
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace scheme_tower

theorem tower_conditions.induced_hom {k : Type u} [Field k] {X : Scheme.{u}}
    {d : scheme_tower X} {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ}
    {I I' : X.IdealSheafData} {E E' : List X.IdealSheafData}
    (hI : I.comap d.isoZero.hom = I'.comap d.isoZero.hom)
    (hE : List.map (fun D => D.comap d.isoZero.hom) E =
      List.map (fun D => D.comap d.isoZero.hom) E')
    (h : d.tower_conditions p I m E) : d.tower_conditions p I' m E' := by
  have hIc : ∀ t : ℕ, d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I m t = d.ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I' m t := fun t =>
    d.tower_ideal_invariant_under_comap I I' (by rw [d.proj_zero_2]; exact hI) m t
  have h_special_derivation : ∀ t : ℕ, d.iterated_boundary_list E t = d.iterated_boundary_list E' t := fun t =>
    d.tower_list_ideal_invariant_under_comap E E' (by simp only [d.proj_zero_2]; exact hE) t
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [← hIc i]
    exact h.exists_mth_root_in_idele_group i hi
  · intro i hi
    rw [← hIc i]
    exact h.h_tower_cond i hi
  · exact h.boundary_chart_smooth_morphism
  · intro i hi
    rw [← h_special_derivation i]
    exact h.boundary_chart_satisfies_condition i hi

end scheme_tower

namespace ideal_sheaf_boundary_tower

theorem boundary_step_ideal_comap_eq (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (h_u_exists_4 : ideal_sheaf_power_condition T.base T.stratum_inclusion I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses) (hlift : subscheme_ideal_sheaf_extension_property.{u})
    (h_disjoint_surj_2 : tale_covering_condition T.stratum_inclusion E₀) (h_j_le_e : j < E₀.length)
    (exists_index_x : E₀[j] = T.boundary[j])
    (h_diag_approx : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j)
    (t : ℕ) (ht : t ≤ s.length) :
    inductive_step_data_ideal_sheaf_boundary_tower hres hno T j hj I₀ E₀ s hpr t := by
  induction t with
  | zero => exact base_case_ideal_condition hres hno T j hj I₀ E₀ s hpr h_disjoint_surj_2 h_j_le_e exists_index_x h_diag_approx
  | succ n ih =>
      exact inductive_step_data_ideal_sheaf_boundary_tower.computable_succ_computable_function_closure_5 (ih (Nat.le_of_succ_le ht)) h_u_exists_4 hm hV hlift (Nat.lt_of_succ_le ht)

theorem boundary_step_satisfies_predicate (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (h_u_exists_4 : ideal_sheaf_power_condition T.base T.stratum_inclusion I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses) (hlift : subscheme_ideal_sheaf_extension_property.{u})
    (h_disjoint_surj_2 : tale_covering_condition T.stratum_inclusion E₀) (h_j_le_e : j < E₀.length)
    (exists_index_x : E₀[j] = T.boundary[j])
    (h_diag_approx : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j) :
    (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).tower_conditions T.stratum_inclusion I₀ T.mult E₀ := by
  have hlen : (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).length = s.length :=
    boundary_subscheme_length_preserved hres hno T j hj I₀ E₀ s hpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    exact (boundary_step_ideal_comap_eq hres hno T j hj I₀ E₀ s hpr h_u_exists_4 hm hV hlift h_disjoint_surj_2 h_j_le_e exists_index_x h_diag_approx
      (i + 1) hi).divisibility_from_inductive_step i (Nat.lt_succ_self i)
  · intro i hi
    rw [hlen] at hi
    exact (boundary_step_ideal_comap_eq hres hno T j hj I₀ E₀ s hpr h_u_exists_4 hm hV hlift h_disjoint_surj_2 h_j_le_e exists_index_x h_diag_approx
      i (le_of_lt hi)).center_support_containment h_u_exists_4 hm hV hi
  · intro i hi
    rw [hlen] at hi
    exact smoothness_of_tower_centers hres hno T j hj I₀ E₀ s hpr i hi
  · intro i hi
    rw [hlen] at hi
    exact (boundary_step_ideal_comap_eq hres hno T j hj I₀ E₀ s hpr h_u_exists_4 hm hV hlift h_disjoint_surj_2 h_j_le_e exists_index_x h_diag_approx
      i (le_of_lt hi)).ideal_containment_without_ker hlift hi

theorem boundary_step_comap_recovery (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (h_u_exists_4 : ideal_sheaf_power_condition T.base T.stratum_inclusion I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses) (hlift : subscheme_ideal_sheaf_extension_property.{u})
    (h_disjoint_surj_2 : tale_covering_condition T.stratum_inclusion E₀) (h_j_le_e : j < E₀.length)
    (exists_index_x : E₀[j] = T.boundary[j])
    (h_diag_approx : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j)
    (t : ℕ) (ht : t ≤ s.length) :
    ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t).comap
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  (boundary_step_ideal_comap_eq hres hno T j hj I₀ E₀ s hpr h_u_exists_4 hm hV hlift h_disjoint_surj_2 h_j_le_e exists_index_x h_diag_approx
    t ht).comap_kernel_equals_ideal ht

private theorem ideal_construction_equals_ideal_field (T : torsion_data.{u}) :
    ideal_comap_identity T = T.ideal :=
  Scheme.IdealSheafData.comap_id T.ideal

theorem boundary_main_predicate
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (hlift : subscheme_ideal_sheaf_extension_property.{u})
    (T : torsion_data.{u}) (hV : T.good_hypotheses) [AlgebraicGeometry.IsNoetherian T.scheme]
    (ideal_sheaf_bounded : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (h_u_exists_4 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion],
      ideal_sheaf_power_condition T.base T.stratum_inclusion T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (ideal_ne_top : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤)
    (h_good_hypotheses_6 : (boundary_step_default T j hj).good_hypotheses)
    (s : (boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary := by
  have := hV.charZero
  have := hV.locally_finite_type_13
  have := hV.smooth
  have imag_part_bound : boundary_comap_identity T = T.boundary := boundary_comap_identity_eq_self T
  have h_ideal_vanishes : ideal_comap_identity T = T.ideal := ideal_construction_equals_ideal_field T
  have h_j_le_e : j < (boundary_comap_identity T).length := by rw [imag_part_bound]; exact hj
  have h_disjoint_surj_2 : tale_covering_condition T.stratum_inclusion (boundary_comap_identity T) := by rw [imag_part_bound]; exact hV.tale_covering_3
  have h_lt_length : ∀ h : j < (boundary_comap_identity T).length,
      (boundary_comap_identity T)[j]'h = T.boundary[j] := by
    rw [imag_part_bound]
    intro _
    rfl
  have take_length_eq : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  have h_diag_approx : List.take (T.boundary.length - 1) ((boundary_comap_identity T).eraseIdx j)
      = (boundary_comap_identity T).eraseIdx j := by
    rw [imag_part_bound, ← take_length_eq, List.take_length]
  have h_ring_hom_log_bound : ideal_sheaf_power_condition T.base T.stratum_inclusion (ideal_comap_identity T) T.mult := by
    rw [h_ideal_vanishes]; exact h_u_exists_4
  have main := boundary_step_satisfies_predicate hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr
    h_ring_hom_log_bound hV.one_le_mult h_good_hypotheses_6 hlift h_disjoint_surj_2 h_j_le_e (h_lt_length h_j_le_e) h_diag_approx
  exact scheme_tower.tower_conditions.induced_hom (by simp only [h_ideal_vanishes]) (by simp only [imag_part_bound]) main

theorem boundary_main_comap_recovery
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (hlift : subscheme_ideal_sheaf_extension_property.{u})
    (T : torsion_data.{u}) (hV : T.good_hypotheses) [AlgebraicGeometry.IsNoetherian T.scheme]
    (ideal_sheaf_bounded : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (h_u_exists_4 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion],
      ideal_sheaf_power_condition T.base T.stratum_inclusion T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (ideal_ne_top : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤)
    (h_good_hypotheses_6 : (boundary_step_default T j hj).good_hypotheses)
    (s : (boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (t : ℕ) (ht : t ≤ s.length) :
    ((boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
        T.ideal T.mult t).comap
      (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr t) = s.ideal t := by
  have := hV.charZero
  have := hV.locally_finite_type_13
  have := hV.smooth
  have imag_part_bound : boundary_comap_identity T = T.boundary := boundary_comap_identity_eq_self T
  have h_ideal_vanishes : ideal_comap_identity T = T.ideal := ideal_construction_equals_ideal_field T
  have h_j_le_e : j < (boundary_comap_identity T).length := by rw [imag_part_bound]; exact hj
  have h_disjoint_surj_2 : tale_covering_condition T.stratum_inclusion (boundary_comap_identity T) := by rw [imag_part_bound]; exact hV.tale_covering_3
  have h_lt_length : ∀ h : j < (boundary_comap_identity T).length,
      (boundary_comap_identity T)[j]'h = T.boundary[j] := by
    rw [imag_part_bound]
    intro _
    rfl
  have take_length_eq : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  have h_diag_approx : List.take (T.boundary.length - 1) ((boundary_comap_identity T).eraseIdx j)
      = (boundary_comap_identity T).eraseIdx j := by
    rw [imag_part_bound, ← take_length_eq, List.take_length]
  have h_ring_hom_log_bound : ideal_sheaf_power_condition T.base T.stratum_inclusion (ideal_comap_identity T) T.mult := by
    rw [h_ideal_vanishes]; exact h_u_exists_4
  have main := boundary_step_comap_recovery hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr
    h_ring_hom_log_bound hV.one_le_mult h_good_hypotheses_6 hlift h_disjoint_surj_2 h_j_le_e (h_lt_length h_j_le_e) h_diag_approx t ht
  have hc := scheme_tower.tower_ideal_invariant_under_comap
    (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr)
    (ideal_comap_identity T) T.ideal (by simp only [h_ideal_vanishes]) T.mult t
  rw [← hc]
  exact main

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
