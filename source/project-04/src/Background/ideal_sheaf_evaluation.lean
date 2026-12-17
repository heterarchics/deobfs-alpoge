import Mathlib
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.difference_ideal_sheaf
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.chart_restrict_ideal
import Background.ideal_sheaf_subscheme
import Background.ideal_sheaf_comap_support_3
import Background.index_erase_complement
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_localization_3
import Background.stalk_ideal_germ
import Background.ideal_sheaf_pullback
import Background.closed_immersion_pullback
import Background.boundary_divisor_smooth
import Background.diagram_sequence_construction
import Background.boundary_resolution
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.iterated_blowup_schemes
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_eval_boundary

private theorem mem_compl_iff_not_mem_closed {α : Type u} [TopologicalSpace α]
    (S : TopologicalSpace.Closeds α) (x : α) : x ∈ S.compl ↔ x ∉ S := Iff.rfl

private theorem ideal_sheaf_eval_top_is_top {Y : Scheme.{u}} (F : Y.IdealSheafData) :
    difference_ideal_sheaf F (⊤ : Y.IdealSheafData) = ⊤ := by
  have h := comap_ideal_le_ideal_sheaf_map (𝟙 Y) F (⊤ : Y.IdealSheafData)
  rw [difference_ideal_commutes_with_comap, Scheme.IdealSheafData.comap_id,
    Scheme.IdealSheafData.comap_id] at h
  exact top_le_iff.mp h

private theorem ideal_sheaf_product_eval {X : Scheme.{u}} (A B : X.IdealSheafData) (U : X.Opens) :
    ideal_sheaf_data_restrict (A * B) U = ideal_sheaf_data_restrict A U * ideal_sheaf_data_restrict B U :=
  Scheme.IdealSheafData.comap_mul A B U.ι

private theorem ideal_sheaf_eval_colon_distributes {X : Scheme.{u}} [IsLocallyNoetherian X]
    (Z D : X.IdealSheafData) (U : X.Opens) :
    ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism (𝟙 X) Z D) U =
      difference_ideal_sheaf (ideal_sheaf_data_restrict Z U) (ideal_sheaf_data_restrict D U) := by
  have h1 := pushforward_restrict_open (𝟙 X) Z D U
  have h2 := pushforward_restrict_composition U (𝟙 U.toScheme) Z D
  rw [Category.id_comp] at h2
  rw [h1, Category.comp_id, h2, difference_ideal_commutes_with_comap, Scheme.IdealSheafData.comap_id,
    Scheme.IdealSheafData.comap_id]

private theorem list_map_id_of_fixed_elements {α : Type u} (g : α → α) : ∀ l : List α,
    (∀ (i : ℕ) (h : i < l.length), g (l[i]'h) = l[i]'h) → l.map g = l
  | [], _ => rfl
  | a :: t, h => by
      have h0 : g a = a := h 0 (Nat.succ_pos _)
      have ht : t.map g = t :=
        list_map_id_of_fixed_elements g t (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))
      rw [List.map_cons, h0, ht]

private theorem list_erase_idx_map_id_away {α : Type u} (g : α → α) : ∀ (l : List α) (j : ℕ),
    (∀ (i : ℕ) (h : i < l.length), i ≠ j → g (l[i]'h) = l[i]'h) →
    (l.map g).eraseIdx j = l.eraseIdx j
  | [], _, _ => rfl
  | _ :: t, 0, h => by
      have ht : t.map g = t :=
        list_map_id_of_fixed_elements g t
          (fun i hi => h (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_ne_zero i))
      show t.map g = t
      exact ht
  | a :: t, (m + 1), h => by
      have h0 : g a = a := h 0 (Nat.succ_pos _) (Nat.succ_ne_zero m).symm
      have ht := list_erase_idx_map_id_away g t m
        (fun i hi hij => h (i + 1) (Nat.succ_lt_succ hi) (fun e => hij (by omega)))
      show g a :: (t.map g).eraseIdx m = a :: t.eraseIdx m
      rw [h0, ht]

theorem boundary_comap_colon_trivial (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) (i : ℕ) (hi : i < T.boundary.length) (hij : i ≠ j) :
    ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
        ((T.boundary.get ⟨i, hi⟩).comap (𝟙 T.scheme)) = T.boundary.get ⟨i, hi⟩ := by
  have := hV.noetherian_scheme_from_condition
  rw [Scheme.IdealSheafData.comap_id]
  refine ideal_sheaf_data_eq_of_pointwise_cover _ _ fun x => ?_
  by_cases hx : x ∈ (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support
  · obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
      boundary_divisor_local_chart_existence T hV j hj x hx
    refine ⟨U, hxU, ?_⟩
    rw [ideal_sheaf_eval_colon_distributes, hZU]
    cases hai : a i with
    | none =>
        rw [hnone i hi hai]
        exact ideal_sheaf_eval_top_is_top _
    | some t =>
        have product_valuation_bound_relation_valuation_construction : t ≠ b := by
          intro e
          apply hij
          refine hinj i j hi hj b ?_ hab
          rw [hai, e]
        have ht := hsome i hi t hai
        have integral_valued_implies_bounded_denominator : QuasiCompact
            (difference_morphism (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (T.boundary.get ⟨i, hi⟩)) :=
          difference_quasi_compact_noetherian _ _
        have norm_inv_two_rat_le_one := difference_quasi_compact_localize
          (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (T.boundary.get ⟨i, hi⟩) U
        rw [hZU, ht] at norm_inv_two_rat_le_one
        have := norm_inv_two_rat_le_one
        rw [ht]
        exact c.chart_cross_term_eq t b product_valuation_bound_relation_valuation_construction
  · refine ⟨(ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support.compl,
      (mem_compl_iff_not_mem_closed _ _).mpr hx, ?_⟩
    have hst := comap_eq_pointwise_off_support (𝟙 T.scheme)
      (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (T.boundary.get ⟨i, hi⟩)
      (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support.compl
      (fun y hy => by
        have h' : y ∉ (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support :=
          (mem_compl_iff_not_mem_closed _ y).mp hy
        simpa using h')
    rw [hst, Scheme.IdealSheafData.comap_id]

theorem boundary_colon_membership (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    ideal_sheaf_smooth_over_field T.stratum_inclusion (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) :=
  ⟨boundary_divisor_locally_principal T hV j hj, boundary_divisor_smooth_composition T hV j hj⟩

theorem boundary_colon_mul_eq_boundary (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
          ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme)) *
        ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj =
      T.boundary.get ⟨j, hj⟩ := by
  have := hV.noetherian_scheme_from_condition
  rw [Scheme.IdealSheafData.comap_id]
  refine ideal_sheaf_data_eq_of_pointwise_cover _ _ fun x => ?_
  by_cases hx : x ∈ (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support
  · obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
      boundary_divisor_local_chart_existence T hV j hj x hx
    refine ⟨U, hxU, ?_⟩
    have h_deriv_bound_6 := hsome j hj b hab
    have integral_valued_implies_bounded_denominator : QuasiCompact
        (difference_morphism (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (T.boundary.get ⟨j, hj⟩)) :=
      difference_quasi_compact_noetherian _ _
    have norm_inv_two_rat_le_one := difference_quasi_compact_localize
      (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (T.boundary.get ⟨j, hj⟩) U
    rw [hZU, h_deriv_bound_6] at norm_inv_two_rat_le_one
    have := norm_inv_two_rat_le_one
    rw [ideal_sheaf_product_eval, ideal_sheaf_eval_colon_distributes, hZU, h_deriv_bound_6,
      c.chart_diag_term_top b, Scheme.IdealSheafData.top_mul]
  · refine ⟨(ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support.compl,
      (mem_compl_iff_not_mem_closed _ _).mpr hx, ?_⟩
    have h_bound_44 : ideal_sheaf_data_restrict (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
        (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support.compl = ⊤ := by
      have h := modified_sheaf_is_top_pointwise_off_support (𝟙 T.scheme)
        (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support.compl
        (fun y hy => by
          have h' : y ∉ (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support :=
            (mem_compl_iff_not_mem_closed _ y).mp hy
          simpa using h')
      rwa [comap_identity_is_identity] at h
    have hst := comap_eq_pointwise_off_support (𝟙 T.scheme)
      (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (T.boundary.get ⟨j, hj⟩)
      (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support.compl
      (fun y hy => by
        have h' : y ∉ (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support :=
          (mem_compl_iff_not_mem_closed _ y).mp hy
        simpa using h')
    rw [ideal_sheaf_product_eval, hst, Scheme.IdealSheafData.comap_id, h_bound_44,
      Scheme.IdealSheafData.mul_top]

theorem boundary_colon_support_disjoint (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    Disjoint
      ((ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
          ((T.boundary.get ⟨j, hj⟩).comap (𝟙 T.scheme))).support : Set ↥T.scheme)
      (((ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme)) := by
  have := hV.noetherian_scheme_from_condition
  rw [Scheme.IdealSheafData.comap_id, Set.disjoint_right]
  intro x hx
  obtain ⟨U, hxU, n, c, a, b, hab, hnone, hsome, hinj, hZU⟩ :=
    boundary_divisor_local_chart_existence T hV j hj x hx
  have h_deriv_bound_6 := hsome j hj b hab
  have integral_valued_implies_bounded_denominator : QuasiCompact
      (difference_morphism (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (T.boundary.get ⟨j, hj⟩)) :=
    difference_quasi_compact_noetherian _ _
  have norm_inv_two_rat_le_one := difference_quasi_compact_localize
    (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (T.boundary.get ⟨j, hj⟩) U
  rw [hZU, h_deriv_bound_6] at norm_inv_two_rat_le_one
  have := norm_inv_two_rat_le_one
  have hres : ideal_sheaf_data_restrict (ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
      (T.boundary.get ⟨j, hj⟩)) U = ⊤ := by
    rw [ideal_sheaf_eval_colon_distributes, hZU, h_deriv_bound_6]
    exact c.chart_diag_term_top b
  exact support_avoid_open_with_trivial_ideal _ U hres x hxU

theorem erase_idx_take_eq_erase_idx (T : torsion_data.{u}) (hV : T.good_hypotheses) (j : ℕ)
    (hj : j < T.boundary.length) :
    ((ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj).eraseIdx j).take (T.boundary.length - 1) =
      T.boundary.eraseIdx j := by
  have hlist : (T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
        (ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) =
      T.boundary.map (fun D =>
        ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (D.comap (𝟙 T.scheme))) := by
    simp only [List.map_map, Function.comp_def]
  have key := list_erase_idx_map_id_away
    (fun D : T.scheme.IdealSheafData =>
      ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (D.comap (𝟙 T.scheme)))
    T.boundary j
    (fun i h hij => boundary_comap_colon_trivial T hV j hj i h hij)
  have hlen : j < (T.boundary.map (fun D =>
      ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
        (D.comap (𝟙 T.scheme)))).length := by
    simpa using hj
  show ((((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
        (ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))) ++
      [ideal_sheaf_data_comap (𝟙 T.scheme) (ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)]).eraseIdx j).take
      (T.boundary.length - 1) = T.boundary.eraseIdx j
  rw [hlist, List.eraseIdx_append_of_lt_length hlen, key]
  exact List.take_left' (List.length_eraseIdx_of_lt hj)

theorem comap_erase_idx_eq_comap_erase (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (j : ℕ) (hj : j < T.boundary.length) :
    tale_covering_condition ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion)
      ((((ideal_sheaf_boundary_tower.restricted_boundary_at_j T j hj).eraseIdx j).take (T.boundary.length - 1)).map
        fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) := by
  rw [erase_idx_take_eq_erase_idx T hV j hj]
  exact well_behaved_ideal_sheaf_data_erase_eq T.stratum_inclusion T.boundary hV.tale_covering_3 j hj
    (T.boundary.get ⟨j, hj⟩) rfl

end ideal_sheaf_eval_boundary

end ideal_sheaf_smooth_resolution

end
