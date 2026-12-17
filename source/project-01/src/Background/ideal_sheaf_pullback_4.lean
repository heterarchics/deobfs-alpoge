import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.variable_ideal_rees_algebra
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.ideal_sheaf_jacobian_2
import Background.scheme_tower_limits
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_power_iteration
import Background.kaehler_differential_scheme
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.scheme_cover_splicing
import Background.diagram_iso_extension
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_pullback_tower
import Background.smooth_chain_reindex
import Background.ideal_sheaf_pullback_iso
import Background.etale_ideal_chain_extension
import Background.etale_ideal_sheaf_pushforward
import Background.tale_cover_tower_order
import Background.divisor_cover_construction
import Background.filtration_boundary_separation
import Background.ideal_sheaf_support_3
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.thomassen_char_ideal_support
import Background.resolution_singularity_inductive
import Background.tower_morphism_descent
import Background.ideal_sheaf_congruence
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.ideal_sheaf_stratification
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

theorem ideal_sheaf_comap_commutes_with_smooth_morphism (k : Type u) [Field k] {P Y : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ) :
    iterate_ideal_sheaf_op k (g ≫ p) (A.comap g) μ = (iterate_ideal_sheaf_op k p A μ).comap g := by
  unfold iterate_ideal_sheaf_op
  exact smooth_rank_stratification_comap k p g (μ - 1) A

private theorem ideal_sheaf_comap_open_restriction {P Y : Scheme.{u}} (g : Y ⟶ P) (J : P.IdealSheafData)
    (U : P.Opens) (V : Y.Opens) (hVU : V ≤ (TopologicalSpace.Opens.map g.base).obj U) :
    ideal_sheaf_data_restrict (J.comap g) V =
      (ideal_sheaf_data_restrict J U).comap (Y.homOfLE hVU ≫ morphismRestrict g U) := by
  have key : V.ι ≫ g = (Y.homOfLE hVU ≫ morphismRestrict g U) ≫ U.ι := by
    rw [Category.assoc, AlgebraicGeometry.morphismRestrict_ι, ← Category.assoc,
      AlgebraicGeometry.Scheme.homOfLE_ι]
  unfold ideal_sheaf_smooth_resolution.ideal_sheaf_data_restrict
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, key]

private theorem etale_morphism_chart_compatibility {k : Type u} [Field k] {P Y : Scheme.{u}}
    {p : P ⟶ Spec (CommRingCat.of k)} (g : Y ⟶ P) [AlgebraicGeometry.Etale g]
    {U : P.Opens} {V : Y.Opens} (hVU : V ≤ (TopologicalSpace.Opens.map g.base).obj U) {n : ℕ}
    (c : tale_chart_data p U n) (j : Fin n) :
    ((tale_chart_data.pullback_chart_data_ideal_sheaf_smooth_resolution g c).flatness_restrict hVU).pullback_ideal {j} =
      (c.pullback_ideal {j}).comap (Y.homOfLE hVU ≫ morphismRestrict g U) := by
  unfold ideal_sheaf_smooth_resolution.tale_chart_data.pullback_ideal
  simp [tale_chart_data.tale_chart_restrict_map_eq, tale_chart_data.pullback_chart_data_map_simp]

theorem ideal_sheaf_local_covering_condition.preserved_under_etale_pullback (k : Type u) [Field k] [CharZero k]
    {P Y : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p]
    (g : Y ⟶ P) [AlgebraicGeometry.Etale g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A H : P.IdealSheafData) (μ : ℕ)
    (h : ideal_sheaf_local_covering_condition k p A μ H) :
    ideal_sheaf_local_covering_condition k (g ≫ p) (A.comap g) μ (H.comap g) := by
  rw [ideal_sheaf_local_covering_iff] at h ⊢
  intro y
  obtain ⟨U, h_affine_open_5, hyU, p_j_eq_two_false⟩ := h (g.base y)
  have y_in_mapped_open : y ∈ (TopologicalSpace.Opens.map g.base).obj U := hyU
  obtain ⟨V, h_affine_open_4, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset y_in_mapped_open
  refine ⟨V, h_affine_open_4, hyV, ?_⟩
  rcases p_j_eq_two_false with ⟨hdisj, htop⟩ | ⟨n, c, j, hypothesis_name, unitary_inverse_product⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rw [smooth_comap_ideal_sheaf_sing_locus_pullback k p g A μ, Set.disjoint_left]
      intro a ha vars_subset_v
      have ha' : g.base a ∈ ideal_sheaf_vanishing_set A μ := ha
      exact Set.disjoint_left.mp hdisj ha' (hVU vars_subset_v)
    · rw [ideal_sheaf_comap_open_restriction g H U V hVU, htop, Scheme.IdealSheafData.comap_top]
  · refine Or.inr ⟨n, (tale_chart_data.pullback_chart_data_ideal_sheaf_smooth_resolution g c).flatness_restrict hVU, j, ?_, ?_⟩
    · rw [ideal_sheaf_comap_open_restriction g H U V hVU, hypothesis_name, etale_morphism_chart_compatibility g hVU c j]
    · refine (cover_element_bounded_iff_inequality _ _ _ _ _ j).mpr ?_
      rw [ideal_sheaf_comap_commutes_with_smooth_morphism k p g A μ,
        ideal_sheaf_comap_open_restriction g (iterate_ideal_sheaf_op k p A μ) U V hVU,
        etale_morphism_chart_compatibility g hVU c j]
      exact Scheme.IdealSheafData.comap_mono _ ((cover_element_bounded_iff_inequality _ _ _ _ c j).mp unitary_inverse_product)

namespace boundary_resolution_invariance

def prop_statement_boundary_resolution_invariance_2 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ → ideal_sheaf_bounded_and_nonvanishing A μ →
      ideal_sheaf_convergence_condition k p (optimal_ideal_sheaf k p A μ) (factorial_times_lcm μ)

def prop_statement_boundary_resolution_invariance_3 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (Y : Scheme.{u}) (g : Y ⟶ P) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.LocallyOfFiniteType (g ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ), 1 ≤ μ →
      ∀ H : P.IdealSheafData, ideal_sheaf_local_covering_condition k p A μ H →
        ideal_sheaf_local_covering_condition k (g ≫ p) (A.comap g) μ (H.comap g)

theorem locally_noetherian_in_tower (h_resolution_hyp : inductive_hypothesis_for_resolution.{u}) (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary) :
    ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i) := by
  intro i hi
  have infimum_bound : AlgebraicGeometry.IsNoetherian (s.to_ideal_sheaf_data.blowup_sequence_term i) :=
    tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hV s.to_ideal_sheaf_data i
      (s.length_le_underlying hi)
  show AlgebraicGeometry.IsLocallyNoetherian (s.to_ideal_sheaf_data.blowup_sequence_term i)
  infer_instance

theorem holds_boundary_resolution_invariance (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion)) :
    (atlas_tower_lift_construction.extend_scheme_def S s hft ([] : List (s.obj s.length).IdealSheafData) 0).good_hypotheses := by
  refine stratification_ideal_multiplicity.validity_preserved_under_construction h_nonzero_points_sum S hV s hft [] 0 ?_
  have h_pos_zero_two : (S.step_three s.to_ideal_sheaf_data s.length).good_hypotheses :=
    torsion_data.good_hypotheses.step_three generic_freeness_condition_holds hV s.to_ideal_sheaf_data s.length
      (s.length_le_underlying (le_refl s.length))
  have h := h_pos_zero_two.tale_covering_3
  rw [torsion_data.tower_succ_eq, torsion_data.tower_succ_boundary_eq,
    tower_with_ideal_data.composed_projection_unfold, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_proj_eq] at h
  exact h

theorem boundary_take_zero_disjoint (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary) :
    ∀ D ∈ (s.boundary s.length).take 0,
      ideal_sheaf_vanishing_set (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
  intro D hD
  simp at hD

private theorem list_take_element_indexed {α : Type*} :
    ∀ (L : List α) (n : ℕ) (D : α), D ∈ L.take n →
      ∃ i, ∃ hi : i < L.length, i < n ∧ L.get ⟨i, hi⟩ = D := by
  intro L
  induction L with
  | nil =>
    intro n D hD
    simp at hD
  | cons a t ih =>
    intro n D hD
    cases n with
    | zero => simp at hD
    | succ m =>
      have hD' : D ∈ a :: t.take m := hD
      rcases List.mem_cons.mp hD' with rfl | size_l_bound
      · exact ⟨0, by simp, Nat.succ_pos m, rfl⟩
      · obtain ⟨i, hi, opaque_X_property_from_group_data, exists_index_x⟩ := ih m D size_l_bound
        exact ⟨i + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ opaque_X_property_from_group_data, exists_index_x⟩

theorem boundary_take_n_disjoint_support (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary) (n : ℕ)
    (h : stratification_ideal_multiplicity.boundary_separation_condition S s n) :
    ∀ D ∈ (s.boundary s.length).take n,
      ideal_sheaf_vanishing_set (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
  intro D hD
  obtain ⟨i, hi, opaque_X_property_from_group_data, exists_index_x⟩ := list_take_element_indexed (s.boundary s.length) n D hD
  have key := h i opaque_X_property_from_group_data hi
  rw [exists_index_x] at key
  exact key

theorem boundary_index_bound_boundary_resolution_invariance (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary) (j : ℕ)
    (hj : j < S.boundary.length) :
    j < (([] : List (s.obj s.length).IdealSheafData) ++ (s.boundary s.length).drop 0).length := by
  have h1 : s.iterated_boundary_list S.boundary s.length = s.boundary s.length :=
    deformation_data_ideal_sheaf_smooth_resolution.tower_boundary_eq_pullback s s.length le_rfl
  have h2 : s.iterated_boundary_list S.boundary s.length
      = S.boundary.map (s.toscheme_tower.induced_hom s.length) ++
        s.iterated_boundary_list ([] : List S.scheme.IdealSheafData) s.length :=
    scheme_tower.decomposition_tower_diagram_isomorphism s.toscheme_tower S.boundary s.length
  have h5 : S.boundary.length ≤ (s.boundary s.length).length := by
    rw [← h1, h2]
    simp only [List.length_append, List.length_map]
    omega
  simp only [List.nil_append, List.drop_zero]
  omega

theorem ideal_multiplicity_preserved_under_smooth_pullback (S : torsion_data.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    [AlgebraicGeometry.Smooth q] (hV : S.good_hypotheses)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞)) :
    ∀ x : ↥(stratification_lift_construction.reindex_morphism S q).scheme,
      ideal_sheaf_order (stratification_lift_construction.reindex_morphism S q).ideal x ≤ (((stratification_lift_construction.reindex_morphism S q).mult : ℕ) : ℕ∞) := by
  have : CharZero S.base := hV.charZero
  have : AlgebraicGeometry.Smooth S.stratum_inclusion := hV.smooth
  intro x
  have h : ideal_sheaf_order (S.ideal.comap q) x = ideal_sheaf_order S.ideal (q x) :=
    smooth_comap_ideal_sheaf_stalk_eq S.base S.stratum_inclusion q S.ideal x
  exact le_trans (le_of_eq h) (hO (q x))

abbrev boundary_chain_at_index (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (S : torsion_data.{u}) (n : ℕ) :
    deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary :=
  divisor_cover_construction.recursive_boundary_sequence hinv T (fun S' _ i => A i S') S n

theorem boundary_sequence_satisfaction (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (wronskian_vanishing_membership : P T.dim) (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞)) (h_dim_eq_sd : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData) (hH : tale_covering_condition S.stratum_inclusion [H])
    (j : ℕ) (hj : j ≤ S.boundary.length) :
    stratification_ideal_multiplicity.valid_filtration_with_ideal_data S H (boundary_chain_at_index hinv T A S j) j := by
  revert hj
  induction j with
  | zero =>
      intro _
      show stratification_ideal_multiplicity.valid_filtration_with_ideal_data S H (boundary_chain_at_index hinv T A S 0) 0
      have h0 : boundary_chain_at_index hinv T A S 0
          = trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary :=
        atlas_tower_lift_construction.iterate_zero_eq hinv T (fun S' _ i => A i S') S
      have h1 : (boundary_chain_at_index hinv T A S 0).toscheme_tower = scheme_tower.empty S.scheme :=
        Eq.trans
          (congrArg
            (fun s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary => s.toscheme_tower) h0)
          (empty_tower_base_case S.stratum_inclusion S.ideal S.mult S.boundary)
      have hlen : (boundary_chain_at_index hinv T A S 0).length = 0 :=
        Eq.trans (congrArg (fun d : scheme_tower S.scheme => d.length) h1)
          (scheme_tower.empty_cover_length_zero S.scheme)
      refine And.intro ?_ (And.intro ?_ ?_)
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · intro i hi
        exact absurd hi (by omega)
      · exact stratification_ideal_multiplicity.first_projection_preserves_property S (boundary_chain_at_index hinv T A S 0) H hH
  | succ n ih =>
      intro hj
      show stratification_ideal_multiplicity.valid_filtration_with_ideal_data S H (boundary_chain_at_index hinv T A S (n + 1)) (n + 1)
      have hjn : n < S.boundary.length := Nat.lt_of_succ_le hj
      have key : stratification_ideal_multiplicity.valid_filtration_with_ideal_data S H
          (divisor_cover_construction.conditional_resolution_step hinv T (fun S' _ i => A i S') S
            (boundary_chain_at_index hinv T A S n) [] 0 n) (n + 1) :=
        stratification_ideal_multiplicity.main_extension_preserves_property h_nonzero_points_sum hinv P hmono A B hspec T wronskian_vanishing_membership S hV hO
          h_dim_eq_sd H hH (boundary_chain_at_index hinv T A S n) n hjn (ih (Nat.le_of_succ_le hj))
      have reduce_polynomial_identity_to_S : boundary_chain_at_index hinv T A S (n + 1)
          = divisor_cover_construction.conditional_resolution_step hinv T (fun S' _ i => A i S') S
              (boundary_chain_at_index hinv T A S n) [] 0 n :=
        atlas_tower_lift_construction.iterate_succ_eq hinv T (fun S' _ i => A i S') S n
      rw [reduce_polynomial_identity_to_S]
      exact key

private theorem empty_boundary_compatibility {X' X : Scheme.{u}} (g : X' ⟶ X)
    (t : blowup_sequence X') (s : blowup_sequence X) (ht : t.length = 0) (hs : s.length = 0) :
    morphism_respects_complexes g t s :=
  morphism_of_tower_data.tower_morphism_implies
    { comp := fun i hi =>
        eqToHom (congrArg t.blowup_sequence_term (by omega : i = 0)) ≫ t.isoZero.hom ≫ g ≫ s.isoZero.inv ≫
          eqToHom (congrArg s.blowup_sequence_term (by omega : (0 : ℕ) = i))
      comp_zero := by simp
      pullback := fun i hi => absurd hi (by omega)
      length_eq := by rw [ht, hs]
      center_eq := fun i hi => absurd hi (by omega) }

private theorem boundary_sequence_zero_length_empty (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (S : torsion_data.{u}) :
    (boundary_chain_at_index hinv T A S 0).to_ideal_sheaf_data.toblowup_sequence.length = 0 := by
  have h0 : boundary_chain_at_index hinv T A S 0 = trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary :=
    atlas_tower_lift_construction.iterate_zero_eq hinv T (fun S' _ i => A i S') S
  have h1 : (boundary_chain_at_index hinv T A S 0).toscheme_tower = scheme_tower.empty S.scheme :=
    Eq.trans
      (congrArg
        (fun s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary => s.toscheme_tower) h0)
      (empty_tower_base_case S.stratum_inclusion S.ideal S.mult S.boundary)
  have hlen : (boundary_chain_at_index hinv T A S 0).length = 0 :=
    Eq.trans (congrArg (fun d : scheme_tower S.scheme => d.length) h1)
      (scheme_tower.empty_cover_length_zero S.scheme)
  exact hlen

private theorem resolution_dim_bounded_by_base (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (S : torsion_data.{u})
    (hV : S.good_hypotheses) (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).dim ≤ S.dim := by
  have h : scheme_dim (s.to_ideal_sheaf_data.blowup_sequence_term s.length) ≤ S.dim :=
    h_nonzero_points_sum.resolution_hypothesis_5 S hV s.to_ideal_sheaf_data s.length
      (s.length_le_underlying (le_refl s.length))
  show scheme_dim (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).scheme ≤ S.dim
  rw [atlas_tower_lift_construction.extend_scheme_obj_eq]
  exact h

private theorem smooth_pullback_boundary_length_preserved (S : torsion_data.{u}) {X' : Scheme.{u}}
    (g : X' ⟶ S.scheme) : (stratification_lift_construction.reindex_morphism S g).boundary.length = S.boundary.length := by
  show (List.map (fun D : S.scheme.IdealSheafData => D.comap g) S.boundary).length
      = S.boundary.length
  simp

private theorem pullback_boundary_is_comap (U : torsion_data.{u}) {Y : Scheme.{u}}
    (qq : Y ⟶ Spec (CommRingCat.of U.base)) (h : Y ⟶ U.scheme)
    (L : List U.scheme.IdealSheafData) (hL : U.boundary = L) :
    (U.pullback_structure Y qq h).boundary = L.map (fun derivation_structure_standard_etale_charts => derivation_structure_standard_etale_charts.comap h) := by
  subst hL
  rfl

private theorem pullback_preserves_boundary_resolution_invariance (U : torsion_data.{u}) (hU : U.good_hypotheses)
    (L : List U.scheme.IdealSheafData) (hL : U.boundary = L) : (U.set_boundary L).good_hypotheses := by
  subst hL
  exact hU

private theorem empty_boundary_result_length_zero {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData)
    (b : blowup_sequence X) (h : (scheme_tower.to_diagram b).tower_conditions p I m E) (hb : b.length = 0) :
    ((scheme_tower.to_diagram b).build_tower_object p I m E h).length = 0 := hb

private theorem ideal_multiplicity_from (T : torsion_data.{u}) (h : T.multiplicity_bound_torsion_data_pullback_tower) :
    ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞) := h

private theorem ideal_sheaf_data_transfer_to_resolution (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (E : (s.obj s.length).IdealSheafData)
    (inst : AlgebraicGeometry.LocallyOfFiniteType
      (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).stratum_inclusion)
    (h : @ideal_sheaf_local_covering_condition S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.stratum_inclusion) hft (stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction S s hft) (factorial_times_lcm S.mult) E) :
    @ideal_sheaf_local_covering_condition (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).base
      (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).instField
      (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).scheme
      (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).stratum_inclusion inst
      (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).ideal
      (atlas_tower_lift_construction.extend_scheme_def S s hft extra keep).mult E := h

private theorem ideal_sheaf_data_for_boundary_object (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (S : torsion_data.{u})
    (hV : S.good_hypotheses) (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞))
    (lattice_reindexing_linear_maps : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion],
      ideal_sheaf_local_covering_condition S.base S.stratum_inclusion S.ideal S.mult lattice_reindexing_linear_maps)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion)) :
    @ideal_sheaf_local_covering_condition S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.stratum_inclusion) hft (stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction S s hft) (factorial_times_lcm S.mult)
      (divisor_cover_construction.final_ideal_sheaf_data s lattice_reindexing_linear_maps) := by
  have := hV.charZero
  have := hV.smooth
  have := hV.locally_finite_type_13
  have := stratification_ideal_multiplicity.smooth_3 h_nonzero_points_sum S hV s s.length (le_refl s.length)
  have := hft
  have h1 : ideal_sheaf_local_covering_condition S.base (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length)
      S.mult (divisor_cover_construction.iterate_ideal_sheaf_along_sequence s lattice_reindexing_linear_maps s.length) :=
    boundary_chain_ideal_sheaf_data_step h_nonzero_points_sum S hV hO lattice_reindexing_linear_maps hH s s.length (le_refl s.length)
  rw [stratification_lift_construction.terminal_ideal_sheaf_data_unfold, divisor_cover_construction.final_ideal_sheaf_data_unfold]
  exact stratification_ideal_multiplicity.transfer_ideal_property_stratification_ideal_multiplicity h_nonzero_points_sum S.base
    (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult hV.one_le_mult
    (fun x => stratification_lift_construction.ideal_bound_preserved_along_sequence h_nonzero_points_sum S hV hO s x)
    (divisor_cover_construction.iterate_ideal_sheaf_along_sequence s lattice_reindexing_linear_maps s.length) h1

private theorem ideal_sheaf_data_smooth_pullback (h_sieve_bound_4 : prop_statement_boundary_resolution_invariance_3.{u})
    (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (S : torsion_data.{u}) (hV : S.good_hypotheses)
    {X' : Scheme.{u}} (g : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth g]
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (t : deformation_data_ideal_sheaf_smooth_resolution (stratification_lift_construction.reindex_morphism S g).stratum_inclusion (stratification_lift_construction.reindex_morphism S g).ideal
      (stratification_lift_construction.reindex_morphism S g).mult (stratification_lift_construction.reindex_morphism S g).boundary)
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (locally_finite_type_9 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (h_locally_finite_type_8 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (stratification_lift_construction.reindex_morphism S g).stratum_inclusion))
    (lattice_reindexing_linear_maps : (s.obj s.length).IdealSheafData)
    (h : @ideal_sheaf_local_covering_condition S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.stratum_inclusion) locally_finite_type_9 (stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction S s locally_finite_type_9) (factorial_times_lcm S.mult) lattice_reindexing_linear_maps)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).good_hypotheses) :
    @ideal_sheaf_local_covering_condition (stratification_lift_construction.reindex_morphism S g).base (stratification_lift_construction.reindex_morphism S g).instField
      (t.obj t.length) (t.proj t.length ≫ (stratification_lift_construction.reindex_morphism S g).stratum_inclusion) h_locally_finite_type_8
      (stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction (stratification_lift_construction.reindex_morphism S g) t h_locally_finite_type_8)
      (factorial_times_lcm (stratification_lift_construction.reindex_morphism S g).mult) (lattice_reindexing_linear_maps.comap D.top_stratum_inclusion) := by
  have := hV.charZero
  have := stratification_ideal_multiplicity.smooth_3 h_nonzero_points_sum S hV s s.length (le_refl s.length)
  have := locally_finite_type_9
  have eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth (stratification_lift_construction.chain_terminal_morphism S g s t D) :=
    stratification_lift_construction.lift_smooth S g s t D
  have fg_eq_t : AlgebraicGeometry.LocallyOfFiniteType
      (stratification_lift_construction.chain_terminal_morphism S g s t D ≫ (s.proj s.length ≫ S.stratum_inclusion)) := by
    rw [stratification_lift_construction.lift_commutes_with_projection_to_S_alt S g s t D]
    exact h_locally_finite_type_8
  have key := h_sieve_bound_4 S.base (s.obj s.length) (s.proj s.length ≫ S.stratum_inclusion) (t.obj t.length)
    (stratification_lift_construction.chain_terminal_morphism S g s t D) (stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction S s locally_finite_type_9) (factorial_times_lcm S.mult)
    (mult_positive S.mult) lattice_reindexing_linear_maps h
  exact @ideal_sheaf_data_congruence S.base S.instField (t.obj t.length)
    (stratification_lift_construction.chain_terminal_morphism S g s t D ≫ (s.proj s.length ≫ S.stratum_inclusion))
    (t.proj t.length ≫ (stratification_lift_construction.reindex_morphism S g).stratum_inclusion) fg_eq_t h_locally_finite_type_8
    ((stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction S s locally_finite_type_9).comap (stratification_lift_construction.chain_terminal_morphism S g s t D))
    (stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction (stratification_lift_construction.reindex_morphism S g) t h_locally_finite_type_8)
    (lattice_reindexing_linear_maps.comap (stratification_lift_construction.chain_terminal_morphism S g s t D)) (lattice_reindexing_linear_maps.comap (stratification_lift_construction.chain_terminal_morphism S g s t D))
    (factorial_times_lcm S.mult)
    (stratification_lift_construction.lift_commutes_with_projection_to_S_alt S g s t D)
    (stratification_lift_construction.comap_commutes_with_base_change S g s t D locally_finite_type_9 h_locally_finite_type_8 extra keep hVc) rfl key

private theorem resolution_under_smooth_flat_pullback (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u})
    (S : torsion_data.{u}) {X' : Scheme.{u}} (g : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] (hV' : (stratification_lift_construction.reindex_morphism S g).good_hypotheses)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (t : deformation_data_ideal_sheaf_smooth_resolution (stratification_lift_construction.reindex_morphism S g).stratum_inclusion (stratification_lift_construction.reindex_morphism S g).ideal
      (stratification_lift_construction.reindex_morphism S g).mult (stratification_lift_construction.reindex_morphism S g).boundary)
    (D : morphism_of_tower_data g t.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)
    (h_family_bound_2 : ∀ i ≤ s.length, AlgebraicGeometry.IsLocallyNoetherian (s.obj i))
    (aeval_cone_gen_resultant : ∀ i ≤ t.length, AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (locally_finite_type_9 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (h_locally_finite_type_8 : AlgebraicGeometry.LocallyOfFiniteType
      (t.proj t.length ≫ (stratification_lift_construction.reindex_morphism S g).stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).good_hypotheses) :
    (atlas_tower_lift_construction.extend_scheme_def (stratification_lift_construction.reindex_morphism S g) t h_locally_finite_type_8
      (stratification_lift_construction.map_ideal_sheaf_data_comap S g s t D extra) keep).good_hypotheses := by
  have eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth (stratification_lift_construction.chain_terminal_morphism S g s t D) :=
    stratification_lift_construction.lift_smooth S g s t D
  have h_pos_zero_two : ((stratification_lift_construction.reindex_morphism S g).step_three t.to_ideal_sheaf_data t.length).good_hypotheses :=
    torsion_data.good_hypotheses.step_three generic_freeness_condition_holds hV' t.to_ideal_sheaf_data t.length
      (t.length_le_underlying (le_refl t.length))
  have field_access := h_pos_zero_two.quasi_compact_hyp
  rw [torsion_data.tower_succ_eq, tower_with_ideal_data.composed_projection_unfold,
    deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_proj_eq] at field_access
  have h_quasi_compact : AlgebraicGeometry.QuasiCompact
      (stratification_lift_construction.chain_terminal_morphism S g s t D ≫ (s.proj s.length ≫ S.stratum_inclusion)) := by
    rw [stratification_lift_construction.lift_commutes_with_projection_to_S_alt S g s t D]
    exact field_access
  have hpb := @inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.ih_2 opaque_X_property_from_group_data
    (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep) hVc (t.obj t.length)
    (stratification_lift_construction.chain_terminal_morphism S g s t D ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion)
    (stratification_lift_construction.chain_terminal_morphism S g s t D) eval_homogeneous_scaling_integral_nullstellensatz h_quasi_compact rfl
  have h_pullback_3 : ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).pullback_structure (t.obj t.length)
      (stratification_lift_construction.chain_terminal_morphism S g s t D ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion)
      (stratification_lift_construction.chain_terminal_morphism S g s t D)).boundary
      = (extra ++ (s.boundary s.length).drop keep).map
          (fun derivation_structure_standard_etale_charts => derivation_structure_standard_etale_charts.comap (stratification_lift_construction.chain_terminal_morphism S g s t D)) :=
    pullback_boundary_is_comap (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep)
      (stratification_lift_construction.chain_terminal_morphism S g s t D ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion)
      (stratification_lift_construction.chain_terminal_morphism S g s t D) _
      (atlas_tower_lift_construction.extend_scheme_boundary_eq S s locally_finite_type_9 extra keep)
  have h_boundary_map : (extra ++ (s.boundary s.length).drop keep).map
        (fun derivation_structure_standard_etale_charts => derivation_structure_standard_etale_charts.comap (stratification_lift_construction.chain_terminal_morphism S g s t D))
      = stratification_lift_construction.map_ideal_sheaf_data_comap S g s t D extra ++ (t.boundary t.length).drop keep := by
    rw [List.map_append, List.map_drop, stratification_lift_construction.boundary_top_eq_comap S g s t D h_family_bound_2 aeval_cone_gen_resultant]
  rw [← stratification_lift_construction.boundary_preserved_under_base_change S g s t D locally_finite_type_9 h_locally_finite_type_8 extra keep hVc]
  exact pullback_preserves_boundary_resolution_invariance _ hpb _ (h_pullback_3.trans h_boundary_map)

private theorem resolution_invariance_under_ideal_choice (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u}) (h_one_le_mul : prop_statement_boundary_resolution_invariance_2.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (wronskian_vanishing_membership : P T.dim) (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞)) (h_dim_eq_sd : S.dim ≤ T.dim)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (keep : ℕ) (weighted_finsupp_sum_def E2 : (s.obj s.length).IdealSheafData)
    (hV1 : (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).good_hypotheses)
    (hV2 : (atlas_tower_lift_construction.extend_scheme_def S s hft [E2] keep).good_hypotheses)
    (hR1 : @ideal_sheaf_local_covering_condition S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.stratum_inclusion) hft (stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction S s hft) (factorial_times_lcm S.mult) weighted_finsupp_sum_def)
    (valuation_compat : @ideal_sheaf_local_covering_condition S.base S.instField (s.obj s.length)
      (s.proj s.length ≫ S.stratum_inclusion) hft (stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction S s hft) (factorial_times_lcm S.mult) E2)
    (hsep : ∀ derivation_structure_standard_etale_charts ∈ (s.boundary s.length).take keep,
      ideal_sheaf_vanishing_set (s.ideal s.length) S.mult ∩ (derivation_structure_standard_etale_charts.support : Set ↥(s.obj s.length)) = ∅) :
    (divisor_cover_construction.conditional_resolution_step hinv T (fun S' _ i => A i S') S s [weighted_finsupp_sum_def] keep
        0).to_ideal_sheaf_data.toblowup_sequence.filtration_isomorphic
      (divisor_cover_construction.conditional_resolution_step hinv T (fun S' _ i => A i S') S s [E2] keep
        0).to_ideal_sheaf_data.toblowup_sequence := by
  classical
  have a_ge_one : (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).dim ≤ T.dim :=
    le_trans (resolution_dim_bounded_by_base h_nonzero_points_sum S hV s hft [weighted_finsupp_sum_def] keep) h_dim_eq_sd
  have h_endomorphism_preserves_filtration : (atlas_tower_lift_construction.extend_scheme_def S s hft [E2] keep).dim ≤ T.dim :=
    le_trans (resolution_dim_bounded_by_base h_nonzero_points_sum S hV s hft [E2] keep) h_dim_eq_sd
  have hj1 : 0 < ([weighted_finsupp_sum_def] ++ (s.boundary s.length).drop keep).length := by simp
  have hj2 : 0 < ([E2] ++ (s.boundary s.length).drop keep).length := by simp
  obtain ⟨lift_result_3, hc1, -⟩ := stratification_lift_construction.recursive_step_with_extension h_nonzero_points_sum hinv T P A B 0 (hspec 0)
    (fun S' _ i => A i S') (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [weighted_finsupp_sum_def] keep hft a_ge_one
    (hmono _ _ a_ge_one wronskian_vanishing_membership) hV1 hj1 hsep
  obtain ⟨h_eq2_2, norm_inv_two_complex_le_one, -⟩ := stratification_lift_construction.recursive_step_with_extension h_nonzero_points_sum hinv T P A B 0 (hspec 0)
    (fun S' _ i => A i S') (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [E2] keep hft h_endomorphism_preserves_filtration
    (hmono _ _ h_endomorphism_preserves_filtration wronskian_vanishing_membership) hV2 hj2 hsep
  rw [hc1, norm_inv_two_complex_le_one]
  by_cases kernel_nonzero : (ideal_sheaf_vanishing_set (s.ideal s.length) S.mult).Nonempty
  · have := hV.charZero
    have := stratification_ideal_multiplicity.smooth_3 h_nonzero_points_sum S hV s s.length (le_refl s.length)
    have := hft
    have hmax : ideal_sheaf_bounded_and_nonvanishing (s.ideal s.length) S.mult :=
      stratification_lift_construction.ideal_maximal_at_stage h_nonzero_points_sum S hV hO s kernel_nonzero
    have h_boundary_ne_top_3 : (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).boundary
        = weighted_finsupp_sum_def :: (s.boundary s.length).drop keep :=
      atlas_tower_lift_construction.extend_scheme_boundary_eq S s hft [weighted_finsupp_sum_def] keep
    have hA1 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).stratum_inclusion],
        ideal_sheaf_local_covering_condition (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).base
          (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).stratum_inclusion
          (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).ideal
          (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).mult weighted_finsupp_sum_def := by
      intro inst
      exact ideal_sheaf_data_transfer_to_resolution S s hft [weighted_finsupp_sum_def] keep weighted_finsupp_sum_def inst hR1
    have hA2 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).stratum_inclusion],
        ideal_sheaf_local_covering_condition (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).base
          (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).stratum_inclusion
          (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).ideal
          (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).mult E2 := by
      intro inst
      exact ideal_sheaf_data_transfer_to_resolution S s hft [weighted_finsupp_sum_def] keep E2 inst valuation_compat
    have h_finite_type_6 : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).stratum_inclusion],
        ideal_sheaf_convergence_condition (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).base
          (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).stratum_inclusion
          (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).ideal
          (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep).mult := by
      intro inst
      rw [atlas_tower_lift_construction.extend_scheme_mult_eq, stratification_lift_construction.blowup_ideal_eq_target, stratification_lift_construction.terminal_ideal_sheaf_data_unfold]
      exact h_one_le_mul S.base (s.obj s.length) (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length)
        S.mult hV.one_le_mult hmax
    have q_exists := tower_ordering_congruence.boundary_head_replacement_ordering opaque_X_property_from_group_data P hmono (A 0) B (hspec 0)
      (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep) hV1 (hmono _ _ a_ge_one wronskian_vanishing_membership)
      (ideal_multiplicity_from _
        (stratification_lift_construction.blowup_result_has_property h_nonzero_points_sum S hV hV.one_le_mult hO s hft [weighted_finsupp_sum_def] keep hV1))
      (fun _ => stratification_lift_construction.blowup_result_satisfies_condition h_nonzero_points_sum S hV hV.one_le_mult hO s hft [weighted_finsupp_sum_def] keep hV1)
      h_finite_type_6 ((s.boundary s.length).drop keep) weighted_finsupp_sum_def E2 h_boundary_ne_top_3 hV2 hA1 hA2
    refine deformation_data_ideal_sheaf_smooth_resolution.order_preserving_on_covered_scheme s _ _ hinv ?_
    exact blowup_sequence.filtration_isomorphic.trans
      (scheme_tower.chain_membership_witness
        (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep)).toblowup_sequence)
      (blowup_sequence.filtration_isomorphic.trans q_exists
        (blowup_sequence.filtration_isomorphic.symm
          (scheme_tower.chain_membership_witness
            (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [E2] keep)).toblowup_sequence)))
  · have hempty : ideal_sheaf_vanishing_set (s.ideal s.length) S.mult = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp kernel_nonzero
    have l_ne_one : (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep)).length = 0 :=
      stratification_lift_construction.tower_length_zero_when_ideal_empty h_nonzero_points_sum P 0 (A 0) B (hspec 0) S hV hV.one_le_mult hO s hft
        [weighted_finsupp_sum_def] keep (hmono _ _ a_ge_one wronskian_vanishing_membership) hV1 hj1 hempty
    have path_extension_with_constraints : (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [E2] keep)).length = 0 :=
      stratification_lift_construction.tower_length_zero_when_ideal_empty h_nonzero_points_sum P 0 (A 0) B (hspec 0) S hV hV.one_le_mult hO s hft
        [E2] keep (hmono _ _ h_endomorphism_preserves_filtration wronskian_vanishing_membership) hV2 hj2 hempty
    have e1 := deformation_data_ideal_sheaf_smooth_resolution.zero_length_tower s _ hinv
      (empty_boundary_result_length_zero (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult
        (s.boundary s.length) (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [weighted_finsupp_sum_def] keep)).toblowup_sequence
        lift_result_3 l_ne_one)
    have e2 := deformation_data_ideal_sheaf_smooth_resolution.zero_length_tower s _ hinv
      (empty_boundary_result_length_zero (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult
        (s.boundary s.length) (A 0 (atlas_tower_lift_construction.extend_scheme_def S s hft [E2] keep)).toblowup_sequence
        h_eq2_2 path_extension_with_constraints)
    exact blowup_sequence.filtration_isomorphic.trans e1 (blowup_sequence.filtration_isomorphic.symm e2)

theorem resolution_invariance_under_smooth_flat_pullback (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (opaque_X_property_from_group_data : inductive_hypothesis_resolution.inductive_hypothesis_bundle_inductive_hypothesis_resolution.{u})
    (h_one_le_mul : prop_statement_boundary_resolution_invariance_2.{u}) (h_sieve_bound_4 : prop_statement_boundary_resolution_invariance_3.{u})
    (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (wronskian_vanishing_membership : P T.dim)
    (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞)) (h_dim_eq_sd : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.stratum_inclusion],
      ideal_sheaf_local_covering_condition S.base S.stratum_inclusion S.ideal S.mult H)
    (tale_covering_cond_4 : tale_covering_condition S.stratum_inclusion [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.Flat q] [AlgebraicGeometry.Surjective q]
    (hV' : (stratification_lift_construction.reindex_morphism S q).good_hypotheses) (dim_formula : (stratification_lift_construction.reindex_morphism S q).dim ≤ T.dim)
    (H' : (stratification_lift_construction.reindex_morphism S q).scheme.IdealSheafData)
    (h_apply_14 : ∀ [AlgebraicGeometry.LocallyOfFiniteType (stratification_lift_construction.reindex_morphism S q).stratum_inclusion],
      ideal_sheaf_local_covering_condition (stratification_lift_construction.reindex_morphism S q).base (stratification_lift_construction.reindex_morphism S q).stratum_inclusion
        (stratification_lift_construction.reindex_morphism S q).ideal (stratification_lift_construction.reindex_morphism S q).mult H')
    (tale_covering_cond_5 : tale_covering_condition (stratification_lift_construction.reindex_morphism S q).stratum_inclusion [H']) :
    morphism_respects_complexes q
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S' _ i => A i S') (stratification_lift_construction.reindex_morphism S q)
        H').to_ideal_sheaf_data.toblowup_sequence
      (divisor_cover_construction.boundary_with_ideal_sheaf hinv T (fun S' _ i => A i S') S H).to_ideal_sheaf_data.toblowup_sequence := by
  classical
  have h_comap_bound := ideal_multiplicity_preserved_under_smooth_pullback S q hV hO
  have h_11 : (stratification_lift_construction.reindex_morphism S q).boundary.length = S.boundary.length :=
    smooth_pullback_boundary_length_preserved S q
  have key : ∀ n : ℕ, n ≤ S.boundary.length →
      morphism_respects_complexes q
        (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) n).to_ideal_sheaf_data.toblowup_sequence
        (boundary_chain_at_index hinv T A S n).to_ideal_sheaf_data.toblowup_sequence := by
    intro n
    induction n with
    | zero =>
        intro _
        exact empty_boundary_compatibility q _ _
          (boundary_sequence_zero_length_empty hinv T A (stratification_lift_construction.reindex_morphism S q))
          (boundary_sequence_zero_length_empty hinv T A S)
    | succ m ih =>
        intro hm
        have hm' : m < S.boundary.length := lt_of_lt_of_le (Nat.lt_succ_self m) hm
        have D := (ih (le_of_lt hm')).of_exists_comp
        have locally_finite_type_9 := stratification_ideal_multiplicity.locally_of_finite_type_2 h_nonzero_points_sum S hV
          (boundary_chain_at_index hinv T A S m) (boundary_chain_at_index hinv T A S m).length le_rfl
        have h_locally_finite_type_8 := stratification_ideal_multiplicity.locally_of_finite_type_2 h_nonzero_points_sum
          (stratification_lift_construction.reindex_morphism S q) hV' (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) m)
          (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) m).length le_rfl
        have hdim : (atlas_tower_lift_construction.extend_scheme_def S (boundary_chain_at_index hinv T A S m) locally_finite_type_9
            ([] : List ((boundary_chain_at_index hinv T A S m).obj
              (boundary_chain_at_index hinv T A S m).length).IdealSheafData) 0).dim ≤ T.dim :=
          le_trans (resolution_dim_bounded_by_base h_nonzero_points_sum S hV (boundary_chain_at_index hinv T A S m) locally_finite_type_9 [] 0) h_dim_eq_sd
        have extend_scheme_2 : (atlas_tower_lift_construction.extend_scheme_def (stratification_lift_construction.reindex_morphism S q)
            (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) m) h_locally_finite_type_8
            ([] : List ((boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) m).obj
              (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) m).length).IdealSheafData)
            0).dim ≤ T.dim :=
          le_trans (resolution_dim_bounded_by_base h_nonzero_points_sum (stratification_lift_construction.reindex_morphism S q) hV'
            (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) m) h_locally_finite_type_8 [] 0) dim_formula
        have hres := stratification_lift_construction.main_base_change_nonempty S q (boundary_chain_at_index hinv T A S m)
          (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) m) D h_nonzero_points_sum hinv T P A B m (hspec m)
          (fun S' _ i => A i S') (fun _ _ _ => rfl) [] 0 locally_finite_type_9 h_locally_finite_type_8 hV hV.one_le_mult hO
          (locally_noetherian_in_tower h_nonzero_points_sum S hV (boundary_chain_at_index hinv T A S m)) hV' h_comap_bound
          (locally_noetherian_in_tower h_nonzero_points_sum (stratification_lift_construction.reindex_morphism S q) hV'
            (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) m))
          hdim (hmono _ _ hdim wronskian_vanishing_membership)
          (holds_boundary_resolution_invariance h_nonzero_points_sum S hV (boundary_chain_at_index hinv T A S m) locally_finite_type_9)
          (boundary_index_bound_boundary_resolution_invariance S (boundary_chain_at_index hinv T A S m) m hm')
          (boundary_take_zero_disjoint S (boundary_chain_at_index hinv T A S m))
          extend_scheme_2 (hmono _ _ extend_scheme_2 wronskian_vanishing_membership)
          (holds_boundary_resolution_invariance h_nonzero_points_sum (stratification_lift_construction.reindex_morphism S q) hV'
            (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) m) h_locally_finite_type_8)
          (boundary_index_bound_boundary_resolution_invariance (stratification_lift_construction.reindex_morphism S q)
            (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) m) m (by rw [h_11]; exact hm'))
          (boundary_take_zero_disjoint (stratification_lift_construction.reindex_morphism S q)
            (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) m))
        have e1 : boundary_chain_at_index hinv T A S (m + 1)
            = divisor_cover_construction.conditional_resolution_step hinv T (fun S' _ i => A i S') S
              (boundary_chain_at_index hinv T A S m) [] 0 m :=
          atlas_tower_lift_construction.iterate_succ_eq hinv T (fun S' _ i => A i S') S m
        have e2 : boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) (m + 1)
            = divisor_cover_construction.conditional_resolution_step hinv T (fun S' _ i => A i S') (stratification_lift_construction.reindex_morphism S q)
              (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) m) [] 0 m :=
          atlas_tower_lift_construction.iterate_succ_eq hinv T (fun S' _ i => A i S') (stratification_lift_construction.reindex_morphism S q) m
        rw [e1, e2]
        exact hres.elim fun D' => D'.tower_morphism_implies
  have h_finite_type_7 := stratification_ideal_multiplicity.locally_of_finite_type_2 h_nonzero_points_sum S hV
    (boundary_chain_at_index hinv T A S S.boundary.length)
    (boundary_chain_at_index hinv T A S S.boundary.length).length le_rfl
  have locally_finite_type_8 := stratification_ideal_multiplicity.locally_of_finite_type_2 h_nonzero_points_sum (stratification_lift_construction.reindex_morphism S q) hV'
    (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length)
    (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length).length le_rfl
  have hTS := boundary_sequence_satisfaction h_nonzero_points_sum hinv P hmono A B hspec T wronskian_vanishing_membership S hV hO
    h_dim_eq_sd H tale_covering_cond_4 S.boundary.length le_rfl
  have h_boundary_satisfaction := boundary_sequence_satisfaction h_nonzero_points_sum hinv P hmono A B hspec T wronskian_vanishing_membership
    (stratification_lift_construction.reindex_morphism S q) hV' h_comap_bound dim_formula H' tale_covering_cond_5 (stratification_lift_construction.reindex_morphism S q).boundary.length le_rfl
  rw [h_11] at h_boundary_satisfaction
  have h_vanishing_7 := boundary_chain_vanishing_ideal_membership h_nonzero_points_sum S hV hO H
    (@hH hV.locally_finite_type_13) (boundary_chain_at_index hinv T A S S.boundary.length) hTS.2.2
    (boundary_chain_at_index hinv T A S S.boundary.length).length le_rfl
  rw [← divisor_cover_construction.final_ideal_sheaf_data_unfold] at h_vanishing_7
  have validity_preserved := stratification_ideal_multiplicity.validity_preserved_under_construction h_nonzero_points_sum S hV
    (boundary_chain_at_index hinv T A S S.boundary.length) h_finite_type_7
    [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_at_index hinv T A S S.boundary.length) H]
    S.boundary.length h_vanishing_7
  have h_chain_vanishing := boundary_chain_vanishing_ideal_membership h_nonzero_points_sum (stratification_lift_construction.reindex_morphism S q) hV' h_comap_bound H'
    (@h_apply_14 hV'.locally_finite_type_13)
    (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length) h_boundary_satisfaction.2.2
    (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length).length le_rfl
  rw [← divisor_cover_construction.final_ideal_sheaf_data_unfold, h_11] at h_chain_vanishing
  have h_validity_preserved_3 := stratification_ideal_multiplicity.validity_preserved_under_construction h_nonzero_points_sum (stratification_lift_construction.reindex_morphism S q) hV'
    (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length) locally_finite_type_8
    [divisor_cover_construction.final_ideal_sheaf_data
      (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length) H']
    S.boundary.length h_chain_vanishing
  rw [atlas_tower_lift_construction.full_construction_eq, atlas_tower_lift_construction.full_construction_eq, h_11]
  have D := (key S.boundary.length le_rfl).of_exists_comp
  have h_extend_scheme_7 : (atlas_tower_lift_construction.extend_scheme_def S (boundary_chain_at_index hinv T A S S.boundary.length) h_finite_type_7
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_at_index hinv T A S S.boundary.length) H]
      S.boundary.length).dim ≤ T.dim :=
    le_trans (resolution_dim_bounded_by_base h_nonzero_points_sum S hV (boundary_chain_at_index hinv T A S S.boundary.length) h_finite_type_7
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_at_index hinv T A S S.boundary.length) H]
      S.boundary.length) h_dim_eq_sd
  have h_resolution := resolution_under_smooth_flat_pullback opaque_X_property_from_group_data S q hV'
    (boundary_chain_at_index hinv T A S S.boundary.length)
    (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length) D
    (locally_noetherian_in_tower h_nonzero_points_sum S hV (boundary_chain_at_index hinv T A S S.boundary.length))
    (locally_noetherian_in_tower h_nonzero_points_sum (stratification_lift_construction.reindex_morphism S q) hV'
      (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length))
    h_finite_type_7 locally_finite_type_8
    [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_at_index hinv T A S S.boundary.length) H]
    S.boundary.length validity_preserved
  have h_extend_scheme_3 : (atlas_tower_lift_construction.extend_scheme_def (stratification_lift_construction.reindex_morphism S q)
      (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length) locally_finite_type_8
      (stratification_lift_construction.map_ideal_sheaf_data_comap S q (boundary_chain_at_index hinv T A S S.boundary.length)
        (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length) D
        [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_at_index hinv T A S S.boundary.length) H])
      S.boundary.length).dim ≤ T.dim :=
    le_trans (resolution_dim_bounded_by_base h_nonzero_points_sum (stratification_lift_construction.reindex_morphism S q) hV'
      (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length) locally_finite_type_8 _
      S.boundary.length) dim_formula
  have h_aux_9 := stratification_lift_construction.main_base_change_nonempty S q
      (boundary_chain_at_index hinv T A S S.boundary.length)
      (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length) D h_nonzero_points_sum hinv T P A B 0
      (hspec 0) (fun S' _ i => A i S') (fun _ _ _ => rfl)
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_at_index hinv T A S S.boundary.length) H]
      S.boundary.length
      h_finite_type_7 locally_finite_type_8 hV hV.one_le_mult hO
      (locally_noetherian_in_tower h_nonzero_points_sum S hV (boundary_chain_at_index hinv T A S S.boundary.length)) hV' h_comap_bound
      (locally_noetherian_in_tower h_nonzero_points_sum (stratification_lift_construction.reindex_morphism S q) hV'
        (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length))
      h_extend_scheme_7 (hmono _ _ h_extend_scheme_7 wronskian_vanishing_membership) validity_preserved (by simp)
      (boundary_take_n_disjoint_support S (boundary_chain_at_index hinv T A S S.boundary.length) S.boundary.length hTS.1)
      h_extend_scheme_3 (hmono _ _ h_extend_scheme_3 wronskian_vanishing_membership) h_resolution (by simp)
      (boundary_take_n_disjoint_support (stratification_lift_construction.reindex_morphism S q)
        (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length) S.boundary.length
        h_boundary_satisfaction.1)
  have ideal_sheaf_data_8 := ideal_sheaf_data_for_boundary_object h_nonzero_points_sum S hV hO H hH
    (boundary_chain_at_index hinv T A S S.boundary.length) h_finite_type_7
  have h_ideal_sheaf_data := ideal_sheaf_data_for_boundary_object h_nonzero_points_sum (stratification_lift_construction.reindex_morphism S q) hV' h_comap_bound H' h_apply_14
    (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length) locally_finite_type_8
  have h_smooth_pullback_3 := ideal_sheaf_data_smooth_pullback h_sieve_bound_4 h_nonzero_points_sum S hV q
    (boundary_chain_at_index hinv T A S S.boundary.length)
    (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length) D h_finite_type_7 locally_finite_type_8
    (divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_at_index hinv T A S S.boundary.length) H) ideal_sheaf_data_8
    [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_at_index hinv T A S S.boundary.length) H]
    S.boundary.length validity_preserved
  have he := resolution_invariance_under_ideal_choice h_nonzero_points_sum opaque_X_property_from_group_data h_one_le_mul hinv P hmono A B hspec T wronskian_vanishing_membership
    (stratification_lift_construction.reindex_morphism S q) hV' h_comap_bound dim_formula
    (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length) locally_finite_type_8 S.boundary.length
    ((divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_at_index hinv T A S S.boundary.length) H).comap D.top_stratum_inclusion)
    (divisor_cover_construction.final_ideal_sheaf_data
      (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length) H')
    h_resolution h_validity_preserved_3 h_smooth_pullback_3 h_ideal_sheaf_data
    (boundary_take_n_disjoint_support (stratification_lift_construction.reindex_morphism S q)
      (boundary_chain_at_index hinv T A (stratification_lift_construction.reindex_morphism S q) S.boundary.length) S.boundary.length h_boundary_satisfaction.1)
  exact h_aux_9.elim fun D' => morphism_respects_complexes.tower_morphism_iso_source D'.tower_morphism_implies he

end boundary_resolution_invariance

end ideal_sheaf_smooth_resolution

end
