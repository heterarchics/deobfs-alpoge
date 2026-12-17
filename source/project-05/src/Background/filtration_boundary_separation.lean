import Mathlib
import Background.ideal_sheaf_lifting
import Background.blowup_factorization
import Background.difference_ideal_sheaf
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.stalk_ideal_transform
import Background.ideal_sheaf_pullback
import Background.ideal_sheaf_covering_2
import Background.ideal_sheaf_power_iteration
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_restriction_3
import Background.ideal_sheaf_pullback_tower
import Background.divisor_cover_construction
import Background.ideal_sheaf_support_3
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.resolution_singularity_inductive
import Background.ideal_sheaf_congruence
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.blowup_tower_ideal_compatibility
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace stratification_ideal_multiplicity

def boundary_separation_condition (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary) (n : ℕ) : Prop :=
  ∀ (i : ℕ), i < n → ∀ hi : i < (s.boundary s.length).length,
    ideal_sheaf_vanishing_set (s.ideal s.length) S.mult ∩
        ((((s.boundary s.length).get ⟨i, hi⟩).support : Set ↥(s.obj s.length))) = ∅

def valid_filtration_with_ideal_data (S : torsion_data.{u}) (H : S.scheme.IdealSheafData)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary) (n : ℕ) : Prop :=
  boundary_separation_condition S s n ∧ (∀ i < s.length, s.center i ≠ ⊤) ∧
    tale_covering_condition (s.proj 0 ≫ S.stratum_inclusion) [divisor_cover_construction.iterate_ideal_sheaf_along_sequence s H 0]

theorem valid_filtration_with_ideal_data.valid_filtration_implies_separation {S : torsion_data.{u}} {H : S.scheme.IdealSheafData}
    {s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary} {n : ℕ}
    (h : valid_filtration_with_ideal_data S H s n) : boundary_separation_condition S s n := h.1

theorem valid_filtration_with_ideal_data.boundary_centers_not_top {S : torsion_data.{u}} {H : S.scheme.IdealSheafData}
    {s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary} {n : ℕ}
    (h : valid_filtration_with_ideal_data S H s n) : ∀ i < s.length, s.center i ≠ ⊤ := h.2.1

theorem valid_filtration_with_ideal_data.boundary_projection_eq_comap {S : torsion_data.{u}}
    {H : S.scheme.IdealSheafData}
    {s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary} {n : ℕ}
    (h : valid_filtration_with_ideal_data S H s n) :
    tale_covering_condition (s.proj 0 ≫ S.stratum_inclusion) [divisor_cover_construction.iterate_ideal_sheaf_along_sequence s H 0] := h.2.2

private theorem nonempty_support_implies_not_top {X : Scheme.{u}} {J : X.IdealSheafData}
    (h : ((J.support : Set ↥X)).Nonempty) : J ≠ ⊤ := by
  intro hc
  obtain ⟨x, hx⟩ := h
  rw [hc] at hx
  have h1 : (1 : ℕ∞) ≤ ideal_sheaf_order (⊤ : X.IdealSheafData) x :=
    (multiplicity_pos_iff_support (⊤ : X.IdealSheafData) x).2 hx
  rw [ideal_sheaf_order_top_zero] at h1
  exact absurd h1 (by simp)

private theorem comap_iso_preserves_not_top {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData)
    (left_kernel_of_one_minus_eps : J ≠ ⊤) : J.comap e.hom ≠ ⊤ := by
  have hs : ((J.support : Set ↥Y)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hc
    exact left_kernel_of_one_minus_eps ((AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty J).2 hc)
  obtain ⟨y, hy⟩ := hs
  have h2 : e.hom (e.inv y) = y := by simp
  have h3 : e.hom.base (e.inv.base y) ∈ J.support := by
    rw [show e.hom.base (e.inv.base y) = y from h2]
    exact hy
  have h4 : e.inv.base y ∈ (J.comap e.hom).support :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff.2 h3
  exact nonempty_support_implies_not_top ⟨e.inv.base y, h4⟩

private theorem ideal_sheaf_comap_eq_ne_top {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (left_kernel_of_one_minus_eps : J ≠ ⊤) : J.comap (eqToHom h) ≠ ⊤ :=
  comap_iso_preserves_not_top (eqToIso h) J left_kernel_of_one_minus_eps

private theorem comap_inv_preserves_not_top {X Y : Scheme.{u}} (e : X ≅ Y)
    (J : X.IdealSheafData) (left_kernel_of_one_minus_eps : J ≠ ⊤) : J.comap e.inv ≠ ⊤ :=
  comap_iso_preserves_not_top e.symm J left_kernel_of_one_minus_eps

private theorem disjointness_respects_eq {X : Scheme.{u}} {I I' D D' : X.IdealSheafData}
    {m : ℕ} (hI : I = I') (hD : D = D')
    (h : ideal_sheaf_vanishing_set I' m ∩ (D'.support : Set ↥X) = ∅) :
    ideal_sheaf_vanishing_set I m ∩ (D.support : Set ↥X) = ∅ := by
  subst hI
  subst hD
  exact h

private theorem disjointness_comap_iso_forward {X Y : Scheme.{u}} (hinv : ideal_sheaf_data_compat_class.{u})
    (e : X ≅ Y) (I D : Y.IdealSheafData) (m : ℕ)
    (h : ideal_sheaf_vanishing_set I m ∩ (D.support : Set ↥Y) = ∅) :
    ideal_sheaf_vanishing_set (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hx1, hx2⟩
  rw [hinv.smooth_comap_ideal_sheaf_sing_locus_pullback e I m] at hx1
  have x_in_comap_support : x ∈ (D.comap e.hom).support := hx2
  have h_mem_support : e.hom.base x ∈ D.support :=
    AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff.1 x_in_comap_support
  have hmem : e.hom.base x ∈ ideal_sheaf_vanishing_set I m ∩ (D.support : Set ↥Y) := ⟨hx1, h_mem_support⟩
  rw [h] at hmem
  exact hmem

private theorem disjointness_comap_eq_to_hom {X Y : Scheme.{u}} (hinv : ideal_sheaf_data_compat_class.{u})
    (h : X = Y) (I D : Y.IdealSheafData) (m : ℕ)
    (hsep : ideal_sheaf_vanishing_set I m ∩ (D.support : Set ↥Y) = ∅) :
    ideal_sheaf_vanishing_set (I.comap (eqToHom h)) m ∩ ((D.comap (eqToHom h)).support : Set ↥X) = ∅ :=
  disjointness_comap_iso_forward hinv (eqToIso h) I D m hsep

private theorem disjointness_comap_iso_backward {X Y : Scheme.{u}} (hinv : ideal_sheaf_data_compat_class.{u})
    (e : X ≅ Y) (I D : Y.IdealSheafData) (m : ℕ)
    (h : ideal_sheaf_vanishing_set (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) = ∅) :
    ideal_sheaf_vanishing_set I m ∩ (D.support : Set ↥Y) = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hy1, hy2⟩
  have h2 : e.hom (e.inv y) = y := by simp
  have ceiling_quotient_formula : e.inv.base y ∈ ideal_sheaf_vanishing_set (I.comap e.hom) m := by
    rw [hinv.smooth_comap_ideal_sheaf_sing_locus_pullback e I m]
    show e.hom.base (e.inv.base y) ∈ ideal_sheaf_vanishing_set I m
    rw [show e.hom.base (e.inv.base y) = y from h2]
    exact hy1
  have degree_formula_local_embedding_approximation : e.inv.base y ∈ ((D.comap e.hom).support : Set ↥X) := by
    have h_sq_eq_product : e.hom.base (e.inv.base y) ∈ D.support := by
      rw [show e.hom.base (e.inv.base y) = y from h2]
      exact hy2
    exact AlgebraicGeometry.Scheme.IdealSheafData.comap_support_iff.2 h_sq_eq_product
  have hmem : e.inv.base y ∈
      ideal_sheaf_vanishing_set (I.comap e.hom) m ∩ ((D.comap e.hom).support : Set ↥X) := ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩
  rw [h] at hmem
  exact hmem

private theorem list_nth_eq_of_eq {α : Type*} {L L' : List α} (h : L = L') (n : ℕ)
    (hn : n < L.length) (hn' : n < L'.length) : L[n]'hn = L'[n]'hn' := by
  subst h
  rfl

private theorem map_nth_eq_f_of_nth {α β : Type*} (f : α → β) :
    ∀ (L : List α) (n : ℕ) (hn : n < L.length) (hn' : n < (L.map f).length),
      (L.map f)[n]'hn' = f (L[n]'hn) := by
  intro L
  induction L with
  | nil =>
      intro n hn _
      exact absurd hn (Nat.not_lt_zero n)
  | cons a L ih =>
      intro n hn hn'
      cases n with
      | zero => rfl
      | succ r =>
          have h1 : r < L.length := by
            simp only [List.length_cons] at hn
            omega
          have h2 : r < (L.map f).length := by
            simp only [List.length_map, List.length_cons] at hn' ⊢
            omega
          exact ih r h1 h2

private theorem append_map_nth_eq_f_of_nth {α β : Type*} (f : α → β) :
    ∀ (L : List α) (R : List β) (n : ℕ) (hn : n < L.length)
      (hn' : n < (L.map f ++ R).length), (L.map f ++ R)[n]'hn' = f (L[n]'hn) := by
  intro L
  induction L with
  | nil =>
      intro R n hn _
      exact absurd hn (Nat.not_lt_zero n)
  | cons a L ih =>
      intro R n hn hn'
      cases n with
      | zero => rfl
      | succ r =>
          have h1 : r < L.length := by
            simp only [List.length_cons] at hn
            omega
          have h2 : r < (L.map f ++ R).length := by
            simp only [List.length_append, List.length_map, List.length_cons] at hn' ⊢
            omega
          exact ih R r h1 h2

private theorem boundary_nth_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i : ℕ) (hi : i ≤ u.length) (n : ℕ) (hn : n < E.length)
    (hn' : n < (u.boundary i).length) :
    (u.boundary i)[n]'hn' = u.image_indices i (E[n]'hn) := by
  have h1 : u.boundary i = E.map (u.image_indices i) ++ u.iterated_boundary_list ([] : List X.IdealSheafData) i := by
    rw [← deformation_data_ideal_sheaf_smooth_resolution.tower_boundary_eq_pullback u i hi]
    exact scheme_tower.decomposition_tower_diagram_isomorphism u.toscheme_tower E i
  have h2 : n < (E.map (u.image_indices i) ++ u.iterated_boundary_list ([] : List X.IdealSheafData) i).length := by
    rw [← h1]
    exact hn'
  rw [list_nth_eq_of_eq h1 n hn' h2]
  exact append_map_nth_eq_f_of_nth (u.image_indices i) E
    (u.iterated_boundary_list ([] : List X.IdealSheafData) i) n hn h2

private theorem extend_ideal_inclusion (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) {k : Type u} [Field k]
    {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (t : deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : ideal_sheaf_data_compat_class.{u}) (r : ℕ) (hr : r < (s.build_combined_tower t hinv).length) :
    ideal_sheaf_vanishing_set ((s.build_combined_tower t hinv).ideal (r + 1)) m ⊆
      ⇑((s.build_combined_tower t hinv).map r) ⁻¹' ideal_sheaf_vanishing_set ((s.build_combined_tower t hinv).ideal r) m := by
  have hlen := deformation_data_ideal_sheaf_smooth_resolution.concat_length_eq s t hinv
  have h_satisfaction : r < (s.tow_closure_append_def t).length := by
    rw [deformation_data_ideal_sheaf_smooth_resolution.tow_closure_append_length]
    omega
  have hb : normalized_blowup ((s.build_combined_tower t hinv).map r) ((s.build_combined_tower t hinv).center r) :=
    (s.build_combined_tower t hinv).blowup_map r hr
  have heq : ideal_sheaf_data_comap ((s.build_combined_tower t hinv).map r) ((s.build_combined_tower t hinv).center r) ^ m *
      (s.build_combined_tower t hinv).ideal (r + 1)
        = ((s.build_combined_tower t hinv).ideal r).comap ((s.build_combined_tower t hinv).map r) :=
    deformation_data_ideal_sheaf_smooth_resolution.tower_ideal_power_comap s t hinv r h_satisfaction
  have hsupp : (((s.build_combined_tower t hinv).center r).support : Set ↥((s.build_combined_tower t hinv).obj r)) ⊆
      ideal_sheaf_vanishing_set ((s.build_combined_tower t hinv).ideal r) m :=
    deformation_data_ideal_sheaf_smooth_resolution.center_support_subset s t hinv r h_satisfaction
  exact h_nonzero_points_sum.resolution_hypothesis ((s.build_combined_tower t hinv).map r) ((s.build_combined_tower t hinv).center r) hb
    ((s.build_combined_tower t hinv).ideal r) ((s.build_combined_tower t hinv).ideal (r + 1)) m heq hsupp

private theorem extend_preserves_property_at_succ (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (S : torsion_data.{u}) (H : S.scheme.IdealSheafData) (hH : tale_covering_condition S.stratum_inclusion [H])
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (t : deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length) S.mult
      (s.boundary s.length))
    (j : ℕ) (hj : j < S.boundary.length) (hbj : j < (s.boundary s.length).length)
    (second_deriv_bound : valid_filtration_with_ideal_data S H s j)
    (hN : ∀ i, i ≤ t.length → AlgebraicGeometry.IsLocallyNoetherian (t.obj i))
    (K : ∀ r : ℕ, (t.obj r).IdealSheafData)
    (h0 : K 0 = ((s.boundary s.length)[j]'hbj).comap t.isoZero.hom)
    (reduce_polynomial_identity_to_S : ∀ r, r < t.length →
      K (r + 1) = ideal_sheaf_data_ker_of_morphism (t.map r) (t.center r) (K r) ∨
        K (r + 1) = (K r).comap (t.map r))
    (h_separable_adjoin : ∀ r, r = t.length →
      ideal_sheaf_vanishing_set (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) = ∅)
    (commute_bound : ∀ r, r < t.length → t.center r ≠ ⊤) :
    valid_filtration_with_ideal_data S H (s.build_combined_tower t hinv) (j + 1) := by
  have hsub : ∀ r, r ≤ t.length →
      ((t.image_indices r ((s.boundary s.length)[j]'hbj)).support : Set ↥(t.obj r)) ⊆
        ((K r).support : Set ↥(t.obj r)) := by
    intro r hr
    exact scheme_tower.support_subset_noetherian t.toscheme_tower hN
      ((s.boundary s.length)[j]'hbj) K h0 reduce_polynomial_identity_to_S r hr
  have h_index_bound_5 : ∀ r, r ≤ t.length →
      ideal_sheaf_vanishing_set (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) = ∅ →
      ideal_sheaf_vanishing_set (t.ideal r) S.mult ∩
        ((t.image_indices r ((s.boundary s.length)[j]'hbj)).support : Set ↥(t.obj r)) = ∅ := by
    intro r hr hsep
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx1, hx2⟩
    have hmem : x ∈ ideal_sheaf_vanishing_set (t.ideal r) S.mult ∩ ((K r).support : Set ↥(t.obj r)) :=
      ⟨hx1, hsub r hr hx2⟩
    rw [hsep] at hmem
    exact hmem
  have h_tower_length : (s.build_combined_tower t hinv).length = s.length + t.length :=
    deformation_data_ideal_sheaf_smooth_resolution.concat_length_eq s t hinv
  have hsle : s.length ≤ (s.build_combined_tower t hinv).length := by omega
  have hdesc : ∀ r, r < (s.build_combined_tower t hinv).length →
      ideal_sheaf_vanishing_set ((s.build_combined_tower t hinv).ideal (r + 1)) S.mult ⊆
        ⇑((s.build_combined_tower t hinv).map r) ⁻¹' ideal_sheaf_vanishing_set ((s.build_combined_tower t hinv).ideal r) S.mult :=
    fun r hr => extend_ideal_inclusion h_nonzero_points_sum s t hinv r hr
  have h_tower_length_bound : ∀ r, r ≤ (s.build_combined_tower t hinv).length →
      ((s.build_combined_tower t hinv).boundary r).length = S.boundary.length + r :=
    fun r hr => deformation_data_ideal_sheaf_smooth_resolution.boundary_length_formula (s.build_combined_tower t hinv) r hr
  have h_tow_closure_2 : (s.tow_closure_append_def t).obj s.length = s.obj s.length :=
    deformation_data_ideal_sheaf_smooth_resolution.tow_closure_append_obj_le_length s t (le_refl s.length)
  have h_ideal_vanishing : (s.build_combined_tower t hinv).ideal s.length = (s.ideal s.length).comap (eqToHom h_tow_closure_2) := by
    rw [deformation_data_ideal_sheaf_smooth_resolution.combined_tower_ideal_eq s t hinv s.length,
      deformation_data_ideal_sheaf_smooth_resolution.pushout_ideal_within_source_length s t (le_refl s.length)]
  have h_boundary_3 : (s.build_combined_tower t hinv).boundary s.length
      = (s.boundary s.length).map (fun D => D.comap (eqToHom h_tow_closure_2)) := by
    rw [deformation_data_ideal_sheaf_smooth_resolution.boundary_of_glitching s t hinv s.length,
      deformation_data_ideal_sheaf_smooth_resolution.boundary_list_le_length s t (le_refl s.length)]
  have h_boundary_prop : ∀ (i : ℕ) (hiS : i < (s.boundary s.length).length)
      (hiU : i < ((s.build_combined_tower t hinv).boundary s.length).length),
      ideal_sheaf_vanishing_set (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[i]'hiS).support : Set ↥(s.obj s.length)) = ∅ →
        ideal_sheaf_vanishing_set ((s.build_combined_tower t hinv).ideal s.length) S.mult ∩
          ((((s.build_combined_tower t hinv).boundary s.length)[i]'hiU).support :
            Set ↥((s.build_combined_tower t hinv).obj s.length)) = ∅ := by
    intro i hiS hiU hsep
    have h_index_lt_bound : i < ((s.boundary s.length).map
        (fun D => D.comap (eqToHom h_tow_closure_2))).length := by simpa using hiS
    have h_boundary_element : ((s.build_combined_tower t hinv).boundary s.length)[i]'hiU
        = ((s.boundary s.length)[i]'hiS).comap (eqToHom h_tow_closure_2) :=
      (list_nth_eq_of_eq h_boundary_3 i hiU h_index_lt_bound).trans
        (map_nth_eq_f_of_nth
          (fun D : (s.obj s.length).IdealSheafData => D.comap (eqToHom h_tow_closure_2))
          (s.boundary s.length) i hiS h_index_lt_bound)
    exact disjointness_respects_eq h_ideal_vanishing h_boundary_element
      (disjointness_comap_eq_to_hom hinv h_tow_closure_2 (s.ideal s.length)
        ((s.boundary s.length)[i]'hiS) S.mult hsep)
  have hmid : ∀ (term_tdbvyo : j < ((s.build_combined_tower t hinv).boundary (s.length + t.length)).length),
      ideal_sheaf_vanishing_set ((s.build_combined_tower t hinv).ideal (s.length + t.length)) S.mult ∩
        ((((s.build_combined_tower t hinv).boundary (s.length + t.length))[j]'term_tdbvyo).support :
          Set ↥((s.build_combined_tower t hinv).obj (s.length + t.length))) = ∅ := by
    intro term_tdbvyo
    rcases Nat.eq_zero_or_pos t.length with hz | hpos
    · have hI0 : t.ideal 0 = (s.ideal s.length).comap t.isoZero.hom := t.derivation_closed_ideal_is_zero
      have ideal_sheaf_vanishing_4 : ideal_sheaf_vanishing_set (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[j]'hbj).support : Set ↥(s.obj s.length)) = ∅ := by
        refine disjointness_comap_iso_backward hinv t.isoZero (s.ideal s.length)
          ((s.boundary s.length)[j]'hbj) S.mult ?_
        have h1 := h_index_bound_5 0 (Nat.zero_le _) (h_separable_adjoin 0 hz.symm)
        rw [scheme_tower.pullback_ideal_sheaf_data_zero] at h1
        exact disjointness_respects_eq hI0.symm rfl h1
      have h_j_lt_boundary : j < ((s.build_combined_tower t hinv).boundary s.length).length := by
        have h := h_tower_length_bound s.length hsle
        omega
      exact (s.build_combined_tower t hinv).disjoint_support_persists hdesc hj hsle
        (h_boundary_prop j hbj h_j_lt_boundary ideal_sheaf_vanishing_4) (s.length + t.length) (Nat.le_add_right _ _)
        (le_of_eq h_tower_length.symm)
    · have h_tow_closure : (s.tow_closure_append_def t).obj (s.length + t.length) = t.obj t.length :=
        deformation_data_ideal_sheaf_smooth_resolution.pushout_obj_at_combined_length s t hpos
      have ideal_at_length : (s.build_combined_tower t hinv).ideal (s.length + t.length)
          = (t.ideal t.length).comap (eqToHom h_tow_closure) :=
        deformation_data_ideal_sheaf_smooth_resolution.ideal_at_boundary_index s t hinv hpos
      have h_boundary_ne_top_3 : (s.build_combined_tower t hinv).boundary (s.length + t.length)
          = (t.boundary t.length).map (fun D => D.comap (eqToHom h_tow_closure)) :=
        deformation_data_ideal_sheaf_smooth_resolution.boundary_at_boundary_index s t hinv hpos
      have j_lt_boundary_len : j < (t.boundary t.length).length := by
        have h := deformation_data_ideal_sheaf_smooth_resolution.boundary_length_formula t t.length (le_refl t.length)
        omega
      have h_index_lt_2 : j < ((t.boundary t.length).map
          (fun D => D.comap (eqToHom h_tow_closure))).length := by simpa using j_lt_boundary_len
      have boundary_condition : ((s.build_combined_tower t hinv).boundary (s.length + t.length))[j]'term_tdbvyo
          = ((t.boundary t.length)[j]'j_lt_boundary_len).comap (eqToHom h_tow_closure) :=
        (list_nth_eq_of_eq h_boundary_ne_top_3 j term_tdbvyo h_index_lt_2).trans
          (map_nth_eq_f_of_nth
            (fun D : (t.obj t.length).IdealSheafData => D.comap (eqToHom h_tow_closure))
            (t.boundary t.length) j j_lt_boundary_len h_index_lt_2)
      have h_vars_subset_2 : (t.boundary t.length)[j]'j_lt_boundary_len
          = t.image_indices t.length ((s.boundary s.length)[j]'hbj) :=
        boundary_nth_eq t t.length (le_refl t.length) j hbj j_lt_boundary_len
      refine disjointness_respects_eq ideal_at_length boundary_condition ?_
      refine disjointness_comap_eq_to_hom hinv h_tow_closure (t.ideal t.length)
        ((t.boundary t.length)[j]'j_lt_boundary_len) S.mult ?_
      exact disjointness_respects_eq rfl h_vars_subset_2
        (h_index_bound_5 t.length (le_refl t.length) (h_separable_adjoin t.length rfl))
  have htop : ∀ (term_tdbvyo : j < ((s.build_combined_tower t hinv).boundary ((s.build_combined_tower t hinv).length)).length),
      ideal_sheaf_vanishing_set ((s.build_combined_tower t hinv).ideal ((s.build_combined_tower t hinv).length)) S.mult ∩
        ((((s.build_combined_tower t hinv).boundary ((s.build_combined_tower t hinv).length))[j]'term_tdbvyo).support :
          Set ↥((s.build_combined_tower t hinv).obj ((s.build_combined_tower t hinv).length))) = ∅ := by
    intro term_tdbvyo
    have j_lt_boundary : j < ((s.build_combined_tower t hinv).boundary (s.length + t.length)).length := by
      have h := h_tower_length_bound (s.length + t.length) (le_of_eq h_tower_length.symm)
      omega
    exact (s.build_combined_tower t hinv).disjoint_support_persists hdesc hj (le_of_eq h_tower_length.symm)
      (hmid j_lt_boundary) ((s.build_combined_tower t hinv).length) (le_of_eq h_tower_length.symm) (le_refl _)
  refine ⟨?_, ?_, first_projection_preserves_property S (s.build_combined_tower t hinv) H hH⟩
  · intro i hi hii
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i j with hij | hij
    · have h_lt_length_2 : i < S.boundary.length := lt_trans hij hj
      have h_i_lt_boundary : i < ((s.build_combined_tower t hinv).boundary s.length).length := by
        have h := h_tower_length_bound s.length hsle
        omega
      have hiS : i < (s.boundary s.length).length := by
        have h := deformation_data_ideal_sheaf_smooth_resolution.boundary_length_formula s s.length (le_refl s.length)
        omega
      have hbase : ideal_sheaf_vanishing_set (s.ideal s.length) S.mult ∩
          (((s.boundary s.length)[i]'hiS).support : Set ↥(s.obj s.length)) = ∅ := by
        have h := second_deriv_bound.1 i hij hiS
        simp only [List.get_eq_getElem] at h
        exact h
      exact (s.build_combined_tower t hinv).disjoint_support_persists hdesc h_lt_length_2 hsle
        (h_boundary_prop i hiS h_i_lt_boundary hbase) ((s.build_combined_tower t hinv).length) hsle (le_refl _)
    · have ij_eq : i = j := by omega
      subst ij_eq
      exact htop hii
  · intro r hr
    rw [deformation_data_ideal_sheaf_smooth_resolution.combined_tower_tower_list_eq]
    rcases lt_trichotomy r s.length with h | h | h
    · rw [deformation_data_ideal_sheaf_smooth_resolution.pushout_center_below_source_length s t h]
      exact ideal_sheaf_comap_eq_ne_top _ _ (second_deriv_bound.2.1 r h)
    · subst h
      rw [deformation_data_ideal_sheaf_smooth_resolution.pushout_center_at_source_length s t]
      have hpos : 0 < t.length := by omega
      exact ideal_sheaf_comap_eq_ne_top _ _
        (comap_inv_preserves_not_top t.isoZero (t.center 0) (commute_bound 0 hpos))
    · rw [deformation_data_ideal_sheaf_smooth_resolution.pushout_center_beyond_source_length s t h]
      have hlt : r - s.length < t.length := by omega
      exact ideal_sheaf_comap_eq_ne_top _ _ (commute_bound (r - s.length) hlt)

theorem main_extension_preserves_property (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (wronskian_vanishing_membership : P T.dim) (S : torsion_data.{u}) (hV : S.good_hypotheses)
    (hO : ∀ x : ↥S.scheme, ideal_sheaf_order S.ideal x ≤ (S.mult : ℕ∞)) (h_dim_eq_sd : S.dim ≤ T.dim)
    (H : S.scheme.IdealSheafData) (hH : tale_covering_condition S.stratum_inclusion [H])
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (j : ℕ) (hj : j < S.boundary.length) (second_deriv_bound : valid_filtration_with_ideal_data S H s j) :
    valid_filtration_with_ideal_data S H
      (divisor_cover_construction.conditional_resolution_step hinv T (blowup_boundary_convergence.constant_family_selector A T) S s [] 0 j) (j + 1) := by
  classical
  have hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion) :=
    locally_of_finite_type_2 h_nonzero_points_sum S hV s s.length (le_refl s.length)
  have hm : 1 ≤ S.mult := hV.one_le_mult
  have hbj : j < (s.boundary s.length).length := by
    have h := deformation_data_ideal_sheaf_smooth_resolution.boundary_length_formula s s.length (le_refl s.length)
    omega
  have covering_condition : tale_covering_condition (s.proj s.length ≫ S.stratum_inclusion) (s.boundary s.length) := by
    have h := (h_nonzero_points_sum.resolution_hypothesis_2 S hV s.to_ideal_sheaf_data s.length (le_refl s.length)).tale_covering_3
    simp at h
    with_unfolding_all exact h
  have h_covering_condition_5 : tale_covering_condition (s.proj s.length ≫ S.stratum_inclusion)
      (([] : List ((s.obj s.length)).IdealSheafData) ++ (s.boundary s.length).drop 0) := by
    simpa using covering_condition
  have hVc : (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).good_hypotheses :=
    validity_preserved_under_construction h_nonzero_points_sum S hV s hft [] 0 h_covering_condition_5
  have h_dim_le_4 : (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).dim ≤ T.dim := by
    have h1 := h_nonzero_points_sum.resolution_hypothesis_5 S hV s.to_ideal_sheaf_data s.length (le_refl s.length)
    have h2 : (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).dim ≤ S.dim := by
      with_unfolding_all exact h1
    exact le_trans h2 h_dim_eq_sd
  have h_transpose_commute : P (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).dim := hmono _ _ h_dim_le_4 wronskian_vanishing_membership
  have o_in_class := stratification_lift_construction.blowup_result_has_property h_nonzero_points_sum S hV hm hO s hft [] 0 hVc
  have h_irred_poly := stratification_lift_construction.blowup_result_satisfies_condition h_nonzero_points_sum S hV hm hO s hft [] 0 hVc
  have boundary_eq_2 : (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).boundary = s.boundary s.length := by
    rw [atlas_tower_lift_construction.extend_scheme_boundary_eq]
    simp
  have j_lt_boundary_2 : j < (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).boundary.length := by
    rw [boundary_eq_2]
    exact hbj
  have upper_half_eq : j < (([] : List ((s.obj s.length)).IdealSheafData)
      ++ (s.boundary s.length).drop 0).length := by simpa using hbj
  have h_boundary_take_zero : ∀ D ∈ (s.boundary s.length).take 0,
      ideal_sheaf_vanishing_set (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅ := by
    intro D hD
    simp at hD
  obtain ⟨main_conjunction_third_group_holds, nu_sum_eq_m, hcos⟩ := stratification_lift_construction.recursive_step_with_extension h_nonzero_points_sum hinv T P A B j (hspec j)
    (blowup_boundary_convergence.constant_family_selector A T) (fun _ _ _ => rfl) S hV hm hO s [] 0 hft h_dim_le_4 h_transpose_commute hVc
    upper_half_eq h_boundary_take_zero
  obtain ⟨derivation_structure_standard_etale_charts, bv, _, implication_chain, _, nonarch_absval_prop, denom_clearing, zeta_derivation, _⟩ :=
    (hspec j).shape (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0) hVc h_transpose_commute o_in_class h_irred_poly j_lt_boundary_2
  have exists_index_x : ((atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).boundary.get ⟨j, j_lt_boundary_2⟩)
      = (s.boundary s.length)[j]'hbj := by
    simp only [List.get_eq_getElem]
    exact list_nth_eq_of_eq boundary_eq_2 j j_lt_boundary_2 hbj
  rw [nu_sum_eq_m]
  refine extend_preserves_property_at_succ h_nonzero_points_sum hinv S H hH s _ j hj hbj second_deriv_bound ?_ derivation_structure_standard_etale_charts ?_ ?_ ?_ ?_
  · intro i hi
    exact locally_noetherian_after_construction h_nonzero_points_sum S hV s hft [] 0 hVc
      (A j (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)) i hi
  · rw [implication_chain, exists_index_x]
    with_unfolding_all rfl
  · intro r hr
    by_cases hb : bv = true ∧ r = 0
    · obtain ⟨hb1, hb2⟩ := hb
      subst hb2
      exact Or.inr (nonarch_absval_prop hb1).2.2
    · exact Or.inl (denom_clearing r hr hb)
  · intro r h_r_le_r_prime
    have hrr' : r = (A j (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).length := h_r_le_r_prime
    subst hrr'
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx1, hx2⟩
    have hc := hcos ((A j (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).length) (le_refl _)
    have j_inv_variant_div : x ∈ ideal_sheaf_vanishing_set
        ((scheme_tower.to_diagram (A j (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).toblowup_sequence).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
          (s.ideal s.length) S.mult ((A j (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).length))
        S.mult := hx1
    rw [hc] at j_inv_variant_div
    have hmem : x ∈ ideal_sheaf_vanishing_set
        (tower_with_ideal_data.terminal_ideal (A j (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)))
        (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0).mult ∩
        (((derivation_structure_standard_etale_charts ((A j (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).length)).support) :
          Set ↥((A j (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).blowup_sequence_term
            ((A j (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0)).length))) := ⟨j_inv_variant_div, hx2⟩
    rw [zeta_derivation] at hmem
    exact hmem
  · intro r hr htop
    exact ((hspec j).center_nonempty (atlas_tower_lift_construction.extend_scheme_def S s hft [] 0) hVc h_transpose_commute o_in_class h_irred_poly
      j_lt_boundary_2 r hr).ne_empty
      ((AlgebraicGeometry.Scheme.IdealSheafData.eq_top_iff_support_empty _).1 htop)

abbrev boundary_chain_at_index (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses) (hinv : ideal_sheaf_data_compat_class.{u})
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (j : ℕ) :
    deformation_data_ideal_sheaf_smooth_resolution (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).stratum_inclusion
      (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).ideal (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).mult
      (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).boundary :=
  divisor_cover_construction.recursive_boundary_sequence hinv T (blowup_boundary_convergence.constant_family_selector A T)
    (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight) j

abbrev boundary_chain_full_length (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses) (hinv : ideal_sheaf_data_compat_class.{u})
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u}) :
    deformation_data_ideal_sheaf_smooth_resolution (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).stratum_inclusion
      (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).ideal (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).mult
      (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).boundary :=
  boundary_chain_at_index T boolean_component_weight hinv A (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).boundary.length

abbrev finite_type_extension (T : torsion_data.{u}) (boolean_component_weight : T.good_hypotheses) (hinv : ideal_sheaf_data_compat_class.{u})
    (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType
      ((boundary_chain_full_length T boolean_component_weight hinv A).proj (boundary_chain_full_length T boolean_component_weight hinv A).length ≫
        (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).stratum_inclusion)) : torsion_data.{u} :=
  atlas_tower_lift_construction.extend_scheme_def (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight) (boundary_chain_full_length T boolean_component_weight hinv A) hft
    [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T boolean_component_weight hinv A) (atlas_tower_lift_construction.atlas_ideal_sheaf_data T boolean_component_weight)]
    (atlas_tower_lift_construction.atlas_chart_object T boolean_component_weight).boundary.length

theorem boundary_sequence_satisfaction (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (h : blowup_boundary_convergence.valid_induction_hypothesis P T)
    (j : ℕ) (hj : j ≤ (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length) :
    valid_filtration_with_ideal_data (atlas_tower_lift_construction.atlas_chart_object T h.valid)
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid) (boundary_chain_at_index T h.valid hinv A j) j := by
  revert hj
  induction j with
  | zero =>
      intro _
      have h0 : boundary_chain_at_index T h.valid hinv A 0
          = trivial_tower_data (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion
              (atlas_tower_lift_construction.atlas_chart_object T h.valid).ideal
              (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult
              (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary :=
        atlas_tower_lift_construction.iterate_zero_eq hinv T (blowup_boundary_convergence.constant_family_selector A T)
          (atlas_tower_lift_construction.atlas_chart_object T h.valid)
      refine And.intro ?_ (And.intro ?_ ?_)
      · intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · rw [h0]
        intro i hi
        exact absurd hi (Nat.not_lt_zero i)
      · exact first_projection_preserves_property (atlas_tower_lift_construction.atlas_chart_object T h.valid)
          (boundary_chain_at_index T h.valid hinv A 0) (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)
          (membership_from_valid_data h_nonzero_points_sum P T h)
  | succ n ih =>
      intro hj
      have hn : n < (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length := hj
      have second_deriv_bound := ih (Nat.le_of_succ_le hj)
      have hsucc : boundary_chain_at_index T h.valid hinv A (n + 1)
          = divisor_cover_construction.conditional_resolution_step hinv T (blowup_boundary_convergence.constant_family_selector A T)
              (atlas_tower_lift_construction.atlas_chart_object T h.valid) (boundary_chain_at_index T h.valid hinv A n) [] 0 n :=
        atlas_tower_lift_construction.iterate_succ_eq hinv T (blowup_boundary_convergence.constant_family_selector A T)
          (atlas_tower_lift_construction.atlas_chart_object T h.valid) n
      rw [hsucc]
      exact main_extension_preserves_property h_nonzero_points_sum hinv P hmono A B hspec T h.dim_bound
        (atlas_tower_lift_construction.atlas_chart_object T h.valid) (restricted_stratum_nonempty h_nonzero_points_sum P T h)
        (ideal_multiplicity_bound_stratification_ideal_multiplicity h_nonzero_points_sum P T h) (h_nonzero_points_sum.restricted_scheme_dim_le_total T h.valid)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid) (membership_from_valid_data h_nonzero_points_sum P T h)
        (boundary_chain_at_index T h.valid hinv A n) n hn second_deriv_bound

private theorem list_take_element_predicate {α : Type*} (Q : α → Prop) :
    ∀ (L : List α) (n : ℕ),
      (∀ i : ℕ, i < n → ∀ hi : i < L.length, Q (L.get ⟨i, hi⟩)) → ∀ a ∈ L.take n, Q a := by
  intro L
  induction L with
  | nil =>
      intro n _ a ha
      simp at ha
  | cons b L ih =>
      intro n hQ a ha
      cases n with
      | zero => simp at ha
      | succ m =>
          have ha' : a ∈ b :: L.take m := ha
          rcases List.mem_cons.mp ha' with rfl | ha''
          · exact hQ 0 (Nat.succ_pos m) (by simp)
          · exact ih m
              (fun i hasFDeriv_im_of_hasDerivAt hi => hQ (i + 1) (Nat.succ_lt_succ hasFDeriv_im_of_hasDerivAt) (Nat.succ_lt_succ hi)) a ha''

theorem main_existence_finite_type_tower (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u}) (hinv : ideal_sheaf_data_compat_class.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (hspec : ∀ j : ℕ, boundary_step_inductive_hypothesis P j (A j) B)
    (T : torsion_data.{u}) (h : blowup_boundary_convergence.valid_induction_hypothesis P T) :
    ∃ hft : AlgebraicGeometry.LocallyOfFiniteType
        ((boundary_chain_full_length T h.valid hinv A).proj (boundary_chain_full_length T h.valid hinv A).length ≫
          (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion),
      ∃ _hV : (finite_type_extension T h.valid hinv A hft).good_hypotheses,
        P (finite_type_extension T h.valid hinv A hft).dim ∧
        ∃ main_conjunction_third_group_holds : (scheme_tower.to_diagram
            (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).tower_conditions
            ((boundary_chain_full_length T h.valid hinv A).proj (boundary_chain_full_length T h.valid hinv A).length ≫
              (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion)
            ((boundary_chain_full_length T h.valid hinv A).ideal (boundary_chain_full_length T h.valid hinv A).length)
            (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult
            ((boundary_chain_full_length T h.valid hinv A).boundary
              (boundary_chain_full_length T h.valid hinv A).length),
          atlas_tower_lift_construction.pullback_state T h.valid hinv (blowup_boundary_convergence.constant_family_selector A T) =
              (boundary_chain_full_length T h.valid hinv A).build_combined_tower
                (extract_stratification_sequence (atlas_tower_lift_construction.atlas_chart_object T h.valid)
                  (boundary_chain_full_length T h.valid hinv A)
                  hft
                  [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
                    (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
                  (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length
                  (A 0 (finite_type_extension T h.valid hinv A hft)) main_conjunction_third_group_holds) hinv ∧
            ∀ i ≤ (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence.length,
              ideal_sheaf_vanishing_set
                  ((scheme_tower.to_diagram
                      (A 0 (finite_type_extension T h.valid hinv A hft)).toblowup_sequence).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
                    ((boundary_chain_full_length T h.valid hinv A).ideal
                      (boundary_chain_full_length T h.valid hinv A).length)
                    (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult i)
                  (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult =
                ideal_sheaf_vanishing_set ((A 0 (finite_type_extension T h.valid hinv A hft)).ideal i)
                  (factorial_times_lcm (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult) := by
  have hV : (atlas_tower_lift_construction.atlas_chart_object T h.valid).good_hypotheses := restricted_stratum_nonempty h_nonzero_points_sum P T h
  have hO : ∀ x : ↥(atlas_tower_lift_construction.atlas_chart_object T h.valid).scheme,
      ideal_sheaf_order (atlas_tower_lift_construction.atlas_chart_object T h.valid).ideal x ≤
        ((atlas_tower_lift_construction.atlas_chart_object T h.valid).mult : ℕ∞) :=
    ideal_multiplicity_bound_stratification_ideal_multiplicity h_nonzero_points_sum P T h
  have hft : AlgebraicGeometry.LocallyOfFiniteType
      ((boundary_chain_full_length T h.valid hinv A).proj (boundary_chain_full_length T h.valid hinv A).length ≫
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion) :=
    locally_of_finite_type_2 h_nonzero_points_sum (atlas_tower_lift_construction.atlas_chart_object T h.valid) hV
      (boundary_chain_full_length T h.valid hinv A) (boundary_chain_full_length T h.valid hinv A).length (le_refl _)
  have hadm := regularity_from_valid_data h_nonzero_points_sum P T h
  have house_zero_eq_zero_house_function_and_theta_polynomials := first_projection_preserves_property (atlas_tower_lift_construction.atlas_chart_object T h.valid)
    (boundary_chain_full_length T h.valid hinv A) (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)
    (membership_from_valid_data h_nonzero_points_sum P T h)
  have h_regular_embedding_2 := boundary_chain_vanishing_ideal_membership h_nonzero_points_sum (atlas_tower_lift_construction.atlas_chart_object T h.valid)
    hV hO (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid) hadm (boundary_chain_full_length T h.valid hinv A) house_zero_eq_zero_house_function_and_theta_polynomials
    (boundary_chain_full_length T h.valid hinv A).length (le_refl _)
  have tale_covering : tale_covering_condition
      ((boundary_chain_full_length T h.valid hinv A).proj (boundary_chain_full_length T h.valid hinv A).length ≫
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).stratum_inclusion)
      ([divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
          (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)] ++
        ((boundary_chain_full_length T h.valid hinv A).boundary
          (boundary_chain_full_length T h.valid hinv A).length).drop
            (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length) := by
    exact h_regular_embedding_2
  have hVc : (finite_type_extension T h.valid hinv A hft).good_hypotheses :=
    validity_preserved_under_construction h_nonzero_points_sum (atlas_tower_lift_construction.atlas_chart_object T h.valid) hV
      (boundary_chain_full_length T h.valid hinv A) hft
      [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length tale_covering
  have hdim : (finite_type_extension T h.valid hinv A hft).dim ≤ T.dim := by
    have h1 := h_nonzero_points_sum.resolution_hypothesis_5 (atlas_tower_lift_construction.atlas_chart_object T h.valid) hV
      (boundary_chain_full_length T h.valid hinv A).to_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A).length
      (le_refl _)
    have h2 := h_nonzero_points_sum.restricted_scheme_dim_le_total T h.valid
    have h3 : (finite_type_extension T h.valid hinv A hft).dim ≤
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).dim := by
      with_unfolding_all exact h1
    exact le_trans h3 h2
  have hP : P (finite_type_extension T h.valid hinv A hft).dim := hmono _ _ hdim h.dim_bound
  have hj : 0 < ([divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
        (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)] ++
      ((boundary_chain_full_length T h.valid hinv A).boundary
        (boundary_chain_full_length T h.valid hinv A).length).drop
          (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length).length := by
    rw [List.singleton_append, List.length_cons]
    omega
  have second_deriv_bound := boundary_sequence_satisfaction h_nonzero_points_sum hinv P hmono A B hspec T h
    (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length (le_refl _)
  have htop : boundary_separation_condition (atlas_tower_lift_construction.atlas_chart_object T h.valid) (boundary_chain_full_length T h.valid hinv A)
      (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length := And.left second_deriv_bound
  have hsep : ∀ D ∈ ((boundary_chain_full_length T h.valid hinv A).boundary
        (boundary_chain_full_length T h.valid hinv A).length).take
          (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length,
      ideal_sheaf_vanishing_set ((boundary_chain_full_length T h.valid hinv A).ideal
            (boundary_chain_full_length T h.valid hinv A).length)
          (atlas_tower_lift_construction.atlas_chart_object T h.valid).mult ∩
        ((D.support : Set ↥((boundary_chain_full_length T h.valid hinv A).obj
          (boundary_chain_full_length T h.valid hinv A).length))) = ∅ :=
    list_take_element_predicate _ _ _ htop
  obtain ⟨main_conjunction_third_group_holds, heq, hcos⟩ := stratification_lift_construction.recursive_step_with_extension h_nonzero_points_sum hinv T P A B 0 (hspec 0)
    (blowup_boundary_convergence.constant_family_selector A T) (fun _ _ _ => rfl)
    (atlas_tower_lift_construction.atlas_chart_object T h.valid) hV hV.one_le_mult hO
    (boundary_chain_full_length T h.valid hinv A)
    [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
      (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
    (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length hft hdim hP hVc hj hsep
  have hcover : atlas_tower_lift_construction.pullback_state T h.valid hinv (blowup_boundary_convergence.constant_family_selector A T) =
      divisor_cover_construction.conditional_resolution_step hinv T (blowup_boundary_convergence.constant_family_selector A T)
        (atlas_tower_lift_construction.atlas_chart_object T h.valid) (boundary_chain_full_length T h.valid hinv A)
        [divisor_cover_construction.final_ideal_sheaf_data (boundary_chain_full_length T h.valid hinv A)
          (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)]
        (atlas_tower_lift_construction.atlas_chart_object T h.valid).boundary.length 0 :=
    atlas_tower_lift_construction.full_construction_eq hinv T (blowup_boundary_convergence.constant_family_selector A T)
      (atlas_tower_lift_construction.atlas_chart_object T h.valid) (atlas_tower_lift_construction.atlas_ideal_sheaf_data T h.valid)
  refine ⟨hft, hVc, hP, main_conjunction_third_group_holds, ?_, hcos⟩
  rw [hcover]
  exact heq

end stratification_ideal_multiplicity

end ideal_sheaf_smooth_resolution

end
