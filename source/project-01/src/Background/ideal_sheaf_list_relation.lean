import Mathlib
import Background.pullback_naturality
import Background.scheme_tower_limits
import Background.ideal_sheaf_lcm_bound
import Background.ideal_sheaf_multiplicity
import Background.closed_immersion_pullback
import Background.flat_boundary_compatibility
import Background.ideal_sheaf_comap
import Background.diagram_morphism_tower
import Background.tow_structure_preserved
import Background.blowup_ideal_cochain
import Background.monomial_ideal_ordering
import Background.ideal_sheaf_local_span
import Background.ideal_sheaf_list_equiv
import Background.ideal_sheaf_pullback_tower
import Background.smooth_chain_reindex
import Background.ideal_sheaf_pullback_iso
import Background.resolution_inductive_hypothesis
import Background.ideal_sheaf_deriv_bound
import Background.ideal_sheaf_pullback_3
import Background.resolution_singularity_inductive
import Background.ideal_sheaf_pullback_4
import Background.filtration_iso_over_equiv
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.scheme_dim_invariant
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace stratified_ideal_sheaf_list

section Lists

variable {Y : Scheme.{u}}

theorem perm_refl (L : List Y.IdealSheafData) : torsion_data.equivalent_non_top L L :=
  torsion_data.equivalent_non_top.Le_refl L

theorem perm_symm {L L' : List Y.IdealSheafData}
    (h : torsion_data.equivalent_non_top L L') : torsion_data.equivalent_non_top L' L :=
  h.symm

theorem ideal_sheaf_list_relation_map (L : List Y.IdealSheafData) :
    torsion_data.equivalent_non_top (torsion_data.filter_non_top L) L := by
  rw [torsion_data.equivalent_non_top_iff]
  induction L with
  | nil => simp [torsion_data.filter_non_top]
  | cons D L h_cons_proof =>
    by_cases h : D = ⊤
    · simp [torsion_data.filter_non_top, h]
    · simp [torsion_data.filter_non_top, h]

theorem perm_append {L₁ L₂ L₁' L₂' : List Y.IdealSheafData}
    (h₁ : torsion_data.equivalent_non_top L₁ L₁')
    (h₂ : torsion_data.equivalent_non_top L₂ L₂') :
    torsion_data.equivalent_non_top (L₁ ++ L₂) (L₁' ++ L₂') :=
  h₁.computable_append_computable_function_closure_5 h₂

theorem ideal_sheaf_list_relation_cons {D : Y.IdealSheafData} {L L' : List Y.IdealSheafData}
    (h : torsion_data.equivalent_non_top L L') :
    torsion_data.equivalent_non_top (D :: L) (D :: L') :=
  perm_append (perm_refl [D]) h

theorem ideal_sheaf_list_relation_append_cancel {L₁ L₂ L₁' L₂' : List Y.IdealSheafData}
    (h : torsion_data.equivalent_non_top (L₁ ++ L₂) (L₁' ++ L₂'))
    (h₁ : torsion_data.equivalent_non_top L₁ L₁') :
    torsion_data.equivalent_non_top L₂ L₂' := by
  rw [torsion_data.equivalent_non_top_iff] at h h₁ ⊢
  rw [torsion_data.filter_non_top_append, torsion_data.filter_non_top_append, h₁] at h
  exact List.append_cancel_left h

theorem ideal_sheaf_top_related_to_nil :
    torsion_data.equivalent_non_top [(⊤ : Y.IdealSheafData)] ([] : List Y.IdealSheafData) := by
  rw [torsion_data.equivalent_non_top_iff]
  simp [torsion_data.filter_non_top]

private theorem ideal_sheaf_transform_top_singleton_is_nil {Z : Scheme.{u}} :
    torsion_data.filter_non_top [(⊤ : Z.IdealSheafData)] = [] := by
  simp [torsion_data.filter_non_top]

theorem ideal_list_append_top_equivalence {L L' : List Y.IdealSheafData}
    (h : torsion_data.equivalent_non_top L L') :
    torsion_data.equivalent_non_top (L ++ [(⊤ : Y.IdealSheafData)]) L' := by
  rw [torsion_data.equivalent_non_top_iff] at h ⊢
  rw [torsion_data.filter_non_top_append, h, ideal_sheaf_transform_top_singleton_is_nil, List.append_nil]

end Lists

@[reducible] noncomputable def ideal_sheaf_pullback_stratified_ideal_sheaf_list (S : torsion_data.{u}) {X' : Scheme.{u}}
    (q : X' ⟶ S.scheme) : torsion_data.{u} :=
  @torsion_data.mk S.base S.instField X' (q ≫ S.stratum_inclusion) (S.ideal.comap q) S.mult
    (torsion_data.filter_non_top (S.boundary.map fun D => D.comap q))

section Splitting

theorem ideal_sheaf_traversal_boundary_decomposition (R : torsion_data.{u})
    (t : deformation_data_ideal_sheaf_smooth_resolution R.stratum_inclusion R.ideal R.mult R.boundary) :
    t.boundary t.length =
      R.boundary.map (t.induced_hom t.length) ++
        t.iterated_boundary_list ([] : List R.scheme.IdealSheafData) t.length := by
  rw [← deformation_data_ideal_sheaf_smooth_resolution.tower_boundary_eq_pullback t t.length le_rfl, ← scheme_tower.pullback_ideal_sheaf_data_append,
    List.append_nil]

theorem ideal_sheaf_traversal_boundary_length_bound (R : torsion_data.{u})
    (t : deformation_data_ideal_sheaf_smooth_resolution R.stratum_inclusion R.ideal R.mult R.boundary) :
    R.boundary.length ≤ (t.boundary t.length).length := by
  have h : t.iterated_boundary_list R.boundary t.length = t.boundary t.length :=
    deformation_data_ideal_sheaf_smooth_resolution.tower_boundary_eq_pullback t t.length le_rfl
  have h3 : (t.boundary t.length).length = R.boundary.length + t.length := by
    rw [← h]
    exact scheme_tower.iterated_boundary_list_length _ _ _
  omega

theorem boundary_index_access (R : torsion_data.{u})
    (t : deformation_data_ideal_sheaf_smooth_resolution R.stratum_inclusion R.ideal R.mult R.boundary)
    (i : ℕ) (hi : i < R.boundary.length) :
    (t.boundary t.length)[i]'(lt_of_lt_of_le hi (ideal_sheaf_traversal_boundary_length_bound R t)) =
      t.induced_hom t.length (R.boundary[i]'hi) := by
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : i < (R.boundary.map (t.induced_hom t.length)).length := by
    simpa using hi
  have h := ideal_sheaf_traversal_boundary_decomposition R t
  rw [List.getElem_of_eq h, List.getElem_append_left map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, List.getElem_map]

theorem boundary_drop_equals_tail (R : torsion_data.{u})
    (t : deformation_data_ideal_sheaf_smooth_resolution R.stratum_inclusion R.ideal R.mult R.boundary) :
    (t.boundary t.length).drop R.boundary.length =
      t.iterated_boundary_list ([] : List R.scheme.IdealSheafData) t.length := by
  rw [ideal_sheaf_traversal_boundary_decomposition R t]
  exact List.drop_left' (by simp)

theorem boundary_take_equals_map (R : torsion_data.{u})
    (t : deformation_data_ideal_sheaf_smooth_resolution R.stratum_inclusion R.ideal R.mult R.boundary) :
    (t.boundary t.length).take R.boundary.length =
      R.boundary.map (t.induced_hom t.length) := by
  rw [ideal_sheaf_traversal_boundary_decomposition R t]
  simp

end Splitting

section Count

noncomputable def boundary_pullback_count (S : torsion_data.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (n : ℕ) : ℕ :=
  (torsion_data.filter_non_top ((S.boundary.take n).map fun D => D.comap q)).length

@[simp] theorem boundary_pullback_count_zero (S : torsion_data.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    boundary_pullback_count S q 0 = 0 := by
  simp [boundary_pullback_count, torsion_data.filter_non_top]

theorem boundary_pullback_count_trivial_comap (S : torsion_data.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (h_forall_lt_length : (S.boundary[i]'hi).comap q = ⊤) :
    boundary_pullback_count S q (i + 1) = boundary_pullback_count S q i := by
  have h : S.boundary.take (i + 1) = S.boundary.take i ++ S.boundary[i]?.toList :=
    List.take_add_one
  rw [List.getElem?_eq_getElem hi] at h
  have h_intro_140 : S.boundary.take (i + 1) = S.boundary.take i ++ [S.boundary[i]'hi] := h
  unfold boundary_pullback_count
  rw [h_intro_140]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [torsion_data.filter_non_top_append, h_forall_lt_length, ideal_sheaf_transform_top_singleton_is_nil, List.append_nil]

private theorem filter_singleton_nontrivial {Z : Scheme.{u}} (D : Z.IdealSheafData)
    (h : D ≠ ⊤) : torsion_data.filter_non_top [D] = [D] := by
  simp [torsion_data.filter_non_top, h]

theorem boundary_pullback_count_nontrivial_comap (S : torsion_data.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (w_mem : (S.boundary[i]'hi).comap q ≠ ⊤) :
    boundary_pullback_count S q (i + 1) = boundary_pullback_count S q i + 1 := by
  have h : S.boundary.take (i + 1) = S.boundary.take i ++ S.boundary[i]?.toList :=
    List.take_add_one
  rw [List.getElem?_eq_getElem hi] at h
  have h_intro_140 : S.boundary.take (i + 1) = S.boundary.take i ++ [S.boundary[i]'hi] := h
  unfold boundary_pullback_count
  rw [h_intro_140]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [torsion_data.filter_non_top_append, filter_singleton_nontrivial _ w_mem,
    List.length_append]
  simp

theorem boundary_pullback_count_full (S : torsion_data.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    boundary_pullback_count S q S.boundary.length = (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length := by
  have h : S.boundary.take S.boundary.length = S.boundary := by simp
  show (torsion_data.filter_non_top ((S.boundary.take S.boundary.length).map
      fun D => D.comap q)).length = (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length
  rw [h]

theorem boundary_pullback_count_lt_full (S : torsion_data.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (w_mem : (S.boundary[i]'hi).comap q ≠ ⊤) :
    boundary_pullback_count S q i < (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length := by
  have hsucc := boundary_pullback_count_nontrivial_comap S q i hi w_mem
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (S.boundary.map fun D => D.comap q) =
      ((S.boundary.take (i + 1)).map fun D => D.comap q) ++
        ((S.boundary.drop (i + 1)).map fun D => D.comap q) := by
    rw [← List.map_append, List.take_append_drop]
  have hlen : (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length =
      (torsion_data.filter_non_top ((S.boundary.take (i + 1)).map fun D => D.comap q)).length +
        (torsion_data.filter_non_top
          ((S.boundary.drop (i + 1)).map fun D => D.comap q)).length := by
    show (torsion_data.filter_non_top (S.boundary.map fun D => D.comap q)).length = _
    rw [map_commutes_homogeneous_component_linear_forms_and_integrality_conditions, torsion_data.filter_non_top_append, List.length_append]
  have h_ih_result_6 : boundary_pullback_count S q (i + 1) =
      (torsion_data.filter_non_top ((S.boundary.take (i + 1)).map fun D => D.comap q)).length := rfl
  omega

private theorem list_index_congruence.{v} {α : Type v} (l l' : List α) (n n' : ℕ)
    (hl : l = l') (hn : n = n') (h : n < l.length) (h' : n' < l'.length) :
    l[n]'h = l'[n']'h' := by
  subst hl
  subst hn
  rfl

private theorem list_append_head_index.{v} {α : Type v} :
    ∀ (A : List α) (x : α) (B : List α) (h : A.length < (A ++ x :: B).length),
      (A ++ x :: B)[A.length]'h = x := by
  intro A
  induction A with
  | nil => intro x B h; rfl
  | cons a t ih =>
      intro x B h
      have hb : t.length < (t ++ x :: B).length := by
        rw [List.length_append, List.length_cons]
        omega
      exact ih x B hb

private theorem filter_cons_nontrivial {Z : Scheme.{u}} (D : Z.IdealSheafData) (hD : D ≠ ⊤)
    (L : List Z.IdealSheafData) :
    torsion_data.filter_non_top (D :: L) = D :: torsion_data.filter_non_top L := by
  have h : torsion_data.filter_non_top ([D] ++ L)
      = torsion_data.filter_non_top [D] ++ torsion_data.filter_non_top L := by
    rw [torsion_data.filter_non_top_append]
  rw [filter_singleton_nontrivial D hD] at h
  simpa using h

theorem boundary_pullback_index_correspondence (S : torsion_data.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (w_mem : (S.boundary[i]'hi).comap q ≠ ⊤) :
    (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary[boundary_pullback_count S q i]'(boundary_pullback_count_lt_full S q i hi w_mem) =
      (S.boundary[i]'hi).comap q := by
  have h_annulus_bound : S.boundary.drop i = (S.boundary[i]'hi) :: S.boundary.drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  have hsplit : S.boundary
      = S.boundary.take i ++ ((S.boundary[i]'hi) :: S.boundary.drop (i + 1)) := by
    rw [← h_annulus_bound, List.take_append_drop]
  have ideal_map_stalk : S.boundary.map (fun D => D.comap q)
      = (S.boundary.take i).map (fun D => D.comap q)
        ++ ((S.boundary[i]'hi).comap q :: (S.boundary.drop (i + 1)).map (fun D => D.comap q)) := by
    conv_lhs => rw [hsplit]
    simp only [List.map_append, List.map_cons]
  have h_filter_non_top_2 : torsion_data.filter_non_top (S.boundary.map (fun D => D.comap q))
      = torsion_data.filter_non_top ((S.boundary.take i).map (fun D => D.comap q))
        ++ ((S.boundary[i]'hi).comap q ::
            torsion_data.filter_non_top ((S.boundary.drop (i + 1)).map (fun D => D.comap q))) := by
    rw [ideal_map_stalk, torsion_data.filter_non_top_append, filter_cons_nontrivial _ w_mem]
  have hlt : (torsion_data.filter_non_top ((S.boundary.take i).map (fun D => D.comap q))).length
      < (torsion_data.filter_non_top (S.boundary.map (fun D => D.comap q))).length := by
    rw [h_filter_non_top_2, List.length_append, List.length_cons]
    omega
  have hbound :
      (torsion_data.filter_non_top ((S.boundary.take i).map (fun D => D.comap q))).length
      < (torsion_data.filter_non_top ((S.boundary.take i).map (fun D => D.comap q))
          ++ ((S.boundary[i]'hi).comap q ::
            torsion_data.filter_non_top
              ((S.boundary.drop (i + 1)).map (fun D => D.comap q)))).length := by
    rw [List.length_append, List.length_cons]
    omega
  have product_valuation_bound_relation_valuation_construction : (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary
      = torsion_data.filter_non_top (S.boundary.map (fun D => D.comap q)) := rfl
  have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : boundary_pullback_count S q i
      = (torsion_data.filter_non_top ((S.boundary.take i).map (fun D => D.comap q))).length := rfl
  have main :
      (torsion_data.filter_non_top (S.boundary.map (fun D => D.comap q)))[
        (torsion_data.filter_non_top ((S.boundary.take i).map (fun D => D.comap q))).length]'hlt
        = (S.boundary[i]'hi).comap q :=
    (list_index_congruence _ _ _ _ h_filter_non_top_2 rfl hlt hbound).trans
      (list_append_head_index _ _ _ hbound)
  exact (list_index_congruence _ _ _ _ product_valuation_bound_relation_valuation_construction aeval_homogeneous_scalar_mul_polynomial_kernel_quotient (boundary_pullback_count_lt_full S q i hi w_mem) hlt).trans main

end Count

section Comparison

variable (S : torsion_data.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
  (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
  (s' : deformation_data_ideal_sheaf_smooth_resolution (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).ideal
      (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).mult (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary)
  (D : covering_data_ideal_sheaf_smooth_resolution q s'.to_ideal_sheaf_data.toblowup_sequence s.to_ideal_sheaf_data.toblowup_sequence)

theorem proj_compatibility_stratified_ideal_sheaf_list :
    D.top_stratum_inclusion ≫ s.proj s.length = s'.proj s'.length ≫ q := by
  have h := D.covering_data_terminal_pullback.w
  have e1 : s.to_ideal_sheaf_data.toblowup_sequence.stratum_inclusion s.to_ideal_sheaf_data.toblowup_sequence.length
      = s.proj s.length := tow_proj_index_eq s _
  have e2 : s'.to_ideal_sheaf_data.toblowup_sequence.stratum_inclusion s'.to_ideal_sheaf_data.toblowup_sequence.length
      = s'.proj s'.length := tow_proj_index_eq s' _
  rw [e1, e2] at h
  exact h

theorem comm_square_top_morphism :
    D.top_stratum_inclusion ≫ (s.proj s.length ≫ S.stratum_inclusion) =
      s'.proj s'.length ≫ (q ≫ S.stratum_inclusion) := by
  have h := proj_compatibility_stratified_ideal_sheaf_list S q s s' D
  have h2 : (D.top_stratum_inclusion ≫ s.proj s.length) ≫ S.stratum_inclusion
      = (s'.proj s'.length ≫ q) ≫ S.stratum_inclusion :=
    congrArg (fun f => CategoryStruct.comp f S.stratum_inclusion) h
  exact (Category.assoc D.top_stratum_inclusion (s.proj s.length) S.stratum_inclusion).symm.trans
    (h2.trans (Category.assoc (s'.proj s'.length) q S.stratum_inclusion))

theorem ideal_boundary_comap_decomposition [AlgebraicGeometry.Smooth q] (h_resolution_hyp : inductive_hypothesis_for_resolution.{u})
    (hV : S.good_hypotheses) (hV' : (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses) :
    s'.ideal s'.length = (s.ideal s.length).comap D.top_stratum_inclusion ∧
      torsion_data.equivalent_non_top (s'.boundary s'.length)
        ((s.boundary s.length).map fun A => A.comap D.top_stratum_inclusion) := by
  have flat_instance_6 : AlgebraicGeometry.Flat q := inferInstance
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    exact tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hV s.to_ideal_sheaf_data i hi
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    exact tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hV' s'.to_ideal_sheaf_data j hj
  exact covering_data_ideal_sheaf_smooth_resolution.flat_stratification_ideal_boundary_transfer s s' D rfl
    (ideal_sheaf_list_relation_map (S.boundary.map fun A => A.comap q)) hN hN'

private theorem comap_composable_stratified_ideal_sheaf_list {A B C : Scheme.{u}} (e : A ⟶ B) (f : A ⟶ C)
    (g : B ⟶ C) (h : e ≫ g = f) (M : C.IdealSheafData) :
    M.comap f = (M.comap g).comap e := by
  subst h
  simp [Scheme.IdealSheafData.comap_comp]

theorem iterated_comap_flat_commutes [AlgebraicGeometry.Flat q] (h_resolution_hyp : inductive_hypothesis_for_resolution.{u})
    (hV : S.good_hypotheses) (hV' : (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses) (M : S.scheme.IdealSheafData) :
    (s.induced_hom s.length M).comap D.top_stratum_inclusion = s'.induced_hom s'.length (M.comap q) := by
  have stratum_inclusion_eq : s.to_ideal_sheaf_data.toblowup_sequence.stratum_inclusion 0 = s.isoZero.hom := by
    rw [tow_proj_index_eq s 0, deformation_data_ideal_sheaf_smooth_resolution.proj_eq_diagram_proj,
      scheme_tower.proj_zero_2]
  have stratum_inclusion_zero : s'.to_ideal_sheaf_data.toblowup_sequence.stratum_inclusion 0 = s'.isoZero.hom := by
    rw [tow_proj_index_eq s' 0, deformation_data_ideal_sheaf_smooth_resolution.proj_eq_diagram_proj,
      scheme_tower.proj_zero_2]
  have hsq := covering_data_ideal_sheaf_smooth_resolution.cochain_arrow_commutes_with_structure D 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  rw [stratum_inclusion_eq, stratum_inclusion_zero] at hsq
  have hs : s.induced_hom 0 M = M.comap s.isoZero.hom := scheme_tower.pullback_ideal_sheaf_data_zero _ M
  have hs' : s'.induced_hom 0 (M.comap q) = (M.comap q).comap s'.isoZero.hom :=
    scheme_tower.pullback_ideal_sheaf_data_zero _ (M.comap q)
  have h1 : (M.comap q).comap s'.isoZero.hom = M.comap (s'.isoZero.hom ≫ q) :=
    (comap_composable_stratified_ideal_sheaf_list s'.isoZero.hom (s'.isoZero.hom ≫ q) q rfl M).symm
  have h2 : M.comap (s'.isoZero.hom ≫ q)
      = (M.comap s.isoZero.hom).comap (D.cochain_morphism_arrow 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    comap_composable_stratified_ideal_sheaf_list (D.cochain_morphism_arrow 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      (s'.isoZero.hom ≫ q) s.isoZero.hom hsq M
  have h3 : (M.comap s.isoZero.hom).comap (D.cochain_morphism_arrow 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      = (s.induced_hom 0 M).comap (D.cochain_morphism_arrow 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    congrArg (fun I : (s.obj 0).IdealSheafData =>
      I.comap (D.cochain_morphism_arrow 0 (Nat.zero_le _) 0 (Nat.zero_le _))) hs.symm
  have house_zero_eq_zero_house_function_and_theta_polynomials : s'.induced_hom 0 (M.comap q)
      = (s.induced_hom 0 M).comap (D.cochain_morphism_arrow 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    hs'.trans (h1.trans (h2.trans h3))
  refine (covering_data_ideal_sheaf_smooth_resolution.flat_ideal_sheaf_terminal_pullback D (fun i => s.induced_hom i M)
    (fun j => s'.induced_hom j (M.comap q)) ?_ ?_ house_zero_eq_zero_house_function_and_theta_polynomials ?_ ?_).symm
  · intro i hi
    exact tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hV s.to_ideal_sheaf_data i hi
  · intro j hj
    exact tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hV' s'.to_ideal_sheaf_data j hj
  · intro i _
    exact scheme_tower.pullback_ideal_sheaf_data_succ _ i M
  · intro j _
    exact scheme_tower.pullback_ideal_sheaf_data_succ _ j (M.comap q)

theorem boundary_comap_top_preserved [AlgebraicGeometry.Flat q] (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (hV : S.good_hypotheses) (hV' : (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses)
    (i : ℕ) (hi : i < S.boundary.length) (h_forall_lt_length : (S.boundary[i]'hi).comap q = ⊤) :
    ((s.boundary s.length)[i]'(lt_of_lt_of_le hi (ideal_sheaf_traversal_boundary_length_bound S s))).comap D.top_stratum_inclusion =
      ⊤ := by
  have h1 : (s.boundary s.length)[i]'(lt_of_lt_of_le hi (ideal_sheaf_traversal_boundary_length_bound S s))
      = s.induced_hom s.length (S.boundary[i]'hi) := boundary_index_access S s i hi
  have h2 := iterated_comap_flat_commutes S q s s' D h_nonzero_points_sum hV hV' (S.boundary[i]'hi)
  rw [h1, h2, h_forall_lt_length, scheme_tower.filtration_obj_top_is_top]
  rfl

theorem boundary_comap_index_shift [AlgebraicGeometry.Flat q] (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (hV : S.good_hypotheses) (hV' : (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses)
    (i : ℕ) (hi : i < S.boundary.length) (w_mem : (S.boundary[i]'hi).comap q ≠ ⊤) :
    ((s.boundary s.length)[i]'(lt_of_lt_of_le hi (ideal_sheaf_traversal_boundary_length_bound S s))).comap D.top_stratum_inclusion =
      (s'.boundary s'.length)[boundary_pullback_count S q i]'(lt_of_lt_of_le
        (boundary_pullback_count_lt_full S q i hi w_mem) (ideal_sheaf_traversal_boundary_length_bound (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s')) := by
  have h1 := boundary_index_access S s i hi
  have h2 := boundary_index_access (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' (boundary_pullback_count S q i)
    (boundary_pullback_count_lt_full S q i hi w_mem)
  have h3 := boundary_pullback_index_correspondence S q i hi w_mem
  rw [h1, h2, h3]
  exact iterated_comap_flat_commutes S q s s' D h_nonzero_points_sum hV hV' (S.boundary[i]'hi)

private theorem relation_extend_by_top {Y Z : Scheme.{u}}
    (f : Y.IdealSheafData → Z.IdealSheafData) (L : List Y.IdealSheafData) (n : ℕ)
    (hn : n < L.length) (hf : f (L[n]'hn) = ⊤) (M : List Z.IdealSheafData)
    (h : torsion_data.equivalent_non_top ((L.take n).map f) M) :
    torsion_data.equivalent_non_top ((L.take (n + 1)).map f) M := by
  rw [List.take_succ_eq_append_getElem hn, List.map_append, List.map_cons, List.map_nil, hf]
  exact ideal_list_append_top_equivalence h

private theorem relation_extend_by_match {Y Z : Scheme.{u}}
    (f : Y.IdealSheafData → Z.IdealSheafData) (L : List Y.IdealSheafData) (n : ℕ)
    (hn : n < L.length) (M : List Z.IdealSheafData) (m : ℕ) (hm : m < M.length)
    (hf : f (L[n]'hn) = M[m]'hm)
    (h : torsion_data.equivalent_non_top ((L.take n).map f) (M.take m)) :
    torsion_data.equivalent_non_top ((L.take (n + 1)).map f) (M.take (m + 1)) := by
  rw [List.take_succ_eq_append_getElem hn, List.take_succ_eq_append_getElem hm, List.map_append,
    List.map_cons, List.map_nil, hf]
  exact perm_append h (perm_refl _)

theorem boundary_take_relation [AlgebraicGeometry.Flat q] (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (hV : S.good_hypotheses) (hV' : (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses) :
    ∀ n : ℕ, n ≤ S.boundary.length →
      torsion_data.equivalent_non_top
        (((s.boundary s.length).take n).map fun A => A.comap D.top_stratum_inclusion)
        ((s'.boundary s'.length).take (boundary_pullback_count S q n)) := by
  intro n
  induction n with
  | zero =>
      intro _
      rw [boundary_pullback_count_zero]
      simp only [List.take_zero, List.map_nil]
      exact perm_refl _
  | succ n ih =>
      intro hn
      have hi : n < S.boundary.length := by omega
      have ihn := ih (le_of_lt hi)
      have hnlt : n < (s.boundary s.length).length :=
        lt_of_lt_of_le hi (ideal_sheaf_traversal_boundary_length_bound S s)
      by_cases h_forall_lt_length : (S.boundary[n]'hi).comap q = ⊤
      · have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : boundary_pullback_count S q (n + 1) = boundary_pullback_count S q n :=
          boundary_pullback_count_trivial_comap S q n hi h_forall_lt_length
        have htop : ((s.boundary s.length)[n]'hnlt).comap D.top_stratum_inclusion = ⊤ :=
          boundary_comap_top_preserved S q s s' D h_nonzero_points_sum hV hV' n hi h_forall_lt_length
        rw [aeval_homogeneous_scalar_mul_polynomial_kernel_quotient]
        exact relation_extend_by_top (fun A => A.comap D.top_stratum_inclusion)
          (s.boundary s.length) n hnlt htop _ ihn
      · have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient : boundary_pullback_count S q (n + 1) = boundary_pullback_count S q n + 1 :=
          boundary_pullback_count_nontrivial_comap S q n hi h_forall_lt_length
        have h_val_lt_one_3 : boundary_pullback_count S q n < (s'.boundary s'.length).length :=
          lt_of_lt_of_le (boundary_pullback_count_lt_full S q n hi h_forall_lt_length)
            (ideal_sheaf_traversal_boundary_length_bound (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s')
        have hgp : ((s.boundary s.length)[n]'hnlt).comap D.top_stratum_inclusion
            = (s'.boundary s'.length)[boundary_pullback_count S q n]'h_val_lt_one_3 :=
          boundary_comap_index_shift S q s s' D h_nonzero_points_sum hV hV' n hi h_forall_lt_length
        rw [aeval_homogeneous_scalar_mul_polynomial_kernel_quotient]
        exact relation_extend_by_match (fun A => A.comap D.top_stratum_inclusion)
          (s.boundary s.length) n hnlt (s'.boundary s'.length) (boundary_pullback_count S q n) h_val_lt_one_3 hgp ihn

private theorem relation_congruence_stratified_ideal_sheaf_list {Z : Scheme.{u}}
    {L L' M M' : List Z.IdealSheafData}
    (h : torsion_data.equivalent_non_top L M) (hL : L' = L) (hM : M' = M) :
    torsion_data.equivalent_non_top L' M' := by
  subst hL
  subst hM
  exact h

theorem boundary_drop_relation [AlgebraicGeometry.Flat q] (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (hV : S.good_hypotheses) (hV' : (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses) :
    torsion_data.equivalent_non_top
      ((s'.boundary s'.length).drop (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length)
      (((s.boundary s.length).drop S.boundary.length).map fun A => A.comap D.top_stratum_inclusion) := by
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    exact tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hV s.to_ideal_sheaf_data i hi
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    exact tower_with_ideal_data.tower_object_noetherian generic_freeness_condition_holds hV' s'.to_ideal_sheaf_data j hj
  have term_wrzedy : torsion_data.equivalent_non_top (s'.boundary s'.length)
      ((s.boundary s.length).map fun A => A.comap D.top_stratum_inclusion) :=
    (covering_data_ideal_sheaf_smooth_resolution.flat_stratification_ideal_boundary_transfer s s' D rfl
      (ideal_sheaf_list_relation_map (S.boundary.map fun A => A.comap q)) hN hN').2
  have h_intro_140 := boundary_take_relation S q s s' D h_nonzero_points_sum hV hV' S.boundary.length le_rfl
  rw [boundary_pullback_count_full] at h_intro_140
  have h_factorization_support : (s'.boundary s'.length).take (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length ++
      (s'.boundary s'.length).drop (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).boundary.length = s'.boundary s'.length :=
    List.take_append_drop _ _
  have hsplit : (((s.boundary s.length).take S.boundary.length).map fun A => A.comap D.top_stratum_inclusion) ++
      (((s.boundary s.length).drop S.boundary.length).map fun A => A.comap D.top_stratum_inclusion) =
      (s.boundary s.length).map fun A => A.comap D.top_stratum_inclusion := by
    rw [← List.map_append, List.take_append_drop]
  refine ideal_sheaf_list_relation_append_cancel ?_ h_intro_140.symm
  exact relation_congruence_stratified_ideal_sheaf_list term_wrzedy h_factorization_support hsplit

private theorem iterated_ideal_comap_smooth (k : Type u) [Field k] [IsNoetherianRing k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X)
    (homogeneous_submodule_as_span : AlgebraicGeometry.Smooth p) (hfp : AlgebraicGeometry.LocallyOfFiniteType p)
    (h_approx_cond_2 : AlgebraicGeometry.Smooth h)
    (hfc : AlgebraicGeometry.LocallyOfFiniteType (h ≫ p))
    (I : X.IdealSheafData) (m : ℕ) :
    ideal_sheaf_smooth_resolution.optimal_ideal_sheaf k (h ≫ p) (I.comap h) m = (ideal_sheaf_smooth_resolution.optimal_ideal_sheaf k p I m).comap h := by
  have := homogeneous_submodule_as_span
  have := hfp
  have := h_approx_cond_2
  have := hfc
  exact ideal_sheaf_smooth_resolution.multiplicity_comap_smooth_ideal_sheaf_smooth_resolution k p h I m

private theorem iterated_ideal_eq_of_eq (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p p' : X ⟶ Spec (CommRingCat.of k))
    (hf : AlgebraicGeometry.LocallyOfFiniteType p)
    (hf' : AlgebraicGeometry.LocallyOfFiniteType p')
    (hp : p = p') (I I' : X.IdealSheafData) (hI : I = I') (m : ℕ) :
    ideal_sheaf_smooth_resolution.optimal_ideal_sheaf k p I m = ideal_sheaf_smooth_resolution.optimal_ideal_sheaf k p' I' m := by
  subst hI
  subst hp
  rfl

theorem comap_smooth [AlgebraicGeometry.Smooth q] (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (hV : S.good_hypotheses) (hV' : (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses)
    (locally_finite_type_9 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (h_locally_finite_type_8 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion))
    (eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.stratum_inclusion)) :
    (stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction S s locally_finite_type_9).comap D.top_stratum_inclusion = stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8 := by
  have h_smooth_map : AlgebraicGeometry.Smooth D.top_stratum_inclusion := covering_data_ideal_sheaf_smooth_resolution.smooth_terminal_map D
  have hcomp : D.top_stratum_inclusion ≫ (s.proj s.length ≫ S.stratum_inclusion)
      = s'.proj s'.length ≫ (q ≫ S.stratum_inclusion) := comm_square_top_morphism S q s s' D
  have locally_finite_type_8 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (q ≫ S.stratum_inclusion)) := h_locally_finite_type_8
  have h_locally_finite_type_23 : AlgebraicGeometry.LocallyOfFiniteType
      (D.top_stratum_inclusion ≫ (s.proj s.length ≫ S.stratum_inclusion)) := by
    rw [hcomp]
    exact locally_finite_type_8
  have fiber_product_construction : s'.ideal s'.length = (s.ideal s.length).comap D.top_stratum_inclusion :=
    (ideal_boundary_comap_decomposition S q s s' D h_nonzero_points_sum hV hV').1
  have e1 := stratification_lift_construction.terminal_ideal_sheaf_data_unfold S s locally_finite_type_9
  have e2 := stratification_lift_construction.terminal_ideal_sheaf_data_unfold (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
  have h1 : (stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction S s locally_finite_type_9).comap D.top_stratum_inclusion
      = (ideal_sheaf_smooth_resolution.optimal_ideal_sheaf S.base (s.proj s.length ≫ S.stratum_inclusion) (s.ideal s.length)
          S.mult).comap D.top_stratum_inclusion :=
    congrArg (fun J : (s.obj s.length).IdealSheafData => J.comap D.top_stratum_inclusion) e1
  have h2 := iterated_ideal_comap_smooth S.base (s.proj s.length ≫ S.stratum_inclusion) D.top_stratum_inclusion
    eval_homogeneous_scaling_integral_nullstellensatz locally_finite_type_9 h_smooth_map h_locally_finite_type_23 (s.ideal s.length) S.mult
  have h3 := iterated_ideal_eq_of_eq S.base (D.top_stratum_inclusion ≫ (s.proj s.length ≫ S.stratum_inclusion))
    (s'.proj s'.length ≫ (q ≫ S.stratum_inclusion)) h_locally_finite_type_23 locally_finite_type_8 hcomp
    ((s.ideal s.length).comap D.top_stratum_inclusion) (s'.ideal s'.length) fiber_product_construction.symm S.mult
  have h4 : ideal_sheaf_smooth_resolution.optimal_ideal_sheaf S.base (s'.proj s'.length ≫ (q ≫ S.stratum_inclusion))
      (s'.ideal s'.length) S.mult = stratification_lift_construction.terminal_ideal_sheaf_data_stratification_lift_construction (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8 := e2.symm
  exact h1.trans (h2.symm.trans (h3.trans h4))

private theorem state_congruence {k : Type u} [inst : Field k] {X : Scheme.{u}}
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData}
    (hp : p = p') (hI : I = I') (hm : m = m') (hE : E = E') :
    torsion_data.mk k X p I m E = torsion_data.mk k X p' I' m' E' := by
  subst hp
  subst hI
  subst hm
  subst hE
  rfl

theorem comap_decomposition_stratified_ideal_sheaf_list [AlgebraicGeometry.Smooth q] (h_nonzero_points_sum : inductive_hypothesis_for_resolution.{u})
    (hV : S.good_hypotheses) (hV' : (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).good_hypotheses)
    (locally_finite_type_9 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (h_locally_finite_type_8 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q).stratum_inclusion))
    (eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep h_tau_10 : ℕ) :
    ((atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).pullback_structure (s'.obj s'.length)
          (D.top_stratum_inclusion ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion)
          D.top_stratum_inclusion).set_boundary
        (@List.append (s'.obj s'.length).IdealSheafData
          (extra.map fun A => A.comap D.top_stratum_inclusion)
          ((s'.boundary s'.length).drop h_tau_10)) =
      atlas_tower_lift_construction.extend_scheme_def (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
        (extra.map fun A => A.comap D.top_stratum_inclusion) h_tau_10 := by
  refine state_congruence (k := S.base) (inst := S.instField) (X := s'.obj s'.length)
    (p := D.top_stratum_inclusion ≫ (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).stratum_inclusion)
    (p' := (atlas_tower_lift_construction.extend_scheme_def (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
      (extra.map fun A => A.comap D.top_stratum_inclusion) h_tau_10).stratum_inclusion)
    (I := (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).ideal.comap D.top_stratum_inclusion)
    (I' := (atlas_tower_lift_construction.extend_scheme_def (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
      (extra.map fun A => A.comap D.top_stratum_inclusion) h_tau_10).ideal)
    (m := (atlas_tower_lift_construction.extend_scheme_def S s locally_finite_type_9 extra keep).mult)
    (m' := (atlas_tower_lift_construction.extend_scheme_def (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
      (extra.map fun A => A.comap D.top_stratum_inclusion) h_tau_10).mult)
    (E := @List.append (s'.obj s'.length).IdealSheafData
      (extra.map fun A => A.comap D.top_stratum_inclusion) ((s'.boundary s'.length).drop h_tau_10))
    (E' := (atlas_tower_lift_construction.extend_scheme_def (ideal_sheaf_pullback_stratified_ideal_sheaf_list S q) s' h_locally_finite_type_8
      (extra.map fun A => A.comap D.top_stratum_inclusion) h_tau_10).boundary)
    (hp := ?_) (hI := ?_) (hm := ?_) (hE := ?_)
  · simp only [stratification_lift_construction.thickening_data_base_scheme]
    exact comm_square_top_morphism S q s s' D
  · simp only [stratification_lift_construction.blowup_ideal_eq_target]
    exact comap_smooth S q s s' D h_nonzero_points_sum hV hV' locally_finite_type_9 h_locally_finite_type_8 eval_homogeneous_scaling_integral_nullstellensatz
  · rfl
  · rfl

end Comparison

end stratified_ideal_sheaf_list

end ideal_sheaf_smooth_resolution

end
