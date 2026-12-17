import Mathlib
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.closed_immersion_pullback
import Background.comap_subscheme_isomorphism
import Background.ideal_sheaf_conditions_2
import Background.scheme_cover_splicing
import Background.boundary_pair_structure
import Background.ideal_sheaf_decomposition
import Background.ideal_sheaf_comap
import Background.ideal_sheaf_validity
import Background.scaled_tower_valuation
import Background.isovariant_data_transport
import Background.boundary_support_sets
import Background.ideal_sheaf_cover_invariants
import Background.boundary_ideal_tower_data
import Background.ideal_sheaf_construction
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

structure certificate_structure (hinv : ideal_sheaf_data_compat_class.{u}) : Prop where
  cert : ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
    ∀ i < (resolve_structure_from_data hinv T).length,
      ideal_sheaf_relation ((resolve_structure_from_data hinv T).blowup_sequence_term i)
        ((resolve_structure_from_data hinv T).composed_projection i)
        ((resolve_structure_from_data hinv T).ideal i) T.mult
        ((resolve_structure_from_data hinv T).boundary_support_union i)
        ((resolve_structure_from_data hinv T).center i)
  center_nonempty : ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
    ∀ i < (resolve_structure_from_data hinv T).length,
      (((resolve_structure_from_data hinv T).center i).support :
        Set ↥((resolve_structure_from_data hinv T).blowup_sequence_term i)).Nonempty
  ideal_sheaf_construction_has_property : ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
    tower_with_ideal_data.terminal_ideal_is_top (resolve_structure_from_data hinv T)
  h_valid_tower : ∀ T : torsion_data.{u}, ideal_sheaf_list_equivalence.valid_triple T →
    ideal_sheaf_vanishing_set T.ideal T.mult = ∅ → (resolve_structure_from_data hinv T).length = 0

theorem empty_ideal_comap_eq {A B : Scheme.{u}} (h : A = B) (J : B.IdealSheafData)
    (c : ℕ) (left_kernel_of_one_minus_eps : ideal_sheaf_vanishing_set J c = ∅) : ideal_sheaf_vanishing_set (J.comap (eqToHom h)) c = ∅ := by
  rw [comap_preserves_vanishing_locus, left_kernel_of_one_minus_eps, Set.preimage_empty]

private theorem empty_ideal_comap_iso (hinv : ideal_sheaf_data_compat_class.{u}) {A B : Scheme.{u}}
    (e : A ≅ B) (J : B.IdealSheafData) (c : ℕ)
    (h : ideal_sheaf_vanishing_set (J.comap e.hom) c = ∅) : ideal_sheaf_vanishing_set J c = ∅ := by
  rw [hinv.smooth_comap_ideal_sheaf_sing_locus_pullback] at h
  have hb : ∀ y : ↥B, (e.hom) ((e.inv) y) = y := by
    intro y
    calc (e.hom) ((e.inv) y) = (e.inv ≫ e.hom) y := by simp
      _ = (𝟙 B) y := by rw [e.inv_hom_id]
      _ = y := by simp
  rw [← Set.not_nonempty_iff_eq_empty]
  rintro ⟨y, hy⟩
  have hmem : (e.inv) y ∈ ⇑e.hom ⁻¹' ideal_sheaf_vanishing_set J c := by
    have hby : (e.hom) ((e.inv) y) = y := hb y
    simp only [Set.mem_preimage, hby]
    exact hy
  rw [h] at hmem
  simp at hmem

theorem flip_length_zero (hinv : ideal_sheaf_data_compat_class.{u})
    (T : torsion_data.{u}) (f : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) (h : ideal_sheaf_vanishing_set T.ideal T.mult = ∅) :
    (resolution_main_result hinv T (restrict_to_bounded_dim T f)).length = 0 := by
  simp [resolution_main_result, h, empty_chain_length_zero]

abbrev next_step_ideal_sheaf_smooth_resolution (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (f : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) : torsion_data.{u} :=
  update_resolution_data T (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T f))
    ((resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T f)).ideal (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T f)).length) T.mult

abbrev next_step_data (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (f : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) :
    deformation_data_ideal_sheaf_smooth_resolution
      ((resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T f)).proj (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T f)).length ≫ T.stratum_inclusion)
      ((resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T f)).ideal (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T f)).length) T.mult
      ((resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T f)).boundary (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T f)).length) :=
  deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (resolve_structure_from_data hinv (next_step_ideal_sheaf_smooth_resolution hinv T f))

theorem flip_eq_composition (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (f : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) :
    final_resolution_with_inversion hinv T (restrict_to_bounded_dim T f) =
      (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T f)).build_combined_tower (next_step_data hinv T f) hinv :=
  ideal_sheaf_final_construction hinv T (restrict_to_bounded_dim T f)

private theorem center_support_nonempty_implies {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : tower_with_ideal_data p I m E) (i : ℕ)
    (kernel_nonzero : (((s.center i).support : Set ↥(s.blowup_sequence_term i))).Nonempty)
    (hc : ideal_sheaf_relation (s.blowup_sequence_term i) (s.composed_projection i) (s.ideal i) m (s.boundary_support_union i) (s.center i)) :
    has_nonempty_center_and_certificate m ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).tower_step_to_data i) := by
  refine ⟨?_, ?_⟩
  · exact kernel_nonzero
  · rw [deformation_data_ideal_sheaf_smooth_resolution.boundary_support_set_of_step]
    exact hc

private theorem subchain_length_bound {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : tower_with_ideal_data p I m E) (i : ℕ)
    (hi : i < (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).length) : i < s.length := by
  rwa [deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved] at hi

private theorem flip_center_property (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (h_nat_degree_bound_2 : certificate_structure hinv) {n : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : full_inductive_property (fun d => d ≤ n) A B) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (final_resolution_with_inversion hinv T (restrict_to_bounded_dim T A)).length) :
    has_nonempty_center_and_certificate T.mult ((final_resolution_with_inversion hinv T (restrict_to_bounded_dim T A)).tower_step_to_data i) := by
  have h_extend_scalars_2 := ideal_power_membership_under_dim_bound hG hinv hspec hT hdim
  rw [ideal_sheaf_final_construction hinv T (restrict_to_bounded_dim T A)] at hi ⊢
  refine deformation_data_ideal_sheaf_smooth_resolution.concat_preserves_transport_invariant _ _ hinv (fun D => has_nonempty_center_and_certificate T.mult D)
    (exists_has_nonempty_center_and_certificate hG.inductive_hypothesis_main_statement T.mult)
    (base_truncation_components_satisfy_measure hG hinv hspec hT hdim) ?_ i hi
  intro j hj
  have hj' := subchain_length_bound
    (resolve_structure_from_data hinv
      (update_resolution_data T (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A))
        ((resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).ideal (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).length) T.mult))
    j hj
  exact center_support_nonempty_implies
    (resolve_structure_from_data hinv
      (update_resolution_data T (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A))
        ((resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).ideal (resolve_multiplicity_sequence hinv T (restrict_to_bounded_dim T A)).length) T.mult))
    j
    (h_nat_degree_bound_2.center_nonempty _ h_extend_scalars_2 j hj')
    (h_nat_degree_bound_2.cert _ h_extend_scalars_2 j hj')

theorem flip_center_nonempty (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (h_nat_degree_bound_2 : certificate_structure hinv) {n : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : full_inductive_property (fun d => d ≤ n) A B) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (resolution_main_result hinv T (restrict_to_bounded_dim T A)).length) :
    (((resolution_main_result hinv T (restrict_to_bounded_dim T A)).center i).support :
      Set ↥((resolution_main_result hinv T (restrict_to_bounded_dim T A)).blowup_sequence_term i)).Nonempty := by
  by_cases kernel_nonzero : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty
  · rw [ideal_sheaf_final_eq_projection hinv T (restrict_to_bounded_dim T A) kernel_nonzero] at hi ⊢
    exact (deformation_data_ideal_sheaf_smooth_resolution.sequence_center_nonempty_and_certificate (final_resolution_with_inversion hinv T (restrict_to_bounded_dim T A)) T.mult
      (flip_center_property hG hinv h_nat_degree_bound_2 hspec hT hdim)).1 i hi
  · exact absurd (flip_length_zero hinv T A
      (Set.not_nonempty_iff_eq_empty.mp kernel_nonzero)) (by omega)

theorem flip_center_certificate (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (h_nat_degree_bound_2 : certificate_structure hinv) {n : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : full_inductive_property (fun d => d ≤ n) A B) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (hdim : T.dim ≤ n) (i : ℕ) (hi : i < (resolution_main_result hinv T (restrict_to_bounded_dim T A)).length) :
    ideal_sheaf_relation ((resolution_main_result hinv T (restrict_to_bounded_dim T A)).blowup_sequence_term i)
      ((resolution_main_result hinv T (restrict_to_bounded_dim T A)).composed_projection i)
      ((resolution_main_result hinv T (restrict_to_bounded_dim T A)).ideal i) T.mult
      ((resolution_main_result hinv T (restrict_to_bounded_dim T A)).boundary_support_union i)
      ((resolution_main_result hinv T (restrict_to_bounded_dim T A)).center i) := by
  by_cases kernel_nonzero : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty
  · rw [ideal_sheaf_final_eq_projection hinv T (restrict_to_bounded_dim T A) kernel_nonzero] at hi ⊢
    exact (deformation_data_ideal_sheaf_smooth_resolution.sequence_center_nonempty_and_certificate (final_resolution_with_inversion hinv T (restrict_to_bounded_dim T A)) T.mult
      (flip_center_property hG hinv h_nat_degree_bound_2 hspec hT hdim)).2 i hi
  · exact absurd (flip_length_zero hinv T A
      (Set.not_nonempty_iff_eq_empty.mp kernel_nonzero)) (by omega)

private theorem ideal_empty_index_eq {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (i j : ℕ) (h : i = j) (c : ℕ)
    (hh : ideal_sheaf_vanishing_set (d.ideal i) c = ∅) : ideal_sheaf_vanishing_set (d.ideal j) c = ∅ := by
  subst h
  exact hh

private theorem subchain_ideal_empty_transfer {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : tower_with_ideal_data p I m E) (c : ℕ) (h : ideal_sheaf_vanishing_set (s.ideal s.length) c = ∅) :
    ideal_sheaf_vanishing_set ((deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).ideal
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).length) c = ∅ := by
  rw [deformation_data_ideal_sheaf_smooth_resolution.tower_length_preserved, deformation_data_ideal_sheaf_smooth_resolution.ideal_preserved]
  exact h

private theorem char_ideal_empty_merge {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (t : deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (ht : ideal_sheaf_vanishing_set (t.ideal t.length) m = ∅) :
    ideal_sheaf_vanishing_set ((s.build_combined_tower t hinv).ideal (s.build_combined_tower t hinv).length) m = ∅ := by
  have hlen : (s.build_combined_tower t hinv).length = s.length + t.length :=
    deformation_data_ideal_sheaf_smooth_resolution.concat_length_eq s t hinv
  rcases Nat.eq_zero_or_pos t.length with h0 | hpos
  · refine ideal_empty_index_eq (s.build_combined_tower t hinv) s.length (s.build_combined_tower t hinv).length
      (by omega) m ?_
    rw [deformation_data_ideal_sheaf_smooth_resolution.combined_tower_ideal_eq, deformation_data_ideal_sheaf_smooth_resolution.pushout_ideal_within_source_length s t (le_refl s.length)]
    refine empty_ideal_comap_eq _ _ _ ?_
    have height_of_finite_family_nonneg : ideal_sheaf_vanishing_set (t.ideal 0) m = ∅ :=
      ideal_empty_index_eq t t.length 0 h0 m ht
    rw [t.derivation_closed_ideal_is_zero] at height_of_finite_family_nonneg
    exact empty_ideal_comap_iso hinv t.isoZero _ _ height_of_finite_family_nonneg
  · refine ideal_empty_index_eq (s.build_combined_tower t hinv) (s.length + t.length)
      (s.build_combined_tower t hinv).length hlen.symm m ?_
    rw [deformation_data_ideal_sheaf_smooth_resolution.ideal_at_boundary_index s t hinv hpos]
    exact empty_ideal_comap_eq _ _ _ ht

theorem flip_sequence_valid (hG : boundary_pair_structure.{u}) (hinv : ideal_sheaf_data_compat_class.{u})
    (h_nat_degree_bound_2 : certificate_structure hinv) {n : ℕ} {A B : uniform_family_type_ideal_sheaf_smooth_resolution.{u}}
    (hspec : full_inductive_property (fun d => d ≤ n) A B) {T : torsion_data.{u}} (hT : T.good_hypotheses)
    (hdim : T.dim ≤ n) :
    tower_with_ideal_data.terminal_ideal_is_top (resolution_main_result hinv T (restrict_to_bounded_dim T A)) := by
  by_cases kernel_nonzero : (ideal_sheaf_vanishing_set T.ideal T.mult).Nonempty
  · have h_extend_scalars_2 := ideal_power_membership_under_dim_bound hG hinv hspec hT hdim
    have hres := h_nat_degree_bound_2.ideal_sheaf_construction_has_property _ h_extend_scalars_2
    rw [tower_with_ideal_data.terminal_ideal_is_top_iff, tower_with_ideal_data.terminal_ideal_unfold] at hres
    rw [ideal_sheaf_final_eq_projection hinv T (restrict_to_bounded_dim T A) kernel_nonzero, tower_with_ideal_data.terminal_ideal_is_top_iff,
      tower_with_ideal_data.terminal_ideal_unfold, deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_length_eq,
      deformation_data_ideal_sheaf_smooth_resolution.to_ideal_sheaf_data_ideal_eq, ideal_sheaf_final_construction hinv T (restrict_to_bounded_dim T A)]
    exact char_ideal_empty_merge hinv _ _ (subchain_ideal_empty_transfer _ T.mult hres)
  · rw [tower_with_ideal_data.terminal_ideal_is_top_iff, tower_with_ideal_data.terminal_ideal_unfold,
      flip_length_zero hinv T A
        (Set.not_nonempty_iff_eq_empty.mp kernel_nonzero),
      tower_with_ideal_data.derivation_closed_ideal_is_zero, hinv.smooth_comap_ideal_sheaf_sing_locus_pullback,
      Set.not_nonempty_iff_eq_empty.mp kernel_nonzero, Set.preimage_empty]

end ideal_sheaf_smooth_resolution

end
