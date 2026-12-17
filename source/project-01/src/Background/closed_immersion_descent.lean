import Mathlib
import Background.blowup_factorization
import Background.pushforward_ideal_filtration
import Background.stalk_ideal_germ
import Background.noetherian_affine_morphisms
import Background.closed_immersion_pullback
import Background.borel_dimension_induction
import Background.boundary_step_multiplicity
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.resolution_sheaf_data
import Background.divisor_cover_construction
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

private theorem closed_immersion_relation_preserved_under_subscheme {S X : Scheme.{u}} (ι : S ⟶ X) [IsClosedImmersion ι]
    (B : blowup_sequence S) (B' : blowup_sequence X)
    (h : filtration_descends_along_closed_immersion ι (scheme_tower.to_diagram B).to_sphereLike B') : filtration_descends_along_closed_immersion ι B B' := by
  unfold filtration_descends_along_closed_immersion at h ⊢
  simp only [scheme_tower.to_sphereLike_map] at h
  exact h

private theorem heq_of_eq_for_L_applied_to_equal_args (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u}) {A B : torsion_data.{u}} (h : A = B) :
    HEq ((L A).toblowup_sequence) ((L B).toblowup_sequence) := by
  subst h
  exact HEq.rfl

theorem relation_holds_for_zero_length_subscheme_pair {S X : Scheme.{u}} (ι : S ⟶ X)
    [IsClosedImmersion ι] (existence_of_special_jets : blowup_sequence S) (B : blowup_sequence X)
    (hBS : existence_of_special_jets.length = 0) (hB : B.length = 0) :
    filtration_descends_along_closed_immersion ι existence_of_special_jets B := by
  have key : ∀ i : ℕ, i ≤ existence_of_special_jets.length → i = 0 := by
    intro i hi
    omega
  unfold filtration_descends_along_closed_immersion
  refine ⟨by omega, fun i hi =>
      eqToHom (congrArg existence_of_special_jets.blowup_sequence_term (key i hi)) ≫ existence_of_special_jets.isoZero.hom ≫ ι ≫ B.isoZero.inv ≫
        eqToHom (congrArg B.blowup_sequence_term (key i hi)).symm, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _
    infer_instance
  · simp
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)

theorem relation_preserved_under_subscheme_construction (T : torsion_data.{u}) (s : T.ultrafilter_limit_homomorphism)
    {Y : Scheme.{u}} (ι : T.scheme ⟶ Y) [IsClosedImmersion ι] (B : blowup_sequence Y)
    (h : filtration_descends_along_closed_immersion ι (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.to_sphereLike B) :
    filtration_descends_along_closed_immersion ι s.toblowup_sequence B := by
  rw [deformation_data_ideal_sheaf_smooth_resolution.tower_of_transform_eq_original] at h
  exact closed_immersion_relation_preserved_under_subscheme ι s.toblowup_sequence B h

namespace ideal_sheaf_boundary_tower

theorem comap_boundary_ideal_recovers_J (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (hasFDeriv_im_of_hasDerivAt : T.ideal = pushforward_ideal (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    (ideal_sheaf_boundary_tower.ideal_comap_identity T).comap (T.boundary.get ⟨j, hj⟩).subschemeι = J := by
  unfold ideal_sheaf_boundary_tower.ideal_comap_identity
  rw [Scheme.IdealSheafData.comap_id, hasFDeriv_im_of_hasDerivAt]
  exact ideal_sheaf_data_map_comap_eq _ J

theorem map_comap_boundary_erase_idx_equality (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
        (List.take (T.boundary.length - 1) ((ideal_sheaf_boundary_tower.boundary_comap_identity T).eraseIdx j)) =
      List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) (T.boundary.eraseIdx j) := by
  unfold ideal_sheaf_boundary_tower.boundary_comap_identity
  have h1 : List.map (fun D : T.scheme.IdealSheafData => D.comap (𝟙 T.scheme)) T.boundary
      = T.boundary := by
    simp [Scheme.IdealSheafData.comap_id]
  rw [h1]
  have hlen : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  rw [← hlen, List.take_length]

theorem subst_at_boundary_index_unfolds (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (hasFDeriv_im_of_hasDerivAt : T.ideal = pushforward_ideal (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    ideal_sheaf_boundary_tower.boundary_step_default T j hj =
      T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j)) := by
  have h1 := ideal_sheaf_boundary_tower.comap_boundary_ideal_recovers_J T j hj J hasFDeriv_im_of_hasDerivAt
  have h2 := ideal_sheaf_boundary_tower.map_comap_boundary_erase_idx_equality T j hj
  unfold ideal_sheaf_boundary_tower.boundary_step_default ideal_sheaf_boundary_tower.substitute_boundary_subscheme torsion_data.subst
  rw [h1, h2]

end ideal_sheaf_boundary_tower

theorem relation_holds_for_substituted_boundary_data (hres : existence_of_factorization_through_closed_immersion.{u})
    (second_deriv_bound : resolution_inductive_conditions hres noetherian_preservation_instance_exists)
    (n : ℕ) (L O : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    (hL : tower_induction_hypothesis (fun d => d < n) L O) (j : ℕ)
    (T : torsion_data.{u}) (hV : T.good_hypotheses) (hdim : T.dim ≤ n) (hO : T.multiplicity_bound_torsion_data_pullback_tower)
    (hD : ∀ hft : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion, T.finite_type_multiplicity_condition hft)
    (hj : j < T.boundary.length) (hm : T.mult = 1)
    (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData)
    (h_mul_le_mul_6 : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).good_hypotheses)
    (h_subst_boundary : (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
        ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) J
        (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (T.boundary.eraseIdx j))).dim < T.dim)
    (hasFDeriv_im_of_hasDerivAt : T.ideal = pushforward_ideal (T.boundary.get ⟨j, hj⟩).subschemeι J) :
    filtration_descends_along_closed_immersion (T.boundary.get ⟨j, hj⟩).subschemeι
      (L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j)))).toblowup_sequence
      ((build_resolution_data hres).borel_apply_strict L j T).toblowup_sequence := by
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    ideal_sheaf_boundary_tower.scheme_is_noetherian_ideal_sheaf_boundary_tower T hV
  by_cases hcs : ideal_sheaf_vanishing_set T.ideal T.mult = (∅ : Set ↥T.scheme)
  · have hsub : (↑T.ideal.support : Set ↥T.scheme) ⊆ ideal_sheaf_vanishing_set T.ideal T.mult := by
      intro x hx
      rw [hm]
      exact (ideal_sheaf_vanishing_one_iff_support T.ideal x).mpr hx
    rw [hcs] at hsub
    have hsupp : (↑T.ideal.support : Set ↥T.scheme) = ∅ := Set.subset_empty_iff.mp hsub
    have t_ideal_is_top : T.ideal = ⊤ :=
      (Scheme.IdealSheafData.eq_top_iff_support_empty T.ideal).mpr hsupp
    have h_ideal_eq_8 : J = ⊤ := by
      have h2 : (pushforward_ideal (T.boundary.get ⟨j, hj⟩).subschemeι J).comap
          (T.boundary.get ⟨j, hj⟩).subschemeι = J :=
        ideal_sheaf_data_map_comap_eq (T.boundary.get ⟨j, hj⟩).subschemeι J
      rw [← hasFDeriv_im_of_hasDerivAt, t_ideal_is_top] at h2
      rw [← h2]
      simp
    have h0 : ideal_sheaf_vanishing_set (⊤ : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData) 1
        = (∅ : Set ↥(T.boundary.get ⟨j, hj⟩).subscheme) := by
      simp [ideal_sheaf_vanishing_top_empty]
    have h_scaled_bound_11 : ideal_sheaf_vanishing_set
        (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).ideal
        (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).mult =
        (∅ : Set ↥(T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) J
          (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
            (T.boundary.eraseIdx j))).scheme) := by
      rw [torsion_data.subst_ideal_eq, torsion_data.subst_mult_eq, h_ideal_eq_8, hm]
      exact h0
    refine relation_holds_for_zero_length_subscheme_pair _ _ _ ?_ ?_
    · exact hL.h_valid_tower _ h_mul_le_mul_6 (lt_of_lt_of_le h_subst_boundary hdim) h_scaled_bound_11
    · exact empty_ideal_set_gives_zero_length hres n L j T hV hdim hO
        (hD hV.locally_finite_type_13) hj hcs
  · have h_boundary_ideal_2 : ideal_sheaf_boundary_tower.boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj = ⊤ :=
      second_deriv_bound.boundary_ideal_trivial_at_multiplicity_one T hV j hj J hm h_mul_le_mul_6 hasFDeriv_im_of_hasDerivAt
    rcases ideal_sheaf_boundary_tower.boundary_step_decomposition hres second_deriv_bound L j T hV hj hO
        (hD hV.locally_finite_type_13) hcs with
      ⟨-, hpr, h_kernel_nonzero_9, reduce_polynomial_identity_to_S⟩ | ⟨kernel_nonzero, -⟩
    · have hT : ideal_sheaf_boundary_tower.boundary_step_default T j hj =
          T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)) :=
        ideal_sheaf_boundary_tower.subst_at_boundary_index_unfolds T j hj J hasFDeriv_im_of_hasDerivAt
      have kernel_ball_eq : HEq ((L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)).toblowup_sequence)
          ((L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)))).toblowup_sequence) := heq_of_eq_for_L_applied_to_equal_args L hT
      have hE : (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)).toblowup_sequence =
          (L (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
            ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) J
            (List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
              (T.boundary.eraseIdx j)))).toblowup_sequence := eq_of_heq kernel_ball_eq
      rw [construction_compatibility, reduce_polynomial_identity_to_S h_kernel_nonzero_9, ← hE,
        scheme_tower.tow_eq_target]
      have inst : IsClosedImmersion (T.boundary.get ⟨j, hj⟩).subschemeι := inferInstance
      exact @relation_preserved_under_subscheme_construction (ideal_sheaf_boundary_tower.boundary_step_default T j hj)
        (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj)) T.scheme
        (T.boundary.get ⟨j, hj⟩).subschemeι inst _
        (lifted_filtration_preserves_property (T.boundary.get ⟨j, hj⟩).subschemeι
          (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data (L (ideal_sheaf_boundary_tower.boundary_step_default T j hj))).toscheme_tower
          hres noetherian_preservation_instance_exists hpr)
    · exact absurd h_boundary_ideal_2 kernel_nonzero

end ideal_sheaf_smooth_resolution

end
