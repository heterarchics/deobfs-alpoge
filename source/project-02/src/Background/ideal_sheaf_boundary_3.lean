import Mathlib
import Background.noetherian_preservation
import Background.ideal_sheaf_comap_support_2
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_operations
import Background.saturation_ideal_localization
import Background.stalk_ideal_germ
import Background.ideal_sheaf_pullback
import Background.closed_immersion_pullback
import Background.list_take_sheaf_equiv
import Background.base_change_boundary
import Background.diagram_sequence_construction
import Background.boundary_resolution
import Background.blowup_ideal_cochain
import Background.monomial_ideal_ordering
import Background.ideal_sheaf_list_equiv
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.iterated_blowup_schemes
import Background.blowup_tower_ideal_compatibility
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

private theorem map_comap_identity_is_self {W : Scheme.{u}} (l : List W.IdealSheafData) :
    List.map (fun D : W.IdealSheafData => D.comap (𝟙 W)) l = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [Scheme.IdealSheafData.comap_id]

private theorem take_eraseIdx_append {α : Type*} (A : List α) (e : α) (j n : ℕ)
    (hj : j < A.length) (hn : n = A.length - 1) :
    List.take n ((A ++ [e]).eraseIdx j) = A.eraseIdx j := by
  subst hn
  have hlen : (A.eraseIdx j).length = A.length - 1 := by
    rw [List.length_eraseIdx, if_pos hj]
  rw [List.eraseIdx_append_of_lt_length hj, ← hlen, List.take_left]

private theorem eraseIdx_take_self {α : Type*} (A : List α) (j n : ℕ) (hj : j < A.length)
    (hn : n = A.length - 1) : List.take n (A.eraseIdx j) = A.eraseIdx j := by
  subst hn
  refine List.take_of_length_le ?_
  rw [List.length_eraseIdx, if_pos hj]

private theorem top_ideal_sheaf_pow_eq_top_ideal_sheaf_boundary_tower {Y : Scheme.{u}} (m : ℕ) :
    (⊤ : Y.IdealSheafData) ^ m = ⊤ := by
  rw [← Scheme.IdealSheafData.one_eq_top, one_pow]

private theorem colength_comap_commutes {X Y : Scheme.{u}} (g : Y ⟶ X)
    (A F : X.IdealSheafData) (F' : Y.IdealSheafData) (m : ℕ) (hF' : F' = F.comap g)
    (h_locally_principal_4 : locally_principal_ideal F') (hex : ∃ B : X.IdealSheafData, F ^ m * B = A) :
    twisted_gl_map (A.comap g) F' m = (twisted_gl_map A F m).comap g := by
  have h_equiv : F ^ m * twisted_gl_map A F m = A := ideal_quotient_by_power_spec A F m hex
  have bound_monotone_exponent : F' ^ m * (twisted_gl_map A F m).comap g = A.comap g := by
    rw [hF', ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_mul, h_equiv]
  have twisted_gl_identity : F' ^ m * twisted_gl_map (A.comap g) F' m = A.comap g :=
    ideal_quotient_by_power_spec (A.comap g) F' m ⟨_, bound_monotone_exponent⟩
  exact (h_locally_principal_4.pow m).ideal_sheaf_mul_cancellation_eq (twisted_gl_identity.trans bound_monotone_exponent.symm)

private theorem boundary_erase_idx_comap_flat {X Y : Scheme.{u}} (g : Y ⟶ X)
    (hX : AlgebraicGeometry.IsNoetherian X) (hY : AlgebraicGeometry.IsNoetherian Y)
    (homogeneous_lift_valuation_coefficient_matrix_encoding : AlgebraicGeometry.Flat g)
    (Z : X.IdealSheafData) (morphism_evaluation_at_points : normalized_blowup (𝟙 X) Z) (Z' : Y.IdealSheafData) (hZ' : Z' = Z.comap g)
    (B : List X.IdealSheafData) (E : List Y.IdealSheafData)
    (h_sup_le_sup : torsion_data.equivalent_non_top (List.map (fun D => D.comap g) B) E)
    (j : ℕ) (hj : j < B.length) (h_j_le_e : j < E.length)
    (h_intro_134 : List.take (j + 1) E = List.take (j + 1) (List.map (fun D => D.comap g) B)) :
    torsion_data.equivalent_non_top
      (List.take (E.length - 1)
        ((List.map (ideal_sheaf_data_ker_of_morphism (𝟙 Y) Z') (List.map (fun D => D.comap (𝟙 Y)) E)
          ++ [ideal_sheaf_data_comap (𝟙 Y) Z']).eraseIdx j))
      (List.map (fun D => D.comap g)
        (List.take (B.length - 1)
          ((List.map (ideal_sheaf_data_ker_of_morphism (𝟙 X) Z) (List.map (fun D => D.comap (𝟙 X)) B)
            ++ [ideal_sheaf_data_comap (𝟙 X) Z]).eraseIdx j))) := by
  have := hX
  have := hY
  have := homogeneous_lift_valuation_coefficient_matrix_encoding
  subst hZ'
  have hst : ∀ D : X.IdealSheafData,
      (ideal_sheaf_data_ker_of_morphism (𝟙 X) Z D).comap g
        = ideal_sheaf_data_ker_of_morphism (𝟙 Y) (Z.comap g) (D.comap g) := fun D =>
    blowup_comap_flat_pullback_noetherian (𝟙 X) g (𝟙 Y) g
      (CategoryTheory.IsPullback.id_vert g) Z D morphism_evaluation_at_points
  have hcomp : List.map ((fun D : X.IdealSheafData => D.comap g)
        ∘ ideal_sheaf_data_ker_of_morphism (𝟙 X) Z) B
      = List.map (ideal_sheaf_data_ker_of_morphism (𝟙 Y) (Z.comap g))
          (List.map (fun D : X.IdealSheafData => D.comap g) B) := by
    rw [List.map_map]
    exact List.map_congr_left (fun D _ => hst D)
  rw [map_comap_identity_is_self, map_comap_identity_is_self,
    take_eraseIdx_append (List.map (ideal_sheaf_data_ker_of_morphism (𝟙 Y) (Z.comap g)) E)
      (ideal_sheaf_data_comap (𝟙 Y) (Z.comap g)) j (E.length - 1) (by simpa using h_j_le_e) (by simp),
    take_eraseIdx_append (List.map (ideal_sheaf_data_ker_of_morphism (𝟙 X) Z) B)
      (ideal_sheaf_data_comap (𝟙 X) Z) j (B.length - 1) (by simpa using hj) (by simp),
    ← List.eraseIdx_map, List.map_map, hcomp]
  refine ((torsion_data.equivalent_non_top.map (ideal_sheaf_data_ker_of_morphism (𝟙 Y) (Z.comap g))
    (pullback_ideal_top_is_top (𝟙 Y) (Z.comap g)) h_sup_le_sup).eraseIdx_respects_relation j ?_).symm
  rw [← List.map_take, ← List.map_take, ← List.map_take, h_intro_134, List.map_take]

theorem smooth_base_change_ideal_sheaf_boundary_tower
    (gaussian_transformations : ∀ (T : torsion_data.{u}), T.good_hypotheses →
      (∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult = T.ideal)
    (blowup_down : ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (j : ℕ) (hj : j < T.boundary.length), normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
        ∀ (E' : List Y.IdealSheafData),
          torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (h_j_le_e : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary →
            ((T.pullback_structure Y q h).set_boundary E').good_hypotheses →
            T.multiplicity_bound_torsion_data_pullback_tower →
            boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e = (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h →
              restricted_ideal_at_boundary_j ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e =
                (restricted_ideal_at_boundary_j T j hj).comap h := by
  intro T hV Y q h aeval_homogeneous_scaling_span_integrality_transcendence hq E' h_sup_le_sup j hj h_j_le_e h_intro_134 hV' hO hpre
  have deriv_pair : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞) :=
    (torsion_data.multiplicity_bound_iff T).1 hO
  have hex : ∃ B : T.scheme.IdealSheafData, boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := gaussian_transformations T hV deriv_pair j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have h_locally_principal_4 : locally_principal_ideal (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e) := by
    have hb := blowup_down ((T.pullback_structure Y q h).set_boundary E') hV' j h_j_le_e
    have hc := invertible_pullback hb
    rwa [ideal_sheaf_data_comap_eq, Scheme.IdealSheafData.comap_id] at hc
  have key := colength_comap_commutes h T.ideal (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
      (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e) T.mult hpre h_locally_principal_4 hex
  simp only [restricted_ideal_at_boundary_j, ideal_sheaf_data_comap_eq, Scheme.IdealSheafData.comap_id]
  exact key

theorem boundary_erase_smooth_base_change
    (torsion_good_hypotheses : ∀ (T : torsion_data.{u}), T.good_hypotheses →
      (∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult = T.ideal)
    (blowup_down : ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (j : ℕ) (hj : j < T.boundary.length), normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) :
    ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
        ∀ (E' : List Y.IdealSheafData),
          torsion_data.equivalent_non_top (T.pullback_structure Y q h).boundary E' →
          ∀ (j : ℕ) (hj : j < T.boundary.length) (h_j_le_e : j < E'.length),
            List.take (j + 1) E' = List.take (j + 1) (T.pullback_structure Y q h).boundary →
            ((T.pullback_structure Y q h).set_boundary E').good_hypotheses →
            T.multiplicity_bound_torsion_data_pullback_tower →
            boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e = (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h →
              torsion_data.equivalent_non_top
                (List.take (E'.length - 1)
                  ((restricted_boundary_at_j ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e).eraseIdx j))
                (List.map (fun D => D.comap h)
                  (List.take (T.boundary.length - 1) ((restricted_boundary_at_j T j hj).eraseIdx j))) := by
  intro T hV Y q h aeval_homogeneous_scaling_span_integrality_transcendence hq E' h_sup_le_sup j hj h_j_le_e h_intro_134 hV' hO hpre
  have hsmooth : AlgebraicGeometry.Smooth h := aeval_homogeneous_scaling_span_integrality_transcendence
  have imag_part_bound : (T.pullback_structure Y q h).boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) T.boundary :=
    torsion_data.pullback_boundary T Y q h
  rw [imag_part_bound] at h_sup_le_sup h_intro_134
  exact boundary_erase_idx_comap_flat h hV.noetherian_scheme_from_condition hV'.noetherian_scheme_from_condition inferInstance
    (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (blowup_down T hV j hj)
    (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.pullback_structure Y q h).set_boundary E') j h_j_le_e) hpre
    T.boundary E' h_sup_le_sup j hj h_j_le_e h_intro_134

theorem trivial_when_comap_top
    (gaussian_transformations : ∀ (T : torsion_data.{u}), T.good_hypotheses →
      (∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult = T.ideal)
    (h_torsion_good : ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (j : ℕ) (hj : j < T.boundary.length), normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (hO : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (htop : (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h = ⊤) :
    (restricted_ideal_at_boundary_j T j hj).comap h = (ideal_comap_identity T).comap h := by
  have hex : ∃ B : T.scheme.IdealSheafData, boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := gaussian_transformations T hV hO j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have h_equiv : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * twisted_gl_map T.ideal (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.mult = T.ideal :=
    ideal_quotient_by_power_spec T.ideal (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.mult hex
  have bound_monotone_exponent := congrArg (fun I : T.scheme.IdealSheafData => I.comap h) h_equiv
  simp only [Scheme.IdealSheafData.comap_mul, Scheme.IdealSheafData.comap_pow, htop,
    top_ideal_sheaf_pow_eq_top_ideal_sheaf_boundary_tower, Scheme.IdealSheafData.top_mul] at bound_monotone_exponent
  simp only [restricted_ideal_at_boundary_j, ideal_comap_identity, ideal_sheaf_data_comap_eq,
    Scheme.IdealSheafData.comap_id]
  exact bound_monotone_exponent

theorem boundary_erase_eq_when_comap_top
    (torsion_good_hypotheses : ∀ (T : torsion_data.{u}), T.good_hypotheses →
      (∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult = T.ideal)
    (h_torsion_good : ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (j : ℕ) (hj : j < T.boundary.length), normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (j : ℕ) (hj : j < T.boundary.length) (Y : Scheme.{u}) (h : Y ⟶ T.scheme)
    (htop : (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap h = ⊤) :
    torsion_data.equivalent_non_top
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((restricted_boundary_at_j T j hj).eraseIdx j)))
      (List.map (fun D => D.comap h)
        (List.take (T.boundary.length - 1) ((boundary_comap_identity T).eraseIdx j))) := by
  have is_noetherian : AlgebraicGeometry.IsNoetherian T.scheme := hV.noetherian_scheme_from_condition
  have ideal_sheaf_prop : ∀ D : T.scheme.IdealSheafData,
      (ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) D).comap h = D.comap h := by
    intro D
    have hg : ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap (𝟙 T.scheme)).comap h = ⊤ := by
      rw [Scheme.IdealSheafData.comap_id]; exact htop
    have h2 := ideal_sheaf_data_comap_eq_when_support_trivial (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) D h hg
    rw [h2, Scheme.IdealSheafData.comap_id]
  have r_nonneg : restricted_boundary_at_j T j hj
      = List.map (ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
          (List.map (fun D : T.scheme.IdealSheafData => D.comap (𝟙 T.scheme)) T.boundary)
        ++ [ideal_sheaf_data_comap (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)] := rfl
  have hR : restricted_boundary_at_j T j hj
      = List.map (ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) T.boundary
        ++ [ideal_sheaf_data_comap (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)] := by
    rw [r_nonneg, map_comap_identity_is_self]
  have key : List.map (fun D : T.scheme.IdealSheafData => D.comap h)
        ((List.map (ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) T.boundary).eraseIdx j)
      = List.map (fun D : T.scheme.IdealSheafData => D.comap h) (T.boundary.eraseIdx j) := by
    rw [← List.eraseIdx_map, ← List.eraseIdx_map, List.map_map]
    congr 1
    exact List.map_congr_left (fun D _ => ideal_sheaf_prop D)
  rw [hR, boundary_comap_identity_eq_self T,
    take_eraseIdx_append
      (List.map (ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) T.boundary)
      (ideal_sheaf_data_comap (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) j (T.boundary.length - 1)
      (by simpa using hj) (by simp),
    eraseIdx_take_self T.boundary j (T.boundary.length - 1) hj rfl, key]
  exact ideal_sheaf_list_equivalence.perm_refl _

theorem fiber_base_change
    (gaussian_transformations : ∀ (T : torsion_data.{u}), T.good_hypotheses →
      (∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult = T.ideal)
    (blowup_down : ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (j : ℕ) (hj : j < T.boundary.length), normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (hO : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData)
    (h_equiv_boundary_2 : torsion_data.equivalent_non_top E' (T.base_change_along_field_ext K f).boundary)
    (h_j_le_e : j < E'.length)
    (h_boundary_take_2 : List.take (j + 1) E' = List.take (j + 1) (T.base_change_along_field_ext K f).boundary)
    (hV' : ((T.base_change_along_field_ext K f).set_boundary E').good_hypotheses)
    (hpre : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e =
      (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap (pullback_fst_specialization_map T K f)) :
    restricted_ideal_at_boundary_j ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e =
      (restricted_ideal_at_boundary_j T j hj).comap (pullback_fst_specialization_map T K f) := by
  have hex : ∃ B : T.scheme.IdealSheafData, boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * B = T.ideal := by
    obtain ⟨B, hB⟩ := gaussian_transformations T hV hO j hj
    refine ⟨B, ?_⟩
    rw [mul_comm]
    exact hB
  have h_locally_principal_4 : locally_principal_ideal (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e) := by
    have hb := blowup_down ((T.base_change_along_field_ext K f).set_boundary E') hV' j h_j_le_e
    have hc := invertible_pullback hb
    rwa [ideal_sheaf_data_comap_eq, Scheme.IdealSheafData.comap_id] at hc
  have key := colength_comap_commutes (pullback_fst_specialization_map T K f) T.ideal
      (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
      (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e) T.mult hpre h_locally_principal_4 hex
  simp only [restricted_ideal_at_boundary_j, ideal_sheaf_data_comap_eq, Scheme.IdealSheafData.comap_id]
  exact key

theorem boundary_erase_fiber_base_change
    (torsion_good_hypotheses : ∀ (T : torsion_data.{u}), T.good_hypotheses →
      (∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (j : ℕ) (hj : j < T.boundary.length),
        ∃ B : T.scheme.IdealSheafData, B * boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult = T.ideal)
    (blowup_down : ∀ (T : torsion_data.{u}), T.good_hypotheses →
      ∀ (j : ℕ) (hj : j < T.boundary.length), normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (T : torsion_data.{u}) (hV : T.good_hypotheses)
    (h_mult_bound_2 : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (j : ℕ) (hj : j < T.boundary.length) (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.base_change_along_field_ext K f).scheme.IdealSheafData)
    (h_sup_le_sup : torsion_data.equivalent_non_top E' (T.base_change_along_field_ext K f).boundary)
    (h_j_le_e : j < E'.length)
    (h_intro_134 : List.take (j + 1) E' = List.take (j + 1) (T.base_change_along_field_ext K f).boundary)
    (hV' : ((T.base_change_along_field_ext K f).set_boundary E').good_hypotheses)
    (hpre : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e =
      (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap (pullback_fst_specialization_map T K f)) :
    torsion_data.equivalent_non_top
      (List.take (E'.length - 1)
        ((restricted_boundary_at_j ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e).eraseIdx j))
      (List.map (fun D => D.comap (pullback_fst_specialization_map T K f))
        (List.take (T.boundary.length - 1) ((restricted_boundary_at_j T j hj).eraseIdx j))) := by
  have imag_part_bound : (T.base_change_along_field_ext K f).boundary
      = List.map (fun D : T.scheme.IdealSheafData => D.comap (pullback_fst_specialization_map T K f))
          T.boundary := torsion_data.base_change_boundary_eq T K f
  rw [imag_part_bound] at h_sup_le_sup h_intro_134
  exact boundary_erase_idx_comap_flat (pullback_fst_specialization_map T K f) hV.noetherian_scheme_from_condition
    hV'.noetherian_scheme_from_condition inferInstance
    (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (blowup_down T hV j hj)
    (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 ((T.base_change_along_field_ext K f).set_boundary E') j h_j_le_e) hpre
    T.boundary E' h_sup_le_sup.symm j hj h_j_le_e h_intro_134

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
