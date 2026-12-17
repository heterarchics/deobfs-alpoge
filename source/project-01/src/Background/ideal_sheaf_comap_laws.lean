import Mathlib
import Background.blowup_factorization
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_comap_support_3
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_filter_shift
import Background.stalk_ideal_germ
import Background.ideal_sheaf_power_iteration
import Background.closed_immersion_pullback
import Background.ideal_sheaf_scheme_hom
import Background.ideal_sheaf_tower_2
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.ideal_sheaf_boundary_step
import Background.ideal_sheaf_tower
import Background.ideal_sheaf_support_4
import Background.ideal_sheaf_normalization
import Background.list_map_inductive_step
import Background.ideal_sheaf_boundary_2
import Background.iterated_open_set_scheme
import Background.ideal_sheaf_smooth_tower
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.iterated_blowup_schemes
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_boundary_tower

private theorem comap_append_top_unchanged {X : Scheme.{u}} (L : List X.IdealSheafData)
    (D : X.IdealSheafData) (hD : D = ⊤) : filter_non_top_ideals_ideal_sheaf_smooth_resolution (L ++ [D]) = filter_non_top_ideals_ideal_sheaf_smooth_resolution L := by
  subst hD
  unfold filter_non_top_ideals_ideal_sheaf_smooth_resolution
  simp [List.filter_append]

private theorem comap_identity_is_self {X : Scheme.{u}} (I : X.IdealSheafData) (g : X ⟶ X)
    (hg : g = CategoryTheory.CategoryStruct.id X) : I.comap g = I := by
  subst hg
  exact Scheme.IdealSheafData.comap_id I

private theorem map_comap_identity_is_self {X : Scheme.{u}} (L : List X.IdealSheafData) :
    List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id X)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
      rw [List.map_cons, ih]
      exact congrArg (fun D => D :: l) (Scheme.IdealSheafData.comap_id a)

private theorem comap_composition_law {A B C E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (D : E.IdealSheafData) :
    D.comap (CategoryTheory.CategoryStruct.comp f (CategoryTheory.CategoryStruct.comp g h))
      = ((D.comap h).comap g).comap f := by
  rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]

private theorem map_comap_composition_law {A B C E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ E)
    (L : List E.IdealSheafData) :
    List.map (fun D => D.comap f)
        (List.map (fun D => D.comap g) (List.map (fun D => D.comap h) L))
      = List.map (fun D => ((D.comap h).comap g).comap f) L := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, ih]

private theorem ker_composed_with_open_embedding {A B C : Scheme.{u}} (e : A ≅ B) (V : B.Opens)
    (g : B ⟶ C) :
    Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (e.hom ⁻¹ᵁ V))
        (CategoryTheory.CategoryStruct.comp e.hom g))
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι V) g) := by
  have : IsIso (e.hom ∣_ V) := inferInstance
  have h1 : CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (e.hom ⁻¹ᵁ V))
      (CategoryTheory.CategoryStruct.comp e.hom g)
      = CategoryTheory.CategoryStruct.comp (e.hom ∣_ V)
        (CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι V) g) := by
    rw [← CategoryTheory.Category.assoc (e.hom ∣_ V) (Scheme.Opens.ι V) g, morphismRestrict_ι,
      CategoryTheory.Category.assoc]
  rw [h1]
  exact Scheme.Hom.ker_comp_of_isIso ..

private theorem kernel_eq_under_ideal_sheaf_data_eq {X : Scheme.{u}} (Z J Z' J' : X.IdealSheafData)
    (morphism_evaluation_at_points : Z' = Z) (left_kernel_of_one_minus_eps : J' = J) :
    Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
        (Scheme.Opens.ι ((TopologicalSpace.Opens.map J'.subschemeι.base).obj Z'.support.compl))
        J'.subschemeι)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
        (Scheme.Opens.ι ((TopologicalSpace.Opens.map J.subschemeι.base).obj Z.support.compl))
        J.subschemeι) := by
  subst morphism_evaluation_at_points
  subst left_kernel_of_one_minus_eps
  rfl

private def boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    (boundary_step_with_provided_data T j hj).scheme ⟶ T.scheme :=
  (T.boundary.get ⟨j, hj⟩).subschemeι

private theorem ideal_sheaf_data_eq_comap_mult (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    restricted_ideal_at_boundary_j T j hj =
      scale_lattice_mod_M ((T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme)).comap
          (CategoryTheory.CategoryStruct.id T.scheme))
        (ideal_sheaf_data_comap (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) T.mult :=
  rfl

private theorem boundary_list_eq_map_erase_append (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    restricted_boundary_at_j T j hj =
      List.map (ideal_sheaf_data_ker_of_morphism (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
          (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) ++
        [ideal_sheaf_data_comap (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)] :=
  rfl

private theorem boundary_of_step_eq_map_comap_erase (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    (boundary_step_with_provided_data T j hj).boundary =
      List.map (fun D => D.comap (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj))
        (List.take (T.boundary.length - 1) ((restricted_boundary_at_j T j hj).eraseIdx j)) :=
  rfl

private theorem ideal_eq_comap_under_identity {X : Scheme.{u}} (I Z J : X.IdealSheafData)
    (m : ℕ) (left_kernel_of_one_minus_eps : Z ^ m * J = I) (f g : X ⟶ X)
    (hf : f = CategoryTheory.CategoryStruct.id X)
    (hg : g = CategoryTheory.CategoryStruct.id X) :
    ideal_sheaf_data_comap f Z ^ m * J = (I.comap g).comap f := by
  have h1 : ideal_sheaf_data_comap f Z = Z := by
    rw [ideal_sheaf_data_comap_eq]
    exact comap_identity_is_self Z f hf
  have h2 : (I.comap g).comap f = I := by
    rw [comap_identity_is_self I g hg]
    exact comap_identity_is_self I f hf
  rw [h1, h2]
  exact left_kernel_of_one_minus_eps

private theorem support_subset_preserved_under_comap_identity {X : Scheme.{u}} (I Z : X.IdealSheafData)
    (m : ℕ) (h : ((Z.support : Set ↥X)) ⊆ ideal_sheaf_vanishing_set I m) (g : X ⟶ X)
    (hg : g = CategoryTheory.CategoryStruct.id X) :
    ((Z.support : Set ↥X)) ⊆ ideal_sheaf_vanishing_set (I.comap g) m := by
  rw [comap_identity_is_self I g hg]
  exact h

private theorem ideal_sheaf_data_eq_ideal (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    restricted_ideal_at_boundary_j T j hj = scale_lattice_mod_M T.ideal (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.mult := by
  have h1 : (T.ideal.comap (CategoryTheory.CategoryStruct.id T.scheme)).comap
      (CategoryTheory.CategoryStruct.id T.scheme) = T.ideal := by
    rw [comap_identity_is_self T.ideal (CategoryTheory.CategoryStruct.id T.scheme) rfl]
    exact comap_identity_is_self T.ideal (CategoryTheory.CategoryStruct.id T.scheme) rfl
  have h2 : ideal_sheaf_data_comap (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
      = boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj := by
    rw [ideal_sheaf_data_comap_eq]
    exact comap_identity_is_self (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (CategoryTheory.CategoryStruct.id T.scheme) rfl
  rw [ideal_sheaf_data_eq_comap_mult, h1, h2]

private theorem boundary_element_power_times_ideal_eq_T_ideal (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (hfac : ∃ J, boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * J = T.ideal) :
    boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * restricted_ideal_at_boundary_j T j hj = T.ideal := by
  rw [ideal_sheaf_data_eq_ideal]
  exact ideal_quotient_by_power_spec T.ideal (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.mult hfac

private theorem smooth_finite_type_mult_bound_preserved (T : torsion_data.{u})
    [AlgebraicGeometry.Smooth T.stratum_inclusion] [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
    (add_order_eq_n_2 : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (h_u_exists_4 : ideal_sheaf_power_condition T.base T.stratum_inclusion T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (hfac : ∃ J, boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * J = T.ideal) :
    ideal_sheaf_power_condition T.base T.stratum_inclusion (restricted_ideal_at_boundary_j T j hj) T.mult :=
  smooth_factorization_preserves_multiplicity_bound T.base T.stratum_inclusion (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.ideal (restricted_ideal_at_boundary_j T j hj) T.mult
    (boundary_element_power_times_ideal_eq_T_ideal T j hj hfac).symm add_order_eq_n_2 h_u_exists_4

private theorem projection_composition_with_scheme_morphism (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (t : ℕ) :
    truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t =
      CategoryTheory.CategoryStruct.comp ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t)
        T.stratum_inclusion :=
  rfl

private def step_open_complement_of_support (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    ((boundary_step_with_provided_data T j hj).scheme).Opens :=
  (TopologicalSpace.Opens.map (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj).base).obj (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support.compl

private def iso_zero_preimage_open (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism) : (s.toblowup_sequence.blowup_sequence_term 0).Opens :=
  s.isoZero.hom ⁻¹ᵁ step_open_complement_of_support T j hj

private theorem membership_in_iso_zero_preimage_iff_not_in_support (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism) (x : ↥(s.toblowup_sequence.blowup_sequence_term 0)) :
    x ∈ (iso_zero_preimage_open T j hj s : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)) ↔
      (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj (s.isoZero.hom x)) ∉ ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme) :=
  Iff.rfl

private theorem iso_zero_preimage_is_closed (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme))) :
    IsClosed ((iso_zero_preimage_open T j hj s : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) := by
  have h1 : ((iso_zero_preimage_open T j hj s : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)))
      = (⇑s.isoZero.hom ⁻¹' (⇑(boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj) ⁻¹'
          ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme)))ᶜ := rfl
  rw [h1]
  exact (hopen.preimage (Scheme.Hom.continuous s.isoZero.hom)).isClosed_compl

private theorem ideal_support_subset_iso_zero_preimage (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (add_order_eq_n_2 : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (hfac : ∃ J, boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * J = T.ideal) :
    (((s.ideal 0).support : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) ⊆
      ((iso_zero_preimage_open T j hj s : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) := by
  intro x hx
  have h_ideal_decomposition : T.ideal = boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * restricted_ideal_at_boundary_j T j hj :=
    (boundary_element_power_times_ideal_eq_T_ideal T j hj hfac).symm
  have h1 : s.ideal 0 = ((boundary_step_with_provided_data T j hj).ideal).comap s.isoZero.hom := s.derivation_closed_ideal_is_zero
  rw [h1] at hx
  have h2 : s.isoZero.hom x ∈ (((boundary_step_with_provided_data T j hj).ideal).support : Set _) :=
    (Scheme.IdealSheafData.comap_support_iff ..).1 hx
  have h3 : boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj (s.isoZero.hom x) ∈ ((restricted_ideal_at_boundary_j T j hj).support : Set _) :=
    (Scheme.IdealSheafData.comap_support_iff ..).1 h2
  have hfin : (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj (s.isoZero.hom x))
      ∉ ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme) := by
    intro hmem
    exact factorization_support_disjointness (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.ideal
      (restricted_ideal_at_boundary_j T j hj) T.mult h_ideal_decomposition add_order_eq_n_2 hmem h3
  exact (membership_in_iso_zero_preimage_iff_not_in_support T j hj s x).mpr hfin

private theorem boundary_membership_preserved (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme]
    (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (tale_covering_cond_3 : tale_covering_condition T.stratum_inclusion T.boundary)
    (h_regular_embedding_2 : locally_generated_by_chart T.stratum_inclusion (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.boundary) :
    tale_covering_condition T.stratum_inclusion (restricted_boundary_at_j T j hj) := by
  have hE : tale_covering_condition T.stratum_inclusion
      (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) := by
    rw [map_comap_identity_is_self]
    exact tale_covering_cond_3
  have h_pow_le_e : locally_generated_by_chart T.stratum_inclusion (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
      (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) := by
    rw [map_comap_identity_is_self]
    exact h_regular_embedding_2
  have h := well_ordering_preserved_under_comap T.stratum_inclusion
    (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
    (List.map (fun D => D.comap (CategoryTheory.CategoryStruct.id T.scheme)) T.boundary) hb hE h_pow_le_e
  rw [CategoryTheory.Category.id_comp] at h
  rw [boundary_list_eq_map_erase_append]
  exact h

private theorem extended_boundary_length_gt_index (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    j < (restricted_boundary_at_j T j hj).length := by
  rw [boundary_list_eq_map_erase_append, List.length_append, List.length_map, List.length_map,
    List.length_singleton]
  omega

private theorem extended_boundary_formula (T : torsion_data.{u}) (j : ℕ)
    (hj : j < T.boundary.length) :
    restricted_boundary_at_j T j hj =
      List.map (ideal_sheaf_data_ker_of_morphism (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
          T.boundary ++
        [ideal_sheaf_data_comap (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)] := by
  rw [boundary_list_eq_map_erase_append, map_comap_identity_is_self]

private theorem mapped_boundary_length_gt_index (T : torsion_data.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    j < (List.map (ideal_sheaf_data_ker_of_morphism (CategoryTheory.CategoryStruct.id T.scheme)
      (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) T.boundary).length := by
  rw [List.length_map]
  exact hj

private theorem scheme_hom_composition_identity (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    lifted_closed_morphism T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hres hno hpr
        (iso_zero_preimage_open T j hj s) 0 =
      CategoryTheory.CategoryStruct.comp (Scheme.Opens.ι (iso_zero_preimage_open T j hj s))
        (CategoryTheory.CategoryStruct.comp s.isoZero.hom (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj)) := by
  have e0 := tower_zero_morphism_eq_subscheme_inclusion hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr
  rw [lifted_closed_morphism_unfold]
  exact congrArg (fun g => CategoryTheory.CategoryStruct.comp
    (Scheme.Opens.ι (iso_zero_preimage_open T j hj s)) g) e0

private theorem ideal_sheaf_comap_identity (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (D : T.scheme.IdealSheafData) :
    D.comap (lifted_closed_morphism T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hres hno hpr
        (iso_zero_preimage_open T j hj s) 0) =
      ((D.comap (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj)).comap s.isoZero.hom).comap
        (Scheme.Opens.ι (iso_zero_preimage_open T j hj s)) := by
  refine Eq.trans (congrArg (fun f => D.comap f)
    (scheme_hom_composition_identity hres hno T j hj s hpr)) ?_
  exact comap_composition_law (Scheme.Opens.ι (iso_zero_preimage_open T j hj s)) s.isoZero.hom (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj) D

private theorem boundary_element_is_kernel (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    (restricted_boundary_at_j T j hj)[j]'(extended_boundary_length_gt_index T j hj) =
      Scheme.Hom.ker (lifted_closed_morphism T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hres hno
        hpr (iso_zero_preimage_open T j hj s) 0) := by
  have hL : (restricted_boundary_at_j T j hj)[j]'(extended_boundary_length_gt_index T j hj)
      = ideal_sheaf_data_ker_of_morphism (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
          (T.boundary.get ⟨j, hj⟩) := by
    simp only [extended_boundary_formula T j hj, List.get_eq_getElem]
    rw [List.getElem_append_left (mapped_boundary_length_gt_index T j hj), List.getElem_map]
  have hA : ideal_sheaf_data_ker_of_morphism (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)
        (T.boundary.get ⟨j, hj⟩)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
          (Scheme.Opens.ι (step_open_complement_of_support T j hj)) (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj)) := by
    rw [ideal_sheaf_data_ker_of_morphism_eq, ideal_sheaf_data_complement_support_morphism_eq, ideal_sheaf_data_complement_support_eq]
    exact kernel_eq_under_ideal_sheaf_data_eq (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) (T.boundary.get ⟨j, hj⟩)
      ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap (CategoryTheory.CategoryStruct.id T.scheme))
      ((T.boundary.get ⟨j, hj⟩).comap (CategoryTheory.CategoryStruct.id T.scheme))
      (Scheme.IdealSheafData.comap_id _) (Scheme.IdealSheafData.comap_id _)
  have existence_of_differentiable_determinant_function : Scheme.Hom.ker (lifted_closed_morphism T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s
        hres hno hpr (iso_zero_preimage_open T j hj s) 0)
      = Scheme.Hom.ker (CategoryTheory.CategoryStruct.comp
          (Scheme.Opens.ι (step_open_complement_of_support T j hj)) (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj)) := by
    refine Eq.trans (congrArg (fun f => Scheme.Hom.ker f)
      (scheme_hom_composition_identity hres hno T j hj s hpr)) ?_
    exact ker_composed_with_open_embedding s.isoZero (step_open_complement_of_support T j hj) (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj)
  rw [hL, hA]
  exact existence_of_differentiable_determinant_function.symm

private theorem comap_erase_boundary_equivalence (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map (fun D => D.comap (lifted_closed_morphism T j hj (restricted_ideal_at_boundary_j T j hj)
          (restricted_boundary_at_j T j hj) s hres hno hpr (iso_zero_preimage_open T j hj s) 0))
        ((restricted_boundary_at_j T j hj).eraseIdx j)) =
      filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map (fun D => D.comap (Scheme.Opens.ι (iso_zero_preimage_open T j hj s)))
        (s.boundary 0)) := by
  have hsplit : (restricted_boundary_at_j T j hj).eraseIdx j
      = (List.map (ideal_sheaf_data_ker_of_morphism (CategoryTheory.CategoryStruct.id T.scheme)
            (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) T.boundary).eraseIdx j ++
        [ideal_sheaf_data_comap (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)] := by
    rw [extended_boundary_formula T j hj,
      List.eraseIdx_append_of_lt_length (mapped_boundary_length_gt_index T j hj)]
  have hlen : ((List.map (ideal_sheaf_data_ker_of_morphism (CategoryTheory.CategoryStruct.id T.scheme)
      (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) T.boundary).eraseIdx j).length = T.boundary.length - 1 := by
    rw [List.length_eraseIdx_of_lt (mapped_boundary_length_gt_index T j hj), List.length_map]
  have h_intro_140 : List.take (T.boundary.length - 1) ((restricted_boundary_at_j T j hj).eraseIdx j)
      = (List.map (ideal_sheaf_data_ker_of_morphism (CategoryTheory.CategoryStruct.id T.scheme)
          (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) T.boundary).eraseIdx j := by
    rw [hsplit]
    exact List.take_left' hlen
  have hb : (boundary_step_with_provided_data T j hj).boundary =
      List.map (fun D => D.comap (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj))
        ((List.map (ideal_sheaf_data_ker_of_morphism (CategoryTheory.CategoryStruct.id T.scheme)
          (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) T.boundary).eraseIdx j) := by
    rw [boundary_of_step_eq_map_comap_erase, h_intro_140]
  have hB0 : s.boundary 0 = List.map (fun D => D.comap s.isoZero.hom)
      (List.map (fun D => D.comap (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj))
        ((List.map (ideal_sheaf_data_ker_of_morphism (CategoryTheory.CategoryStruct.id T.scheme)
          (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) T.boundary).eraseIdx j)) := by
    have h0 : s.boundary 0
        = List.map (fun D => D.comap s.isoZero.hom) (boundary_step_with_provided_data T j hj).boundary := s.boundary_zero
    rw [h0]
    exact congrArg (fun L => List.map (fun D => D.comap s.isoZero.hom) L) hb
  have poly_eval_nonzero_2 : List.map (fun D => D.comap (Scheme.Opens.ι (iso_zero_preimage_open T j hj s)))
        (s.boundary 0)
      = List.map (fun D : T.scheme.IdealSheafData =>
          ((D.comap (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj)).comap s.isoZero.hom).comap
            (Scheme.Opens.ι (iso_zero_preimage_open T j hj s)))
          ((List.map (ideal_sheaf_data_ker_of_morphism (CategoryTheory.CategoryStruct.id T.scheme)
            (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) T.boundary).eraseIdx j) := by
    rw [hB0]
    exact map_comap_composition_law (Scheme.Opens.ι (iso_zero_preimage_open T j hj s)) s.isoZero.hom
      (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj) _
  have h_in_ideal_prod : (((ideal_sheaf_data_comap (CategoryTheory.CategoryStruct.id T.scheme)
        (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)).comap (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj)).comap s.isoZero.hom).comap
        (Scheme.Opens.ι (iso_zero_preimage_open T j hj s)) = ⊤ := by
    rw [ideal_sheaf_data_comap_eq, Scheme.IdealSheafData.comap_id]
    exact (ideal_sheaf_smooth_resolution.ideal_sheaf_localization_eq_top_iff
      (((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).comap (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj)).comap s.isoZero.hom)
      (iso_zero_preimage_open T j hj s)).mpr
      (fun x hx hmem => ((membership_in_iso_zero_preimage_iff_not_in_support T j hj s x).mp hx)
        ((Scheme.IdealSheafData.comap_support_iff ..).1
          ((Scheme.IdealSheafData.comap_support_iff ..).1 hmem)))
  have h_sum_elim_eq : (fun D : T.scheme.IdealSheafData =>
        D.comap (lifted_closed_morphism T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hres hno hpr
          (iso_zero_preimage_open T j hj s) 0))
      = (fun D : T.scheme.IdealSheafData =>
        ((D.comap (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj)).comap s.isoZero.hom).comap
          (Scheme.Opens.ι (iso_zero_preimage_open T j hj s))) :=
    funext (fun D => ideal_sheaf_comap_identity hres hno T j hj s hpr D)
  have key : filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map (fun D : T.scheme.IdealSheafData =>
        ((D.comap (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj)).comap s.isoZero.hom).comap
          (Scheme.Opens.ι (iso_zero_preimage_open T j hj s)))
        ((restricted_boundary_at_j T j hj).eraseIdx j))
      = filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map (fun D => D.comap (Scheme.Opens.ι (iso_zero_preimage_open T j hj s)))
          (s.boundary 0)) := by
    have h1 : List.map (fun D : T.scheme.IdealSheafData =>
          ((D.comap (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj)).comap s.isoZero.hom).comap
            (Scheme.Opens.ι (iso_zero_preimage_open T j hj s)))
          ((restricted_boundary_at_j T j hj).eraseIdx j)
        = List.map (fun D : T.scheme.IdealSheafData =>
            ((D.comap (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj)).comap s.isoZero.hom).comap
              (Scheme.Opens.ι (iso_zero_preimage_open T j hj s)))
            ((List.map (ideal_sheaf_data_ker_of_morphism (CategoryTheory.CategoryStruct.id T.scheme)
              (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)) T.boundary).eraseIdx j)
          ++ [(((ideal_sheaf_data_comap (CategoryTheory.CategoryStruct.id T.scheme)
              (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)).comap (boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_3 T j hj)).comap s.isoZero.hom).comap
              (Scheme.Opens.ι (iso_zero_preimage_open T j hj s))] := by
      simp only [hsplit, List.map_append, List.map_cons, List.map_nil]
    rw [h1, comap_append_top_unchanged _ _ h_in_ideal_prod]
    exact congrArg filter_non_top_ideals_ideal_sheaf_smooth_resolution poly_eval_nonzero_2.symm
  refine Eq.trans (congrArg (fun f => filter_non_top_ideals_ideal_sheaf_smooth_resolution
    (List.map f ((restricted_boundary_at_j T j hj).eraseIdx j))) h_sum_elim_eq) ?_
  exact key

theorem main_inductive_step_ideal_sheaf_boundary_tower (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens)
    (h_u_exists_4 : ideal_sheaf_power_condition T.base T.stratum_inclusion I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses) (hlift : subscheme_ideal_sheaf_extension_property.{u})
    (hU : IsClosed ((U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))))
    (hsupp : (((s.ideal 0).support : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) ⊆
      (U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)))
    (h_disjoint_surj_2 : tale_covering_condition T.stratum_inclusion E₀) (h_j_le_e : j < E₀.length)
    (exists_index_x : E₀[j] = Scheme.Hom.ker (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ 0))
    (hcmp : filter_non_top_ideals_ideal_sheaf_smooth_resolution
        (List.map (fun D => D.comap (lifted_closed_morphism T j hj I₀ E₀ s hres hno hpr U₀ 0))
          (E₀.eraseIdx j)) =
      filter_non_top_ideals_ideal_sheaf_smooth_resolution (List.map (fun D => D.comap U₀.ι) (s.boundary 0)))
    (t : ℕ) (ht : t ≤ s.length) :
    inductive_invariant_structure hres hno T j hj I₀ E₀ s hpr U₀ t := by
  induction t with
  | zero => exact base_case_invertibility hres hno T j hj I₀ E₀ s hpr U₀ h_disjoint_surj_2 h_j_le_e exists_index_x hcmp
  | succ n ih =>
      exact inductive_invariant_structure.computable_succ_computable_function_closure_5 (ih (Nat.le_of_succ_le ht)) h_u_exists_4 hm hV hlift hU hsupp
        (Nat.lt_of_succ_le ht)

theorem existence_of_closed_set (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (hlift : subscheme_ideal_sheaf_extension_property.{u})
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.good_hypotheses)
    (add_order_eq_n_2 : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (h_u_exists_4 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion],
      ideal_sheaf_power_condition T.base T.stratum_inclusion T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (ideal_ne_top : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤)
    (hb : normalized_blowup (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (h_good_hypotheses_6 : (boundary_step_with_provided_data T j hj).good_hypotheses)
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (h_bound_26 : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).subschemeι T.stratum_inclusion))
    (h_regular_embedding_2 : locally_generated_by_chart T.stratum_inclusion (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.boundary)
    (support_subset_vanishing : ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme) ⊆ ideal_sheaf_vanishing_set T.ideal T.mult)
    (hfac : ∃ J, boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme))) :
    ∃ U₀ : (s.toblowup_sequence.blowup_sequence_term 0).Opens,
      IsClosed ((U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) ∧
      (((s.ideal 0).support : Set ↥(s.toblowup_sequence.blowup_sequence_term 0)) ⊆
        (U₀ : Set ↥(s.toblowup_sequence.blowup_sequence_term 0))) ∧
      (∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion],
        ideal_sheaf_power_condition T.base T.stratum_inclusion (restricted_ideal_at_boundary_j T j hj) T.mult) ∧
      (∀ [h_smooth_6 : AlgebraicGeometry.Smooth T.stratum_inclusion]
         [inst_locally_of_finite_type : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
         [h_char_zero_6 : CharZero T.base],
        ∀ t ≤ s.length,
          inductive_invariant_structure hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr U₀ t) := by
  obtain ⟨_, _, _, hm, _, h_smooth_29, tale_covering_cond_3⟩ := id hV
  refine ⟨iso_zero_preimage_open T j hj s, iso_zero_preimage_is_closed T j hj s hopen,
    ideal_support_subset_iso_zero_preimage T j hj s add_order_eq_n_2 hfac, ?_, ?_⟩
  · intro h_intro_80
    have : AlgebraicGeometry.Smooth T.stratum_inclusion := h_smooth_29
    exact smooth_finite_type_mult_bound_preserved T add_order_eq_n_2 h_u_exists_4 j hj hfac
  · intro h_intro_vars_2 h_intro_80 intro_time_var t ht
    have : AlgebraicGeometry.Smooth T.stratum_inclusion := h_intro_vars_2
    have : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion := h_intro_80
    have : CharZero T.base := intro_time_var
    exact main_inductive_step_ideal_sheaf_boundary_tower hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr
      (iso_zero_preimage_open T j hj s) (smooth_finite_type_mult_bound_preserved T add_order_eq_n_2 h_u_exists_4 j hj hfac) hm h_good_hypotheses_6 hlift
      (iso_zero_preimage_is_closed T j hj s hopen) (ideal_support_subset_iso_zero_preimage T j hj s add_order_eq_n_2 hfac)
      (boundary_membership_preserved T j hj hb tale_covering_cond_3 h_regular_embedding_2) (extended_boundary_length_gt_index T j hj)
      (boundary_element_is_kernel hres hno T j hj s hpr)
      (comap_erase_boundary_equivalence hres hno T j hj s hpr) t ht

theorem tower_ideal_step_one (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
          (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution
        T.ideal T.mult 1 =
      (restricted_ideal_at_boundary_j T j hj).comap
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj)
          s hpr).isoZero.hom := by
  rw [scheme_tower.iterated_ideal_succ_case, scheme_tower.iterated_ideal_base_case, scheme_tower.dia_extend_iso_zero,
    scheme_tower.dia_extend_map_zero, scheme_tower.center_zero_eq_self]
  exact (Scheme.IdealSheafData.comap_id (restricted_ideal_at_boundary_j T j hj)).symm

theorem tower_boundary_step_one (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
          (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).iterated_boundary_list
        T.boundary 1 =
      List.map
        (fun D => D.comap
          (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).isoZero.hom)
        (restricted_boundary_at_j T j hj) := by
  rw [scheme_tower.iterated_boundary_list_succ, scheme_tower.iterated_boundary_list_zero, scheme_tower.dia_extend_iso_zero,
    scheme_tower.dia_extend_map_zero, scheme_tower.center_zero_eq_self]
  exact (map_comap_identity_is_self (restricted_boundary_at_j T j hj)).symm

theorem tower_construction_exists (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (hlift : subscheme_ideal_sheaf_extension_property.{u})
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.good_hypotheses)
    (add_order_eq_n_2 : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (h_u_exists_4 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion],
      ideal_sheaf_power_condition T.base T.stratum_inclusion T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (morphism_evaluation_at_points : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤)
    (hb : normalized_blowup (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (h_good_hypotheses_6 : (boundary_step_with_provided_data T j hj).good_hypotheses)
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).subschemeι T.stratum_inclusion))
    (h_regular_embedding_2 : locally_generated_by_chart T.stratum_inclusion (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.boundary)
    (hsup : ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme) ⊆ ideal_sheaf_vanishing_set T.ideal T.mult)
    (hfac : ∃ J, boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme))) :
    (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
          (restricted_boundary_at_j T j hj) s hpr)).tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary := by
  obtain ⟨U₀, u0_property, h_open_3, h_u0_prop, hinv⟩ :=
    existence_of_closed_set hres hno hlift T hV add_order_eq_n_2 h_u_exists_4 j hj morphism_evaluation_at_points hb h_good_hypotheses_6 s hpr eval_homogeneous_scaling_integral_nullstellensatz h_regular_embedding_2
      hsup hfac hopen
  obtain ⟨hch, hft, _, hm, _, h_smooth_29, _⟩ := id hV
  have : CharZero T.base := hch
  have : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion := hft
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := h_smooth_29
  obtain ⟨h_factor_pair, h_factorization_14⟩ := hfac
  have h_tower_step := tower_ideal_step_one hres hno T j hj hb s hpr
  have tower_step_result := tower_boundary_step_one hres hno T j hj hb s hpr
  have h0 : CategoryTheory.CategoryStruct.comp
      ((scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).proj 0)
      T.stratum_inclusion = T.stratum_inclusion := by
    rw [scheme_tower.tower_shift_proj_zero]
    exact CategoryTheory.Category.id_comp T.stratum_inclusion
  have hlen : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).length
      = s.length + 1 := by
    rw [scheme_tower.dia_extend_length, boundary_subscheme_length_preserved]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        refine ⟨h_factor_pair, ?_⟩
        rw [scheme_tower.dia_extend_map_zero, scheme_tower.center_zero_eq_self,
          scheme_tower.iterated_ideal_base_case, scheme_tower.dia_extend_iso_zero]
        exact ideal_eq_comap_under_identity T.ideal (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) h_factor_pair T.mult h_factorization_14 _ _
          rfl rfl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [scheme_tower.dia_extend_map_succ, scheme_tower.center_succ_eq_d_center,
          scheme_tower.tower_shift_comap_succ (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
            (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)
            T.ideal (restricted_ideal_at_boundary_j T j hj) T.mult h_tower_step n]
        exact (hinv (n + 1) hn).divisibility_from_inductive_step n (Nat.lt_succ_self n)
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        rw [scheme_tower.center_zero_eq_self, scheme_tower.iterated_ideal_base_case,
          scheme_tower.dia_extend_iso_zero]
        exact support_subset_preserved_under_comap_identity T.ideal (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.mult hsup _ rfl
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [scheme_tower.center_succ_eq_d_center,
          scheme_tower.tower_shift_comap_succ (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
            (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)
            T.ideal (restricted_ideal_at_boundary_j T j hj) T.mult h_tower_step n]
        exact (hinv n (Nat.le_of_lt hn)).center_support_containment h_u0_prop hm h_good_hypotheses_6 u0_property
          h_open_3 hn
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        rw [h0]
        exact eval_homogeneous_scaling_integral_nullstellensatz
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        rw [scheme_tower.center_succ_eq_d_center, scheme_tower.tower_shift_proj_succ]
        exact smoothness_of_tower_centers hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
          (restricted_boundary_at_j T j hj) s hpr n hn
  · intro i hi
    rw [hlen] at hi
    cases i with
    | zero =>
        have corollary_Q : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
            (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).iterated_boundary_list
            T.boundary 0 = T.boundary := by
          rw [scheme_tower.iterated_boundary_list_zero, scheme_tower.dia_extend_iso_zero]
          exact map_comap_identity_is_self T.boundary
        rw [h0, corollary_Q]
        exact h_regular_embedding_2
    | succ n =>
        have hn : n < s.length := Nat.lt_of_succ_lt_succ hi
        have h4 := (hinv n (Nat.le_of_lt hn)).ideal_containment_without_ker hlift hm h_good_hypotheses_6 u0_property h_open_3 hn
        rw [projection_composition_with_scheme_morphism] at h4
        rw [scheme_tower.center_succ_eq_d_center, scheme_tower.tower_shift_proj_succ,
          scheme_tower.tower_shift_list_comap_succ (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
            (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)
            T.boundary (restricted_boundary_at_j T j hj) tower_step_result n]
        exact h4

theorem tower_ideal_comap_recovers_s (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (hlift : subscheme_ideal_sheaf_extension_property.{u})
    (T : torsion_data.{u}) [AlgebraicGeometry.IsNoetherian T.scheme] (hV : T.good_hypotheses)
    (add_order_eq_n_2 : ∀ x : ↥T.scheme, ideal_sheaf_order T.ideal x ≤ (T.mult : ℕ∞))
    (h_u_exists_4 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion],
      ideal_sheaf_power_condition T.base T.stratum_inclusion T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (morphism_evaluation_at_points : boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ≠ ⊤)
    (hb : normalized_blowup (CategoryTheory.CategoryStruct.id T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (h_good_hypotheses_6 : (boundary_step_with_provided_data T j hj).good_hypotheses)
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (eval_homogeneous_scaling_integral_nullstellensatz : AlgebraicGeometry.Smooth
      (CategoryTheory.CategoryStruct.comp (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).subschemeι T.stratum_inclusion))
    (h_regular_embedding_2 : locally_generated_by_chart T.stratum_inclusion (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) T.boundary)
    (hsup : ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme) ⊆ ideal_sheaf_vanishing_set T.ideal T.mult)
    (hfac : ∃ J, boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj ^ T.mult * J = T.ideal)
    (hopen : IsOpen (⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹'
      ((boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj).support : Set ↥T.scheme)))
    (t : ℕ) (ht : t ≤ s.length) :
    ((scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
            (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
              (restricted_boundary_at_j T j hj) s hpr)).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution T.ideal T.mult (t + 1)).comap
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr t) =
      s.ideal t := by
  obtain ⟨_, _, _, _, hinv⟩ :=
    existence_of_closed_set hres hno hlift T hV add_order_eq_n_2 h_u_exists_4 j hj morphism_evaluation_at_points hb h_good_hypotheses_6 s hpr eval_homogeneous_scaling_integral_nullstellensatz h_regular_embedding_2
      hsup hfac hopen
  obtain ⟨hch, hft, _, _, _, h_smooth_29, _⟩ := id hV
  have : CharZero T.base := hch
  have : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion := hft
  have : AlgebraicGeometry.Smooth T.stratum_inclusion := h_smooth_29
  rw [scheme_tower.tower_shift_comap_succ (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)
      T.ideal (restricted_ideal_at_boundary_j T j hj) T.mult
      (tower_ideal_step_one hres hno T j hj hb s hpr) t]
  exact (hinv t ht).comap_kernel_equals_ideal ht

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
