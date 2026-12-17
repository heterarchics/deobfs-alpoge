import Mathlib
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.cosimplicial_transitions
import Background.complement_support_schemes
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_pullback
import Background.closed_immersion_pullback
import Background.ideal_sheaf_tower_2
import Background.ideal_sheaf_resolution_2
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.boundary_resolution
import Background.ideal_sheaf_smooth_tower
import Background.ideal_sheaf_comap_laws
import Background.kernel_closed_immersion
import Background.divisor_cover_construction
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

namespace ideal_sheaf_boundary_tower

private theorem proj_compatible_with_blown_up_map {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (d : scheme_tower X) (h : d.tower_conditions p I m E) (n : ℕ) :
    ((d.build_tower_object p I m E h).to_ideal_sheaf_data).stratum_inclusion n = d.proj n :=
  scheme_tower.to_sphereLike_proj d n

private theorem closed_immersion_proj_commutes {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (d : scheme_tower S) (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u})
    (center_eq_comap_3 : ∀ i < d.length, ∀ W ∈ irreducibleComponents ↥(d.obj i), ¬W ⊆ ↑(d.center i).support)
    (n : ℕ) :
    lifted_filtration_embedding ι d hres hno center_eq_comap_3 n ≫ (lifted_filtration_ideal_sheaf_smooth_resolution ι d hres hno center_eq_comap_3).proj n =
      d.proj n ≫ ι := by
  induction n with
  | zero =>
    have hiso : (lifted_filtration_ideal_sheaf_smooth_resolution ι d hres hno center_eq_comap_3).isoZero.hom = 𝟙 X :=
      congrArg (fun e => Iso.hom e) (lifted_filtration_iso_zero_refl ι d hres hno center_eq_comap_3)
    rw [scheme_tower.proj_zero_2, scheme_tower.proj_zero_2, lifted_filtration_zero_morphism, hiso]
    exact Category.comp_id _
  | succ m ih =>
    rw [scheme_tower.proj_succ, scheme_tower.proj_succ, ← Category.assoc,
      lifted_filtration_commutes ι d hres hno center_eq_comap_3 m, Category.assoc, ih, ← Category.assoc]

theorem boundary_subscheme_proj_commutes
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (t : ℕ) :
    boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
        (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t =
      (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proj t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
  have h := closed_immersion_proj_commutes (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr t
  have hconv : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).proj t
      = (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proj t :=
    deformation_data_ideal_sheaf_smooth_resolution.proj_eq_diagram_proj (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s) t
  rw [hconv]
  exact h

theorem eval_decompose_via_construction (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) (t : ℕ) :
    tower_with_ideal_data.composed_projection s t =
      boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr t ≫
        tower_with_ideal_data.composed_projection (extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds) t := by
  have reduction_coordinate_height_dichotomy := boundary_subscheme_proj_commutes hres hno T j hj
    (ideal_comap_identity T) (boundary_comap_identity T) s hpr t
  rw [deformation_data_ideal_sheaf_smooth_resolution.proj_preserved] at reduction_coordinate_height_dichotomy
  have hB : (extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds).stratum_inclusion t =
      (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).proj t :=
    proj_compatible_with_blown_up_map _ main_conjunction_third_group_holds t
  have forall_index_leq : tower_with_ideal_data.composed_projection (extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds) t =
      (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).proj t ≫ T.stratum_inclusion := by
    rw [tower_with_ideal_data.composed_projection_unfold]
    exact congrArg (fun f => f ≫ T.stratum_inclusion) hB
  have e1 : boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr t ≫
        ((boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).proj t ≫ T.stratum_inclusion)
      = (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr t ≫
          (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).proj t) ≫
            T.stratum_inclusion := (Category.assoc _ _ _).symm
  have e2 : (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr t ≫
          (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).proj t) ≫ T.stratum_inclusion
      = (s.stratum_inclusion t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.stratum_inclusion :=
    congrArg (fun f => f ≫ T.stratum_inclusion) reduction_coordinate_height_dichotomy
  have phi_preserves_sum_condition : (s.stratum_inclusion t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.stratum_inclusion
      = s.stratum_inclusion t ≫ ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) :=
    Category.assoc _ _ _
  rw [forall_index_leq, tower_with_ideal_data.composed_projection_unfold]
  exact ((e1.trans e2).trans phi_preserves_sum_condition).symm

theorem eval_decompose_shifted_index (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) (t : ℕ) :
    tower_with_ideal_data.composed_projection s t =
      boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr t ≫
        tower_with_ideal_data.composed_projection (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds) (t + 1) := by
  have reduction_coordinate_height_dichotomy := boundary_subscheme_proj_commutes hres hno T j hj
    (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr t
  rw [deformation_data_ideal_sheaf_smooth_resolution.proj_preserved] at reduction_coordinate_height_dichotomy
  have hA : (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).stratum_inclusion (t + 1) =
      (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
          (restricted_boundary_at_j T j hj) s hpr)).proj (t + 1) :=
    proj_compatible_with_blown_up_map _ main_conjunction_third_group_holds (t + 1)
  have hB : (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).stratum_inclusion (t + 1) =
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).proj t :=
    hA.trans (scheme_tower.tower_shift_proj_succ (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr) t)
  have forall_index_leq : tower_with_ideal_data.composed_projection (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds) (t + 1) =
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).proj t ≫
        T.stratum_inclusion := by
    rw [tower_with_ideal_data.composed_projection_unfold]
    exact congrArg (fun f => f ≫ T.stratum_inclusion) hB
  have e1 : boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr t ≫
        ((boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).proj t ≫
          T.stratum_inclusion)
      = (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr t ≫
          (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).proj t) ≫
            T.stratum_inclusion := (Category.assoc _ _ _).symm
  have e2 : (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr t ≫
          (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).proj t) ≫
            T.stratum_inclusion
      = (s.stratum_inclusion t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.stratum_inclusion :=
    congrArg (fun f => f ≫ T.stratum_inclusion) reduction_coordinate_height_dichotomy
  have phi_preserves_sum_condition : (s.stratum_inclusion t ≫ (T.boundary.get ⟨j, hj⟩).subschemeι) ≫ T.stratum_inclusion
      = s.stratum_inclusion t ≫ ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.stratum_inclusion) :=
    Category.assoc _ _ _
  rw [forall_index_leq, tower_with_ideal_data.composed_projection_unfold]
  exact ((e1.trans e2).trans phi_preserves_sum_condition).symm

private def union_of_supports_excluding_index {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ) : Set ↥Y :=
  ⋃ i : Fin L.length, ⋃ (_ : (i : ℕ) ≠ j), ((L.get i).support : Set ↥Y)

private theorem support_subset_union_excluding {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j i : ℕ)
    (hi : i < L.length) (hij : i ≠ j) :
    ((L[i].support : Set ↥Y)) ⊆ union_of_supports_excluding_index L j := by
  intro x hx
  exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, Set.mem_iUnion.2 ⟨hij, hx⟩⟩

private theorem mem_union_excluding_characterization {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ)
    {x : ↥Y} (hx : x ∈ union_of_supports_excluding_index L j) :
    ∃ i : ℕ, ∃ h : i < L.length, i ≠ j ∧ x ∈ ((L[i].support : Set ↥Y)) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
  obtain ⟨h1, h2⟩ := Set.mem_iUnion.1 hi
  exact ⟨i.1, i.2, h1, h2⟩

private theorem is_closed_indexed_union_of_prop {α : Type u} [TopologicalSpace α] {p : Prop} {A : Set α}
    (h : IsClosed A) : IsClosed (⋃ _ : p, A) :=
  isClosed_iUnion_of_finite fun _ => h

private theorem union_supports_excluding_is_closed {Y : Scheme.{u}} (L : List Y.IdealSheafData) (j : ℕ) :
    IsClosed (union_of_supports_excluding_index L j) := by
  refine isClosed_iUnion_of_finite ?_
  intro i
  exact is_closed_indexed_union_of_prop ((L.get i).support).2

private theorem equal_composites_agree_on_points {A B C D : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (f' : A ⟶ D) (g' : D ⟶ C) (e : f ≫ g = f' ≫ g') (x : ↥A) : ⇑g (⇑f x) = ⇑g' (⇑f' x) :=
  congrArg (fun m : A ⟶ C => ⇑m x) e

private theorem mem_boundary_iff_exists_divisor {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (s : tower_with_ideal_data p I m E) (t : ℕ) (x : ↥(s.blowup_sequence_term t)) :
    x ∈ tower_with_ideal_data.boundary_support_union s t ↔
      ∃ D ∈ s.boundary t, x ∈ ((D.support : Set ↥(s.blowup_sequence_term t))) := by
  constructor
  · intro hx
    unfold tower_with_ideal_data.boundary_support_union at hx
    obtain ⟨D, hD, hxD⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨D, hD, hxD⟩
  · rintro ⟨D, hD, hxD⟩
    unfold tower_with_ideal_data.boundary_support_union
    exact Set.mem_iUnion₂.2 ⟨D, hD, hxD⟩

private theorem excluded_support_equals_union_excluding {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : tower_with_ideal_data p I m E) (j t : ℕ) :
    tower_with_ideal_data.boundary_support_union_excluding S j t = union_of_supports_excluding_index (S.boundary t) j := rfl

private theorem support_subset_union_append {Y : Scheme.{u}} (L M : List Y.IdealSheafData)
    (j i : ℕ) (hi : i < L.length) (hij : i ≠ j) :
    ((L[i].support : Set ↥Y)) ⊆ union_of_supports_excluding_index (L ++ M) j := by
  have h1 : i < (L ++ M).length := by
    rw [List.length_append]
    omega
  have h2 := support_subset_union_excluding (L ++ M) j i h1 hij
  rwa [List.getElem_append_left hi] at h2

private theorem support_subset_union_append_singleton {Y : Scheme.{u}} (L : List Y.IdealSheafData)
    (e : Y.IdealSheafData) (j : ℕ) (hj : j < L.length) :
    ((e.support : Set ↥Y)) ⊆ union_of_supports_excluding_index (L ++ [e]) j := by
  have h1 : L.length < (L ++ [e]).length := by
    rw [List.length_append]
    simp
  have h2 := support_subset_union_excluding (L ++ [e]) j L.length h1 (by omega)
  have h3 : (L ++ [e])[L.length]'h1 = e := by simp
  rwa [h3] at h2

private theorem iso_zero_is_identity (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).isoZero = Iso.refl T.scheme :=
  lifted_filtration_iso_zero_refl (T.boundary.get ⟨j, hj⟩).subschemeι
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower hres hno hpr

private theorem zero_step_composes_with_subscheme_inclusion (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr 0 ≫
        (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).isoZero.hom =
      s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι := by
  have h := boundary_subscheme_proj_commutes hres hno T j hj I₀ E₀ s hpr 0
  rw [deformation_data_ideal_sheaf_smooth_resolution.proj_preserved, tower_with_ideal_data.tower_iso_zero_at_zero,
    scheme_tower.proj_zero_2] at h
  exact h

private theorem center_comap_preserved (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (t : ℕ) :
    ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t).comap
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) = s.center t := by
  have := tower_morphism_is_closed_immersion hres hno T j hj I₀ E₀ s hpr t
  rw [boundary_subscheme_center_identity]
  exact pushforward_comap_eq_id_closed_immersion_def (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) (s.center t)

private theorem support_preimage_preserved (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (t : ℕ) :
    ⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) ⁻¹'
        ((((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t).support : Set _)) =
      (((s.center t).support : Set ↥(s.blowup_sequence_term t))) := by
  ext x
  have h : x ∈ (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t).comap
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t)).support ↔
      ⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) x ∈
        ((((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t).support) : Set _) :=
    Scheme.IdealSheafData.comap_support_iff ..
  rw [center_comap_preserved] at h
  exact h.symm

private theorem boundary_subscheme_is_noetherian (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length) :
    AlgebraicGeometry.IsNoetherian (T.boundary.get ⟨j, hj⟩).subscheme := by
  have : AlgebraicGeometry.LocallyOfFiniteType (T.boundary.get ⟨j, hj⟩).subschemeι :=
    inferInstance
  have : AlgebraicGeometry.QuasiCompact (T.boundary.get ⟨j, hj⟩).subschemeι := inferInstance
  exact noetherian_of_locally_finite_type (T.boundary.get ⟨j, hj⟩).subschemeι

private theorem chain_scheme_is_noetherian (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.IsNoetherian (s.blowup_sequence_term i) :=
  @filtration_term_noetherian _ s.toblowup_sequence (boundary_subscheme_is_noetherian T j hj) i hi

private theorem chain_step_contains_boundary_preimage (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (h_j_le_e : j < E₀.length) :
    ∀ t, t ≤ s.length →
      tower_with_ideal_data.boundary_support_union s t ⊆
        ⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) ⁻¹'
          union_of_supports_excluding_index ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t) j := by
  intro t
  induction t with
  | zero =>
      intro _ x hx
      obtain ⟨D, hD, hxD⟩ := (mem_boundary_iff_exists_divisor s 0 x).1 hx
      rw [tower_with_ideal_data.boundary_zero] at hD
      obtain ⟨D₀, h_eventually_4, rfl⟩ := List.mem_map.1 hD
      have dual_basis_prop : D₀ ∈ List.map (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          (List.take (T.boundary.length - 1) (E₀.eraseIdx j)) := h_eventually_4
      obtain ⟨D₁, obtain_extra, rfl⟩ := List.mem_map.1 dual_basis_prop
      have d1_in_erase : D₁ ∈ E₀.eraseIdx j := List.mem_of_mem_take obtain_extra
      obtain ⟨i, hi, hij, exists_index_x⟩ := List.mem_eraseIdx_iff_getElem.1 d1_in_erase
      subst exists_index_x
      have hlen0 : i < ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ 0).length := by
        rw [scheme_tower.iterated_boundary_list_length]
        omega
      have h_boundary_element_2 : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ 0)[i]'hlen0
          = (E₀[i]'hi).comap (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).isoZero.hom := by
        simp [scheme_tower.iterated_boundary_list_zero]
      have h_in_hyp : x ∈ ((((E₀[i]'hi).comap (T.boundary.get ⟨j, hj⟩).subschemeι).comap
          s.isoZero.hom).support : Set _) := hxD
      have h_pair_in_s_2 := Scheme.IdealSheafData.comap_support_iff.mp h_in_hyp
      have pair_in_set := Scheme.IdealSheafData.comap_support_iff.mp h_pair_in_s_2
      have v_le_bound_expr := equal_composites_agree_on_points (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr 0)
        (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).isoZero.hom s.isoZero.hom
        (T.boundary.get ⟨j, hj⟩).subschemeι
        (zero_step_composes_with_subscheme_inclusion hres hno T j hj I₀ E₀ s hpr) x
      have h_iso_zero_hom : ⇑(boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).isoZero.hom
          (⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr 0) x) ∈ (E₀[i]'hi).support := by
        rw [v_le_bound_expr]
        exact pair_in_set
      show ⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr 0) x ∈
        union_of_supports_excluding_index ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ 0) j
      refine support_subset_union_excluding _ j i hlen0 hij ?_
      rw [h_boundary_element_2]
      exact Scheme.IdealSheafData.comap_support_iff.mpr h_iso_zero_hom
  | succ n ih =>
      intro ht x hx
      have hn : n < s.length := ht
      have ihn := ih (Nat.le_of_lt hn)
      have : AlgebraicGeometry.IsNoetherian (s.blowup_sequence_term (n + 1)) :=
        chain_scheme_is_noetherian T j hj I₀ E₀ s (n + 1) hn
      have : AlgebraicGeometry.IsNoetherian
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (n + 1)) :=
        chain_objects_noetherian hres hno T j hj I₀ E₀ s hpr (n + 1) hn
      have ideal_map_stalk : ∀ y : ↥(s.blowup_sequence_term (n + 1)),
          ⇑((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map n)
              (⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (n + 1)) y)
            = ⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr n) (⇑(s.blowup_sequence_step n) y) := by
        intro y
        exact equal_composites_agree_on_points _ _ _ _
          (tower_map_commute_succ hres hno T j hj I₀ E₀ s hpr n) y
      have cover_by_balls := support_preimage_preserved hres hno T j hj I₀ E₀ s hpr n
      obtain ⟨D, hD, hxD⟩ := (mem_boundary_iff_exists_divisor s (n + 1) x).1 hx
      rw [tower_with_ideal_data.h_tower s n hn] at hD
      rcases List.mem_append.1 hD with hD' | hD'
      · obtain ⟨D₀, h_eventually_4, rfl⟩ := List.mem_map.1 hD'
        have h_max_is_closed : IsClosed (⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (n + 1)) ⁻¹'
            union_of_supports_excluding_index ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ (n + 1)) j) :=
          (union_supports_excluding_is_closed _ _).preimage
            (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (n + 1)).continuous
        rw [ideal_sheaf_map_support_eq_closure_comap_diff (s.blowup_sequence_step n) (s.center n) D₀] at hxD
        refine h_max_is_closed.closure_subset_iff.2 ?_ hxD
        intro y hy
        have hy1 : ⇑(s.blowup_sequence_step n) y ∈ (D₀.support : Set _) :=
          (Scheme.IdealSheafData.comap_support_iff ..).1 hy.1
        have hy2 : ⇑(s.blowup_sequence_step n) y ∉ (((s.center n).support) : Set _) := fun hcon =>
          hy.2 ((Scheme.IdealSheafData.comap_support_iff ..).2 hcon)
        have h_ihn_apply := ihn ((mem_boundary_iff_exists_divisor s n _).2 ⟨D₀, h_eventually_4, hy1⟩)
        have h_bounded_growth_3 : ⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr n) (⇑(s.blowup_sequence_step n) y)
            ∈ union_of_supports_excluding_index ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ n) j := h_ihn_apply
        obtain ⟨i, hi, hij, hmem⟩ :=
          mem_union_excluding_characterization ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ n) j h_bounded_growth_3
        have h_f_eq_f_off_z : ⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr n) (⇑(s.blowup_sequence_step n) y)
            ∉ ((((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center n).support : Set _)) := by
          intro hcon
          exact hy2 ((Set.ext_iff.1 cover_by_balls (⇑(s.blowup_sequence_step n) y)).1 hcon)
        have reduce_polynomial_identity_to_S : ⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (n + 1)) y ∈
            ((ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map n)
                ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center n)
                (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ n)[i]'hi)).support : Set _) := by
          rw [ideal_sheaf_map_support_eq_closure_comap_diff]
          refine subset_closure ?_
          refine ⟨?_, ?_⟩
          · refine (Scheme.IdealSheafData.comap_support_iff ..).2 ?_
            rw [ideal_map_stalk y]
            exact hmem
          · intro hcon
            have phi_vanishes_on_const := (Scheme.IdealSheafData.comap_support_iff ..).1 hcon
            rw [ideal_map_stalk y] at phi_vanishes_on_const
            exact h_f_eq_f_off_z phi_vanishes_on_const
        have hlen : i < (List.map
            (ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map n)
              ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center n))
            ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ n)).length := by
          rw [List.length_map]
          exact hi
        have hentry : (List.map
              (ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map n)
                ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center n))
              ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ n))[i]'hlen
            = ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map n)
                ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center n)
                (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ n)[i]'hi) := by
          simp
        have hfin := support_subset_union_append
          (List.map (ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map n)
            ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center n))
            ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ n))
          [ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map n)
            ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center n)] j i hlen hij
        rw [hentry] at hfin
        show ⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (n + 1)) y ∈
          union_of_supports_excluding_index ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ (n + 1)) j
        rw [scheme_tower.iterated_boundary_list_succ]
        exact hfin reduce_polynomial_identity_to_S
      · have h_sigma_eval_sub : D = ideal_sheaf_data_comap (s.blowup_sequence_step n) (s.center n) := by
          simpa using hD'
        subst h_sigma_eval_sub
        rw [ideal_sheaf_data_comap_eq] at hxD
        have x_in_support : ⇑(s.blowup_sequence_step n) x ∈ (((s.center n).support) : Set _) :=
          (Scheme.IdealSheafData.comap_support_iff ..).1 hxD
        have h_stalk_index : j < (List.map
            (ideal_sheaf_data_ker_of_morphism ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map n)
              ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center n))
            ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ n)).length := by
          rw [List.length_map, scheme_tower.iterated_boundary_list_length]
          omega
        have hmem : ⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (n + 1)) x ∈
            ((ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map n)
              ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center n)).support : Set _) := by
          rw [ideal_sheaf_data_comap_eq]
          refine (Scheme.IdealSheafData.comap_support_iff ..).2 ?_
          rw [ideal_map_stalk x]
          exact (Set.ext_iff.1 cover_by_balls (⇑(s.blowup_sequence_step n) x)).2 x_in_support
        show ⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr (n + 1)) x ∈
          union_of_supports_excluding_index ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ (n + 1)) j
        rw [scheme_tower.iterated_boundary_list_succ]
        exact support_subset_union_append_singleton _ _ j h_stalk_index hmem

private theorem boundary_of_constructed_chain (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) (t : ℕ) :
    (extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds).boundary t =
      (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).iterated_boundary_list T.boundary t :=
  scheme_tower.boundary_eq_computed_boundary _ _ _ _ _ main_conjunction_third_group_holds t

private theorem boundary_of_extended_chain_ideal_sheaf_boundary_tower (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) (t : ℕ) :
    (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).boundary t =
      (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
          (restricted_boundary_at_j T j hj) s hpr)).iterated_boundary_list T.boundary t :=
  scheme_tower.boundary_eq_computed_boundary _ _ _ _ _ main_conjunction_third_group_holds t

private theorem extended_chain_boundary_succ (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (t : ℕ) :
    (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
          (restricted_boundary_at_j T j hj) s hpr)).iterated_boundary_list T.boundary (t + 1) =
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
        (restricted_boundary_at_j T j hj) s hpr).iterated_boundary_list (restricted_boundary_at_j T j hj) t := by
  induction t with
  | zero =>
      rw [tower_boundary_step_one, scheme_tower.iterated_boundary_list_zero]
  | succ m ih =>
      rw [scheme_tower.iterated_boundary_list_succ, ih, scheme_tower.iterated_boundary_list_succ, scheme_tower.dia_extend_map_succ,
        scheme_tower.center_succ_eq_d_center]
      rfl

theorem chain_step_subset_boundary_preimage (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (s : (boundary_step_default T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) (t : ℕ) (ht : t < s.length) :
    tower_with_ideal_data.boundary_support_union s t ⊆
      ⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr t) ⁻¹'
        tower_with_ideal_data.boundary_support_union_excluding (extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds) j t := by
  have h_log_le_2 : boundary_comap_identity T = T.boundary := by simp [boundary_comap_identity_eq_self]
  have h_j_le_e : j < (boundary_comap_identity T).length := by
    rw [h_log_le_2]
    exact hj
  have log_bound := chain_step_contains_boundary_preimage hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T)
    s hpr h_j_le_e t (le_of_lt ht)
  have h1 : (extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds).boundary t =
      (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).iterated_boundary_list
        (boundary_comap_identity T) t := by
    rw [boundary_of_constructed_chain]
    exact congrArg
      (fun E => (boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).iterated_boundary_list E t)
      h_log_le_2.symm
  have h_set_eq_singleton : tower_with_ideal_data.boundary_support_union_excluding (extract_scheme_hom_from_boundary_data hres hno T j hj s hpr main_conjunction_third_group_holds) j t
      = union_of_supports_excluding_index ((boundary_subscheme_construction hres hno T j hj (ideal_comap_identity T) (boundary_comap_identity T) s hpr).iterated_boundary_list
          (boundary_comap_identity T) t) j :=
    (excluded_support_equals_union_excluding _ j t).trans (congrArg (fun L => union_of_supports_excluding_index L j) h1)
  rw [h_set_eq_singleton]
  exact log_bound

theorem extended_chain_step_subset_boundary_preimage (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (hb : normalized_blowup (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
    (s : (boundary_step_with_provided_data T j hj).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (main_conjunction_third_group_holds : (scheme_tower.dia_extend (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj) hb
        (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr)).tower_conditions
      T.stratum_inclusion T.ideal T.mult T.boundary) (t : ℕ) (ht : t < s.length) :
    tower_with_ideal_data.boundary_support_union s t ⊆
      ⇑(boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr t) ⁻¹'
        tower_with_ideal_data.boundary_support_union_excluding (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds) j (t + 1) := by
  have h_j_le_e : j < (restricted_boundary_at_j T j hj).length := by
    show j < (List.map (ideal_sheaf_data_ker_of_morphism (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj))
      (List.map (fun D => D.comap (𝟙 T.scheme)) T.boundary) ++
      [ideal_sheaf_data_comap (𝟙 T.scheme) (boundary_ideal_sheaf_data_ideal_sheaf_boundary_tower_2 T j hj)]).length
    simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega
  have log_bound := chain_step_contains_boundary_preimage hres hno T j hj (restricted_ideal_at_boundary_j T j hj)
    (restricted_boundary_at_j T j hj) s hpr h_j_le_e t (le_of_lt ht)
  have h1 : (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds).boundary (t + 1) =
      (boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj) s hpr).iterated_boundary_list
        (restricted_boundary_at_j T j hj) t := by
    rw [boundary_of_extended_chain_ideal_sheaf_boundary_tower, extended_chain_boundary_succ]
  have h_set_eq_singleton : tower_with_ideal_data.boundary_support_union_excluding (extract_scheme_hom_from_boundary_data_alt hres hno T j hj hb s hpr main_conjunction_third_group_holds) j (t + 1)
      = union_of_supports_excluding_index ((boundary_subscheme_construction hres hno T j hj (restricted_ideal_at_boundary_j T j hj) (restricted_boundary_at_j T j hj)
          s hpr).iterated_boundary_list (restricted_boundary_at_j T j hj) t) j :=
    (excluded_support_equals_union_excluding _ j (t + 1)).trans (congrArg (fun L => union_of_supports_excluding_index L j) h1)
  rw [h_set_eq_singleton]
  exact log_bound

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
