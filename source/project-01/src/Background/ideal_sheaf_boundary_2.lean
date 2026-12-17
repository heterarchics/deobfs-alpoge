import Mathlib
import Background.blowup_factorization
import Background.noetherian_preservation
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.ideal_sheaf_support_7
import Background.scheme_structure_morphism
import Background.stalk_ideal_germ
import Background.colon_ideal_sheaf
import Background.ideal_sheaf_power_iteration
import Background.closed_immersion_pullback
import Background.closed_immersion_comap
import Background.ideal_sheaf_tower_2
import Background.diagram_sequence_construction
import Background.boundary_subscheme_construction
import Background.ideal_sheaf_tower
import Background.tower_ideal_inequality
import Background.ideal_sheaf_comap_membership
import Background.ideal_sheaf_smooth_tower
import Background.list_index_shift
import Background.comap_iso_ideal_sheaf
import Background.blowup_noetherian_preservation
import Background.scheme_tower_projection
import Background.generic_freeness_sheaf
import Background.iterated_ideal_sheaf
import Background.iso_comap_blowup
import Background.single_step_resolution
import Background.scheme_tower_morphism
import Background.scheme_dim_torsion_data
import Background.ideal_sheaf_stratification
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

def subscheme_ideal_sheaf_extension_property : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (P : Scheme.{u})
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (H : P.IdealSheafData) (N : List P.IdealSheafData),
    tale_covering_condition p (H :: N) →
    ∀ Z : H.subscheme.IdealSheafData,
      locally_generated_by_chart (H.subschemeι ≫ p) Z (N.map (fun D => D.comap H.subschemeι)) →
      locally_generated_by_chart p (pushforward_ideal H.subschemeι Z) (H :: N)

theorem construction_independent_of_point {k : Type u} [Field k] {Y : Scheme.{u}}
    (p q : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType q]
    (h : p = q) (r : ℕ) (J : Y.IdealSheafData) :
    iterated_integral_closure k p r J = iterated_integral_closure k q r J := by
  subst h
  rfl

theorem construction_independent_of_point_with_ideal {k : Type u} [Field k] {Y : Scheme.{u}}
    (p q : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.LocallyOfFiniteType q]
    (h : p = q) (P : Y.IdealSheafData) (r : ℕ) (J : Y.IdealSheafData) :
    iterate_colon_ideal_sheaf k p P r J = iterate_colon_ideal_sheaf k q P r J := by
  subst h
  rfl

theorem iso_pushforward_equals_comap_inverse {A B : Scheme.{u}} (e : A ≅ B) (J : A.IdealSheafData) :
    pushforward_ideal e.hom J = J.comap e.inv := by
  rw [ideal_sheaf_smooth_resolution.eq_comap_inv_iso e.hom J,
    CategoryTheory.IsIso.Iso.inv_hom]

namespace ideal_sheaf_boundary_tower

theorem base_map_of_zeroth_section (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr 0 = T.stratum_inclusion := by
  have h0 : (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj 0 ≫ T.stratum_inclusion = T.stratum_inclusion := by
    rw [scheme_tower.proj_zero_2]
    exact Category.id_comp T.stratum_inclusion
  exact h0

private theorem comap_id_eq_self_ideal_sheaf_boundary_tower {X : Scheme.{u}} (E : List X.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap (CategoryTheory.CategoryStruct.id X)) E = E := by
  simp

theorem initial_step_preserves_list (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ 0 = E₀ := by
  rw [scheme_tower.iterated_boundary_list_zero]
  show List.map (fun D : T.scheme.IdealSheafData =>
      D.comap (CategoryTheory.CategoryStruct.id T.scheme)) E₀ = E₀
  exact comap_id_eq_self_ideal_sheaf_boundary_tower E₀

theorem initial_kernel_equals_boundary (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) :
    Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr 0) = T.boundary.get ⟨j, hj⟩ := by
  rw [tower_zero_morphism_eq_subscheme_inclusion hres hno T j hj I₀ E₀ s hpr]
  exact (Scheme.Hom.ker_comp_of_isIso s.isoZero.hom (T.boundary.get ⟨j, hj⟩).subschemeι).trans
    (Scheme.IdealSheafData.ker_subschemeι _)

private theorem chain_objects_noetherian_private
    (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (t : ℕ) :
    t ≤ s.length →
      AlgebraicGeometry.IsNoetherian ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj t) := by
  induction t with
  | zero =>
      intro _
      exact noetherian_iso_invariant (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).isoZero.symm
  | succ n ih =>
      intro ht
      have hn : n < s.length := ht
      have : AlgebraicGeometry.IsNoetherian ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj n) :=
        ih (le_of_lt hn)
      have hlen : n < (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).length := by
        rw [boundary_subscheme_length_preserved hres hno T j hj I₀ E₀ s hpr]
        exact hn
      exact noetherian_of_ideal_condition ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).blowup_map n hlen)

theorem chain_objects_noetherian (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (t : ℕ) (ht : t ≤ s.length) :
    AlgebraicGeometry.IsNoetherian ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj t) :=
  chain_objects_noetherian_private hres hno T j hj I₀ E₀ s hpr t ht

theorem kernel_bounded_by_center (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (t : ℕ) :
    Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) ≤
      (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t := by
  have key : Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) ≤
      Scheme.Hom.ker ((s.center t).subschemeι ≫
        boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) := by
    apply Scheme.Hom.le_ker_comp
  have h2 := (ideal_sheaf_data_comap_eq_kernel
    (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) (s.center t)).symm
  have h3 := (boundary_subscheme_center_identity hres hno T j hj I₀ E₀ s hpr t).symm
  exact le_of_le_of_eq key (h2.trans h3)

theorem base_change_at_zero (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (l : ℕ) :
    truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l 0 =
      iterated_integral_closure T.base T.stratum_inclusion l I₀ := by
  unfold truncation_ideal_sheaf_data
  rw [scheme_tower.iterated_ideal_base_case]
  show (iterated_integral_closure T.base T.stratum_inclusion l I₀).comap
      (CategoryTheory.CategoryStruct.id T.scheme) =
    iterated_integral_closure T.base T.stratum_inclusion l I₀
  simp

theorem step_zero_equals_center (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (t : ℕ) :
    truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr 0 t =
      (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t := by
  rfl

structure inductive_step_data_ideal_sheaf_boundary_tower (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition) (t : ℕ) : Prop where
  h_mult_bound_3 : ∀ l ≤ T.mult, ∀ i < t,
    ∃ B : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map i)
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center i) ^ (T.mult - l) * B =
        (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l i).comap
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map i)
  idx_lt : j < ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).length
  derivation_polynomial_eval_valuation_bound : ∀ [h_smooth_6 : AlgebraicGeometry.Smooth
        (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)]
      [inst_locally_of_finite_type : AlgebraicGeometry.LocallyOfFiniteType
        (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)], ∀ n < T.mult,
      iterated_integral_closure T.base (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) n
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t) ≤
        ⨆ l ≤ n, iterate_colon_ideal_sheaf T.base
          (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
          (Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t)) (n - l)
          (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t)
  h_invariant_2 :
    List.map (fun D => D.comap (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t))
        (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j) = s.boundary t
  tale_covering_condition_2 : tale_covering_condition (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t)
  boundary_eq_3 : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t)[j]'idx_lt =
      Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t)
  smooth_2 :
    AlgebraicGeometry.Smooth (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)

namespace inductive_step_data_ideal_sheaf_boundary_tower

theorem divisibility_from_inductive_step {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition} {t : ℕ}
    (h_divisor_resolution : inductive_step_data_ideal_sheaf_boundary_tower hres hno T j hj I₀ E₀ s hpr t) :
    ∀ i < t, ∃ B : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (i + 1)).IdealSheafData,
      ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map i)
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center i) ^ T.mult * B =
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult i).comap
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map i) := by
  intro i hi
  obtain ⟨B, hB⟩ := h_divisor_resolution.h_mult_bound_3 0 (Nat.zero_le T.mult) i hi
  refine ⟨B, ?_⟩
  rw [← step_zero_equals_center hres hno T j hj I₀ E₀ s hpr i, ← hB, Nat.sub_zero]

theorem comap_kernel_equals_ideal {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition} {t : ℕ}
    (h_divisor_resolution : inductive_step_data_ideal_sheaf_boundary_tower hres hno T j hj I₀ E₀ s hpr t) (ht : t ≤ s.length) :
    ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t).comap
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  ideal_sheaf_smooth_resolution.ideal_sheaf_boundary_tower.tower_ideal_comap_eq_target hres hno T j hj I₀ E₀ s hpr t ht h_divisor_resolution.divisibility_from_inductive_step

private theorem smooth_of_eq {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth f := by
  rw [h]
  exact hg

theorem center_support_containment {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition} {t : ℕ}
    (h_divisor_resolution : inductive_step_data_ideal_sheaf_boundary_tower hres hno T j hj I₀ E₀ s hpr t)
    (h_u_exists_4 : ideal_sheaf_power_condition T.base T.stratum_inclusion I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses) (ht : t < s.length) :
    (↑((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t).support :
        Set ↥((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj t)) ⊆
      ideal_sheaf_vanishing_set ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t) T.mult := by
  have h_smooth_31 : AlgebraicGeometry.Smooth (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) :=
    h_divisor_resolution.smooth_2
  have h_locally_finite_type_18 : AlgebraicGeometry.LocallyOfFiniteType
      (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) := inferInstance
  have h_convex_bound : boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
        truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t
      = (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
          (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.stratum_inclusion :=
    (Category.assoc _ _ _).symm
  have submean_ineq : (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
          (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.stratum_inclusion
      = (s.stratum_inclusion t ≫ boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀) ≫ T.stratum_inclusion :=
    congrArg (fun f : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).obj t ⟶ T.scheme => f ≫ T.stratum_inclusion)
      (proj_compatibility_ideal_sheaf_boundary_tower hres hno T j hj I₀ E₀ s hpr t)
  have h_quadratic_bound_3 : (s.stratum_inclusion t ≫ boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀) ≫ T.stratum_inclusion = s.composed_projection t :=
    (Category.assoc _ _ _).trans (tower_with_ideal_data.composed_projection_unfold s t).symm
  have hcomp := h_convex_bound.trans (submean_ineq.trans h_quadratic_bound_3)
  have smooth_hom : AlgebraicGeometry.Smooth (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
      truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) :=
    smooth_of_eq hcomp
      (tower_with_ideal_data.strat_morphisms_are_smooth generic_freeness_condition_holds hV s t (le_of_lt ht))
  have hdom := h_divisor_resolution.derivation_polynomial_eval_valuation_bound (T.mult - 1) (by omega)
  have h_ring_hom_log_bound : ∀ l < T.mult,
      truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t ^ T.mult ≤
        (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t ^ (T.mult - l) := by
    intro l hl
    exact tower_ideal_power_inequality_general hres hno T j hj I₀ E₀ s hpr h_u_exists_4 l hl t
      (le_of_lt ht) h_divisor_resolution.divisibility_from_inductive_step (fun i hi => h_divisor_resolution.h_mult_bound_3 l (le_of_lt hl) i hi)
  intro x hx
  rw [support_image_under_construction hres hno T j hj I₀ E₀ s hpr t] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have hy1 : y ∈ ideal_sheaf_vanishing_set (s.ideal t) T.mult := by
    have co_intertwining := s.h_tower_cond t ht
    exact co_intertwining hy
  have hy2 : y ∈ ideal_sheaf_vanishing_set
      (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t).comap
        (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t)) T.mult := by
    rw [h_divisor_resolution.comap_kernel_equals_ideal (le_of_lt ht)]
    exact hy1
  exact ideal_sheaf_membership_under_comap T.base
    (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
    (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) T.mult hm
    ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t)
    (fun l => truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t) hdom h_ring_hom_log_bound y hy2

private theorem closed_immersion_factors_through_kernel_blowup_smoothness_induction {S X : Scheme.{u}} (f : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion f] :
    ∃ e : S ≅ (Scheme.Hom.ker f).subscheme,
      e.hom ≫ (Scheme.Hom.ker f).subschemeι = f :=
  ⟨asIso f.toImage, f.toImage_imageι⟩

private theorem comap_composition {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (J : A.IdealSheafData) :
    pushforward_ideal g (pushforward_ideal f J) = pushforward_ideal (f ≫ g) J :=
  (Scheme.IdealSheafData.map_comp J f g).symm

private theorem lift_smoothness_through_closed_immersion {k : Type u} [Field k] [CharZero k]
    {P S : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (ι : S ⟶ P) [AlgebraicGeometry.IsClosedImmersion ι]
    (q : S ⟶ Spec (CommRingCat.of k)) (hq : ι ≫ p = q)
    (variety_of_ideal : S.IdealSheafData) (indexing_structure : List S.IdealSheafData) (N : List P.IdealSheafData)
    (hN : List.map (fun D : P.IdealSheafData => D.comap ι) N = indexing_structure)
    (h_regular_embedding_2 : tale_covering_condition p (Scheme.Hom.ker ι :: N))
    (ideal_restriction_norm_bound : locally_generated_by_chart q variety_of_ideal indexing_structure)
    (hlift : subscheme_ideal_sheaf_extension_property.{u}) :
    locally_generated_by_chart p (pushforward_ideal ι variety_of_ideal) (Scheme.Hom.ker ι :: N) := by
  obtain ⟨e, he⟩ := closed_immersion_factors_through_kernel_blowup_smoothness_induction ι
  have hinv : e.inv ≫ ι = (Scheme.Hom.ker ι).subschemeι := by
    have h := congrArg (fun m => e.inv ≫ m) he.symm
    simpa using h
  have hq' : e.inv ≫ q = (Scheme.Hom.ker ι).subschemeι ≫ p := by
    rw [← hq, ← Category.assoc, hinv]
  have hlist : List.map (fun D : S.IdealSheafData => D.comap e.inv) indexing_structure
      = List.map (fun D : P.IdealSheafData =>
          D.comap (Scheme.Hom.ker ι).subschemeι) N := by
    rw [← hN, List.map_map]
    refine List.map_congr_left ?_
    intro D _
    show (D.comap ι).comap e.inv = D.comap (Scheme.Hom.ker ι).subschemeι
    rw [← hinv]
    simp
  have morphism_evaluation_at_points : locally_generated_by_chart ((Scheme.Hom.ker ι).subschemeι ≫ p) (variety_of_ideal.comap e.inv)
      (List.map (fun D : P.IdealSheafData =>
        D.comap (Scheme.Hom.ker ι).subschemeι) N) := by
    have h := covering_property_preserved_under_iso q e.symm variety_of_ideal indexing_structure ideal_restriction_norm_bound
    simp only [Iso.symm_hom] at h
    rw [hq', hlist] at h
    exact h
  have hfin := hlift k P p (Scheme.Hom.ker ι) N h_regular_embedding_2 (variety_of_ideal.comap e.inv) morphism_evaluation_at_points
  have h_zero_locus_prop : pushforward_ideal (Scheme.Hom.ker ι).subschemeι (variety_of_ideal.comap e.inv)
      = pushforward_ideal ι variety_of_ideal := by
    rw [← iso_pushforward_equals_comap_inverse e variety_of_ideal, comap_composition e.hom _ variety_of_ideal, he]
  rwa [h_zero_locus_prop] at hfin

theorem resolution_step_with_ker_inserted {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition} {t : ℕ}
    (h_divisor_resolution : inductive_step_data_ideal_sheaf_boundary_tower hres hno T j hj I₀ E₀ s hpr t)
    (hlift : subscheme_ideal_sheaf_extension_property.{u}) (ht : t < s.length) :
    locally_generated_by_chart (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
      (Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) ::
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j) := by
  have hsmooth : AlgebraicGeometry.Smooth (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) :=
    h_divisor_resolution.smooth_2
  have tale_covering_condition_3 : tale_covering_condition (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      (Scheme.Hom.ker (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) ::
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j) := by
    have h1 := drop_preserves_validity (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t) j h_divisor_resolution.idx_lt h_divisor_resolution.tale_covering_condition_2
    rwa [eraseIdx_eq_cons_eraseIdx _ _ h_divisor_resolution.idx_lt, h_divisor_resolution.boundary_eq_3] at h1
  have h_convex_bound : boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
        truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t
      = (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
          (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.stratum_inclusion :=
    (Category.assoc _ _ _).symm
  have submean_ineq : (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
          (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t) ≫ T.stratum_inclusion
      = (s.stratum_inclusion t ≫ boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀) ≫ T.stratum_inclusion :=
    congrArg (fun f : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).obj t ⟶ T.scheme => f ≫ T.stratum_inclusion)
      (proj_compatibility_ideal_sheaf_boundary_tower hres hno T j hj I₀ E₀ s hpr t)
  have h_quadratic_bound_3 : (s.stratum_inclusion t ≫ boundary_subscheme_inclusion_ideal_sheaf_boundary_tower_2 T j hj I₀ E₀) ≫ T.stratum_inclusion = s.composed_projection t :=
    (Category.assoc _ _ _).trans (tower_with_ideal_data.composed_projection_unfold s t).symm
  have hq : boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t ≫
      truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t = s.composed_projection t :=
    h_convex_bound.trans (submean_ineq.trans h_quadratic_bound_3)
  have ideal_restriction_norm_bound : locally_generated_by_chart (s.composed_projection t) (s.center t) (s.boundary t) := by
    rw [tower_with_ideal_data.composed_projection_unfold]
    exact s.boundary_chart_satisfies_condition t ht
  rw [boundary_subscheme_center_identity hres hno T j hj I₀ E₀ s hpr t]
  exact lift_smoothness_through_closed_immersion (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
    (boundary_subscheme_morphism_ideal_sheaf_boundary_tower_2 hres hno T j hj I₀ E₀ s hpr t) (s.composed_projection t) hq (s.center t)
    (s.boundary t) (((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t).eraseIdx j)
    h_divisor_resolution.h_invariant_2 tale_covering_condition_3 ideal_restriction_norm_bound hlift

theorem ideal_containment_without_ker {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition} {t : ℕ}
    (h_divisor_resolution : inductive_step_data_ideal_sheaf_boundary_tower hres hno T j hj I₀ E₀ s hpr t)
    (hlift : subscheme_ideal_sheaf_extension_property.{u}) (ht : t < s.length) :
    locally_generated_by_chart (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t) := by
  have hcons := resolution_step_with_ker_inserted h_divisor_resolution hlift ht
  refine insert_preserves_relation_to_element (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t) j h_divisor_resolution.idx_lt ?_
  rw [eraseIdx_eq_cons_eraseIdx _ j h_divisor_resolution.idx_lt, h_divisor_resolution.boundary_eq_3]
  exact hcons

theorem existence_of_lift_ideal
    {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition} {t : ℕ}
    (h_divisor_resolution : inductive_step_data_ideal_sheaf_boundary_tower hres hno T j hj I₀ E₀ s hpr t)
    (h_u_exists_4 : ideal_sheaf_power_condition T.base T.stratum_inclusion I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses) (hlift : subscheme_ideal_sheaf_extension_property.{u})
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    ∃ B : ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (t + 1)).IdealSheafData,
      ideal_sheaf_data_comap ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t)
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t) ^ (T.mult - l) * B =
        (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t).comap
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t) := by
  rcases hl.lt_or_eq with hlt | h
  · have h_smooth_11 : AlgebraicGeometry.Smooth
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.stratum_inclusion) := h_divisor_resolution.smooth_2
    have h_noetherian_adjoin : AlgebraicGeometry.IsNoetherian
        ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj (t + 1)) :=
      chain_objects_noetherian hres hno T j hj I₀ E₀ s hpr (t + 1) ht
    have house_pow_le_pow_house := tower_ideal_power_inequality_general hres hno T j hj I₀ E₀ s hpr h_u_exists_4 l hlt t
      (le_of_lt ht) h_divisor_resolution.divisibility_from_inductive_step (h_divisor_resolution.h_mult_bound_3 l hl)
    have hcos := smooth_ideal_power_containment T.base
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).proj t ≫ T.stratum_inclusion)
      (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t) l T.mult hlt house_pow_le_pow_house
    have add_order_eq_n_2 := (center_support_containment h_divisor_resolution h_u_exists_4 hm hV ht).trans hcos
    have hlen : t < (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).length := by
      rw [boundary_subscheme_length_preserved hres hno T j hj I₀ E₀ s hpr]
      exact ht
    exact scheme_tower.tower_ideal_divisibility_smooth (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr)
      T.stratum_inclusion (iterated_integral_closure T.base T.stratum_inclusion l I₀) (T.mult - l) t hlen
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t) (ideal_containment_without_ker h_divisor_resolution hlift ht) add_order_eq_n_2
  · refine ⟨(truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t).comap
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).map t), ?_⟩
    rw [h, Nat.sub_self, pow_zero, one_mul]

theorem ideal_power_bound_blowup_smoothness_induction {hres : existence_of_factorization_through_closed_immersion.{u}}
    {hno : noetherian_preservation_prop.{u}} {T : torsion_data.{u}}
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    {j : ℕ} {hj : j < T.boundary.length}
    {I₀ : T.scheme.IdealSheafData} {E₀ : List T.scheme.IdealSheafData}
    {s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism}
    {hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition} {t : ℕ}
    (h_divisor_resolution : inductive_step_data_ideal_sheaf_boundary_tower hres hno T j hj I₀ E₀ s hpr t)
    (h_u_exists_4 : ideal_sheaf_power_condition T.base T.stratum_inclusion I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (substitute_boundary_subscheme T j hj I₀ E₀).good_hypotheses) (hlift : subscheme_ideal_sheaf_extension_property.{u})
    (ht : t < s.length) (l : ℕ) (hl : l ≤ T.mult) :
    truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t ≤
      (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t ^ (T.mult - l) := by
  rcases hl.lt_or_eq with hlt | h
  · have h_smooth_11 : AlgebraicGeometry.Smooth
        (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t) := h_divisor_resolution.smooth_2
    have house_pow_le_pow_house := tower_ideal_power_inequality_general hres hno T j hj I₀ E₀ s hpr h_u_exists_4 l hlt t
      (le_of_lt ht) h_divisor_resolution.divisibility_from_inductive_step (h_divisor_resolution.h_mult_bound_3 l hl)
    have hcos := smooth_ideal_power_containment T.base
      (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult t) l T.mult hlt house_pow_le_pow_house
    exact smooth_ideal_power_from_list (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).center t)
      (truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr l t)
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ t) (ideal_containment_without_ker h_divisor_resolution hlift ht)
      (T.mult - l) ((center_support_containment h_divisor_resolution h_u_exists_4 hm hV ht).trans hcos)
  · rw [h, Nat.sub_self, pow_zero]
    exact le_top

end inductive_step_data_ideal_sheaf_boundary_tower

private theorem comap_list_map_composition_ideal_sheaf_boundary_tower_2 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (L : List C.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap f)
        (List.map (fun D : C.IdealSheafData => D.comap g) L)
      = List.map (fun D : C.IdealSheafData => D.comap (f ≫ g)) L := by
  rw [List.map_map]
  refine List.map_congr_left ?_
  intro D _
  simp

theorem base_case_ideal_condition (hres : existence_of_factorization_through_closed_immersion.{u})
    (hno : noetherian_preservation_prop.{u}) (T : torsion_data.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.stratum_inclusion]
    [AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (substitute_boundary_subscheme T j hj I₀ E₀).ultrafilter_limit_homomorphism)
    (hpr : (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data s).toscheme_tower.proper_subscheme_condition)
    (h_disjoint_surj_2 : tale_covering_condition T.stratum_inclusion E₀) (h_j_le_e : j < E₀.length)
    (exists_index_x : E₀[j]'h_j_le_e = T.boundary[j]'hj)
    (h_diag_approx : (E₀.eraseIdx j).take (T.boundary.length - 1) = E₀.eraseIdx j) :
    inductive_step_data_ideal_sheaf_boundary_tower hres hno T j hj I₀ E₀ s hpr 0 := by
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).iterated_boundary_list E₀ 0 = E₀ :=
    initial_step_preserves_list hres hno T j hj I₀ E₀ s hpr
  have eval_homogeneous_scaling_integral_nullstellensatz : truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr 0 = T.stratum_inclusion :=
    base_map_of_zeroth_section hres hno T j hj I₀ E₀ s hpr
  have : @AlgebraicGeometry.LocallyOfFiniteType
      ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).obj 0)
      (Spec (CommRingCat.of T.base)) T.stratum_inclusion :=
    ‹AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion›
  have diagram_commutes : (boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult 0 = I₀ := by
    rw [scheme_tower.iterated_ideal_base_case]
    show I₀.comap (CategoryTheory.CategoryStruct.id T.scheme) = I₀
    simp
  have nonneg_product_8 : (substitute_boundary_subscheme T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
          D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
          ((E₀.eraseIdx j).take (T.boundary.length - 1)) := rfl
  have ideal_restriction_norm_bound : (substitute_boundary_subscheme T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
          D.comap (T.boundary.get ⟨j, hj⟩).subschemeι) (E₀.eraseIdx j) :=
    nonneg_product_8.trans (congrArg (List.map (fun D : T.scheme.IdealSheafData =>
      D.comap (T.boundary.get ⟨j, hj⟩).subschemeι)) h_diag_approx)
  have h_algebra_map_eq_2 : List.map (fun D : (substitute_boundary_subscheme T j hj I₀ E₀).scheme.IdealSheafData =>
        D.comap s.isoZero.hom) (substitute_boundary_subscheme T j hj I₀ E₀).boundary
      = List.map (fun D : T.scheme.IdealSheafData =>
        D.comap (s.isoZero.hom ≫ (T.boundary.get ⟨j, hj⟩).subschemeι)) (E₀.eraseIdx j) :=
    (congrArg (List.map (fun D : (substitute_boundary_subscheme T j hj I₀ E₀).scheme.IdealSheafData =>
        D.comap s.isoZero.hom)) ideal_restriction_norm_bound).trans
      (comap_list_map_composition_ideal_sheaf_boundary_tower_2 s.isoZero.hom (T.boundary.get ⟨j, hj⟩).subschemeι (E₀.eraseIdx j))
  refine
    { h_mult_bound_3 := ?_
      idx_lt := by rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]; exact h_j_le_e
      derivation_polynomial_eval_valuation_bound := ?_
      h_invariant_2 := ?_
      tale_covering_condition_2 := ?_
      boundary_eq_3 := ?_
      smooth_2 := ?_ }
  · intro l _ i hi
    exact absurd hi (Nat.not_lt_zero i)
  · intro _ _ n _
    have h1 : iterated_integral_closure T.base (truncation_proj_to_base hres hno T j hj I₀ E₀ s hpr 0) n
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult 0)
        = iterated_integral_closure T.base T.stratum_inclusion n
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult 0) :=
      construction_independent_of_point _ _ eval_homogeneous_scaling_integral_nullstellensatz n _
    have h2 : iterated_integral_closure T.base T.stratum_inclusion n
          ((boundary_subscheme_construction hres hno T j hj I₀ E₀ s hpr).ideal_sheaf_data_pullback_ideal_sheaf_smooth_resolution I₀ T.mult 0)
        = iterated_integral_closure T.base T.stratum_inclusion n I₀ := by
      rw [diagram_commutes]
    have h3 : iterated_integral_closure T.base T.stratum_inclusion n I₀
        = truncation_ideal_sheaf_data hres hno T j hj I₀ E₀ s hpr n 0 :=
      (base_change_at_zero hres hno T j hj I₀ E₀ s hpr n).symm
    refine le_iSup₂_of_le n le_rfl ?_
    rw [Nat.sub_self, iterate_colon_zero]
    exact le_of_eq (h1.trans (h2.trans h3))
  · rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure, tower_zero_morphism_eq_subscheme_inclusion hres hno T j hj I₀ E₀ s hpr,
      tower_with_ideal_data.boundary_zero s]
    exact h_algebra_map_eq_2.symm
  · rw [homogeneous_poly_eval_bound_galois_valuation_analytic_structure, eval_homogeneous_scaling_integral_nullstellensatz]
    exact h_disjoint_surj_2
  · rw [initial_kernel_equals_boundary hres hno T j hj I₀ E₀ s hpr]
    simp only [homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
    exact exists_index_x
  · rw [eval_homogeneous_scaling_integral_nullstellensatz]
    exact ‹AlgebraicGeometry.Smooth T.stratum_inclusion›

end ideal_sheaf_boundary_tower

end ideal_sheaf_smooth_resolution

end
