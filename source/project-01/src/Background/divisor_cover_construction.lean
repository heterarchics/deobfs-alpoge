import Mathlib
import Background.pushforward_ideal_filtration
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.scheme_open_cover_reduced
import Background.ideal_sheaf_power_iteration
import Background.ideal_sheaf_lcm_bound
import Background.closed_immersion_pullback
import Background.ideal_sheaf_decomposition
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped Classical

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace divisor_cover_construction

def construct_cover_data_divisor_cover_construction (T : torsion_data.{u}) : T.ultrafilter_limit_homomorphism :=
  (trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary).to_ideal_sheaf_data

def local_condition_on_chart (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) {U : X.Opens} {n : ℕ}
    (c : tale_chart_data p U n) (j : Fin n) : Prop :=
  c.pullback_ideal {j} ≤ ideal_sheaf_data_restrict (iterate_ideal_sheaf_op k p I m) U

structure finite_open_cover_data (T : torsion_data.{u}) : Type (u + 1) where
  idx : Type u
  idx_finite : Finite idx
  open_cover_sets : idx → T.scheme.Opens
  span_of_evaluated_polys : (i : idx) → (open_cover_sets i).toScheme.IdealSheafData

instance finite_open_cover_data_finite_instance {T : torsion_data.{u}} (D : finite_open_cover_data T) : Finite D.idx :=
  D.idx_finite

structure valid_dichotomy_cover (T : torsion_data.{u}) (D : finite_open_cover_data T)
    (hft : LocallyOfFiniteType T.stratum_inclusion) (W : T.scheme.IdealSheafData) (μ : ℕ) : Prop where
  covers : iSup D.open_cover_sets = ⊤
  is_affine_open_3 : ∀ i : D.idx, IsAffineOpen (D.open_cover_sets i)
  dichotomy : ∀ i : D.idx,
    (Disjoint (ideal_sheaf_vanishing_set W μ) ((D.open_cover_sets i : T.scheme.Opens) : Set ↥T.scheme) ∧
      D.span_of_evaluated_polys i = ⊤) ∨
    (∃ (n : ℕ) (c : tale_chart_data T.stratum_inclusion (D.open_cover_sets i) n) (j : Fin n),
      D.span_of_evaluated_polys i = c.pullback_ideal {j} ∧
        @local_condition_on_chart T.base _ T.scheme T.stratum_inclusion hft W μ (D.open_cover_sets i) n c j)

def trivial_single_chart_cover (T : torsion_data.{u}) : finite_open_cover_data T where
  idx := PUnit.{u + 1}
  idx_finite := inferInstance
  open_cover_sets := fun _ => ⊤
  span_of_evaluated_polys := fun _ => ⊤

def select_divisor_of_finite_type (T : torsion_data.{u}) (hft : LocallyOfFiniteType T.stratum_inclusion)
    (W : T.scheme.IdealSheafData) (μ : ℕ) : finite_open_cover_data T :=
  if h : ∃ D : finite_open_cover_data T, valid_dichotomy_cover T D hft W μ then h.choose else trivial_single_chart_cover T

def finite_open_cover_data.divisor_total_space {T : torsion_data.{u}} (D : finite_open_cover_data T) : Scheme.{u} :=
  disjoint_union_of_opens T.scheme D.open_cover_sets

def finite_open_cover_data.divisor_structure_morphism {T : torsion_data.{u}} (D : finite_open_cover_data T) : D.divisor_total_space ⟶ T.scheme :=
  disjoint_union_to_scheme_morphism T.scheme D.open_cover_sets

def finite_open_cover_data.ι {T : torsion_data.{u}} (D : finite_open_cover_data T) (i : D.idx) :
    (D.open_cover_sets i).toScheme ⟶ D.divisor_total_space :=
  Sigma.ι (fun i => (D.open_cover_sets i).toScheme) i

def finite_open_cover_data.divisor_ideal_sheaf_data {T : torsion_data.{u}} (D : finite_open_cover_data T) : D.divisor_total_space.IdealSheafData :=
  ⨅ i : D.idx, pushforward_ideal (D.ι i) (D.span_of_evaluated_polys i)

def finite_open_cover_data.pullback_data_along_divisor {T : torsion_data.{u}} (D : finite_open_cover_data T) (W : T.scheme.IdealSheafData)
    (μ : ℕ) : torsion_data.{u} where
  base := T.base
  instField := T.instField
  scheme := D.divisor_total_space
  stratum_inclusion := D.divisor_structure_morphism ≫ T.stratum_inclusion
  ideal := W.comap D.divisor_structure_morphism
  mult := μ
  boundary := T.boundary.map (fun derivation_structure_standard_etale_charts => derivation_structure_standard_etale_charts.comap D.divisor_structure_morphism)

section approximation_error_bound_main_result_estimates

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def iterate_ideal_sheaf_along_sequence (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (H : X.IdealSheafData) :
    (i : ℕ) → (s.obj i).IdealSheafData
  | 0 => H.comap s.isoZero.hom
  | i + 1 => ideal_sheaf_data_ker_of_morphism (s.map i) (s.center i) (iterate_ideal_sheaf_along_sequence s H i)

theorem iterate_ideal_sheaf_zero (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (H : X.IdealSheafData) :
    iterate_ideal_sheaf_along_sequence s H 0 = H.comap s.isoZero.hom := rfl

theorem iterate_ideal_sheaf_succ (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (H : X.IdealSheafData) (i : ℕ) :
    iterate_ideal_sheaf_along_sequence s H (i + 1) =
      ideal_sheaf_data_ker_of_morphism (s.map i) (s.center i) (iterate_ideal_sheaf_along_sequence s H i) := rfl

def final_ideal_sheaf_data (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (H : X.IdealSheafData) :
    (s.obj s.length).IdealSheafData :=
  iterate_ideal_sheaf_along_sequence s H s.length

theorem final_ideal_sheaf_data_unfold (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (H : X.IdealSheafData) :
    final_ideal_sheaf_data s H = iterate_ideal_sheaf_along_sequence s H s.length := rfl

def try_extend_divisor (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (d : scheme_tower (s.obj s.length)) :
    Option (deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :=
  if h : d.tower_conditions (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) then
    some (d.build_tower_object (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) h)
  else
    none

def extend_or_keep_sequence (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (d : scheme_tower (s.obj s.length)) : deformation_data_ideal_sheaf_smooth_resolution p I m E :=
  match try_extend_divisor s d with
  | some t => s.build_combined_tower t hinv
  | none => s

end approximation_error_bound_main_result_estimates

def canonical_ideal_sheaf_data (S : torsion_data.{u}) (hft : LocallyOfFiniteType S.stratum_inclusion) :
    S.scheme.IdealSheafData :=
  @optimal_ideal_sheaf S.base _ _ S.scheme S.stratum_inclusion hft S.ideal S.mult

def restrict_to_final_object (S : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (hft : LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : torsion_data.{u} where
  base := S.base
  instField := S.instField
  scheme := s.obj s.length
  stratum_inclusion := s.proj s.length ≫ S.stratum_inclusion
  ideal :=
    @optimal_ideal_sheaf S.base _ _ (s.obj s.length) (s.proj s.length ≫ S.stratum_inclusion) hft
      (s.ideal s.length) S.mult
  mult := factorial_times_lcm S.mult
  boundary := extra ++ (s.boundary s.length).drop keep

def conditional_resolution_step (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.ultrafilter_limit_homomorphism)
    (S : torsion_data.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (h_keep_count : ℕ) :
    deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary :=
  if hft : LocallyOfFiniteType (s.proj s.length ≫ S.stratum_inclusion) then
    if hdim : (restrict_to_final_object S s hft extra keep).dim ≤ T.dim then
      extend_or_keep_sequence hinv s
        (scheme_tower.to_diagram (rc (restrict_to_final_object S s hft extra keep) hdim h_keep_count).toblowup_sequence)
    else s
  else s

def recursive_boundary_sequence (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.ultrafilter_limit_homomorphism) (S : torsion_data.{u}) :
    ℕ → deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary
  | 0 => trivial_tower_data S.stratum_inclusion S.ideal S.mult S.boundary
  | j + 1 => conditional_resolution_step hinv T rc S (recursive_boundary_sequence hinv T rc S j) [] 0 j

def boundary_with_ideal_sheaf (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.ultrafilter_limit_homomorphism) (S : torsion_data.{u})
    (H : S.scheme.IdealSheafData) : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary :=
  conditional_resolution_step hinv T rc S (recursive_boundary_sequence hinv T rc S S.boundary.length)
    [final_ideal_sheaf_data (recursive_boundary_sequence hinv T rc S S.boundary.length) H] S.boundary.length 0

def subset_lemma (T S : torsion_data.{u}) (φ : S.scheme ⟶ T.scheme)
    (s : deformation_data_ideal_sheaf_smooth_resolution S.stratum_inclusion S.ideal S.mult S.boundary) :
    Option (scheme_tower T.scheme) :=
  if h : ∃ d : scheme_tower T.scheme,
      morphism_respects_complexes φ s.toscheme_tower.to_sphereLike d.to_sphereLike then
    some h.choose
  else
    none

def divisor_to_valuation (T : torsion_data.{u}) (d : scheme_tower T.scheme) : T.ultrafilter_limit_homomorphism :=
  if h : d.tower_conditions T.stratum_inclusion T.ideal T.mult T.boundary then
    (d.build_tower_object T.stratum_inclusion T.ideal T.mult T.boundary h).to_ideal_sheaf_data
  else
    construct_cover_data_divisor_cover_construction T

def remove_top_boundary (T : torsion_data.{u}) : torsion_data.{u} :=
  T.set_boundary (T.boundary.filter (fun D => decide (D ≠ ⊤)))

theorem remove_top_boundary_unfold (T : torsion_data.{u}) :
    remove_top_boundary T = T.set_boundary (T.boundary.filter (fun D => decide (D ≠ ⊤))) := rfl

@[simp] theorem remove_top_boundary_base (T : torsion_data.{u}) : (remove_top_boundary T).base = T.base := rfl

@[simp] theorem remove_top_boundary_scheme (T : torsion_data.{u}) : (remove_top_boundary T).scheme = T.scheme := rfl

@[simp] theorem remove_top_boundary_ring (T : torsion_data.{u}) : (remove_top_boundary T).stratum_inclusion = T.stratum_inclusion := rfl

@[simp] theorem remove_top_boundary_ideal (T : torsion_data.{u}) : (remove_top_boundary T).ideal = T.ideal := rfl

@[simp] theorem remove_top_boundary_mult (T : torsion_data.{u}) : (remove_top_boundary T).mult = T.mult := rfl

@[simp] theorem remove_top_boundary_dim (T : torsion_data.{u}) : (remove_top_boundary T).dim = T.dim := rfl

theorem remove_top_boundary_boundary_eq (T : torsion_data.{u}) :
    (remove_top_boundary T).boundary = T.boundary.filter (fun D => decide (D ≠ ⊤)) := rfl

def resolve_with_finite_type (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.ultrafilter_limit_homomorphism) (ratio_le_sum_cross : T.good_hypotheses) : T.ultrafilter_limit_homomorphism :=
  have hft : LocallyOfFiniteType (remove_top_boundary T).stratum_inclusion := ratio_le_sum_cross.locally_finite_type_13
  let W := canonical_ideal_sheaf_data (remove_top_boundary T) hft
  let μ := factorial_times_lcm (remove_top_boundary T).mult
  let D := select_divisor_of_finite_type (remove_top_boundary T) hft W μ
  let S := D.pullback_data_along_divisor W μ
  match subset_lemma (remove_top_boundary T) S D.divisor_structure_morphism (boundary_with_ideal_sheaf hinv (remove_top_boundary T) rc S D.divisor_ideal_sheaf_data) with
  | some d => divisor_to_valuation T d
  | none => construct_cover_data_divisor_cover_construction T

def node_preimage_positions (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.ultrafilter_limit_homomorphism) : T.ultrafilter_limit_homomorphism :=
  if ratio_le_sum_cross : T.good_hypotheses then
    if ideal_sheaf_vanishing_set T.ideal T.mult = ∅ then construct_cover_data_divisor_cover_construction T else resolve_with_finite_type hinv T rc ratio_le_sum_cross
  else
    construct_cover_data_divisor_cover_construction T

theorem valuation_empty_ideal_default (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.ultrafilter_limit_homomorphism) (ratio_le_sum_cross : T.good_hypotheses)
    (h : ideal_sheaf_vanishing_set T.ideal T.mult = ∅) : node_preimage_positions hinv T rc = construct_cover_data_divisor_cover_construction T := by
  unfold node_preimage_positions
  rw [dif_pos ratio_le_sum_cross, if_pos h]

def extend_to_larger_dim (hinv : ideal_sheaf_data_compat_class.{u}) :
    ∀ T : torsion_data.{u}, (∀ S : torsion_data.{u}, S.dim ≤ T.dim → ℕ → S.ultrafilter_limit_homomorphism) → T.ultrafilter_limit_homomorphism :=
  fun T rc => node_preimage_positions hinv T rc

end divisor_cover_construction

end ideal_sheaf_smooth_resolution

end
