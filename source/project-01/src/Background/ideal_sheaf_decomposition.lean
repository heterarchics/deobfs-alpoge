import Mathlib
import Background.stalk_ideal_germ
import Background.ideal_sheaf_cover_invariants
import Background.monomial_ideal_sheaf
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.iterated_ideal_sheaf
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

open scoped Classical

noncomputable section

namespace ideal_sheaf_smooth_resolution

section Splitting

variable {X : Scheme.{u}}

def find_decomposition_pair (E : List X.IdealSheafData) (I : X.IdealSheafData) :
    X.IdealSheafData × X.IdealSheafData :=
  if h : ∃ q : X.IdealSheafData × X.IdealSheafData, factorization_with_support_condition E I q.1 q.2 then
    h.choose
  else (⊤, I)

def decomposition_first_component (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  (find_decomposition_pair E I).1

def decomposition_second_component (E : List X.IdealSheafData) (I : X.IdealSheafData) : X.IdealSheafData :=
  (find_decomposition_pair E I).2

theorem decomposition_pair_satisfies_relation (E : List X.IdealSheafData) (I : X.IdealSheafData)
    (h : ∃ q : X.IdealSheafData × X.IdealSheafData, factorization_with_support_condition E I q.1 q.2) :
    factorization_with_support_condition E I (decomposition_first_component E I) (decomposition_second_component E I) := by
  unfold decomposition_first_component decomposition_second_component find_decomposition_pair
  rw [dif_pos h]
  exact h.choose_spec

end Splitting

section section_name_71

variable {X : Scheme.{u}}

def global_bound_of_ideal_sheaf (N : X.IdealSheafData) : ℕ :=
  sSup {n : ℕ | ∃ x : ↥X, (n : ℕ∞) ≤ ideal_sheaf_order N x}

def bound_on_set_of_ideal_sheaf (N : X.IdealSheafData) (S : Set ↥X) : ℕ :=
  sSup {n : ℕ | ∃ x ∈ S, (n : ℕ∞) ≤ ideal_sheaf_order N x}

end section_name_71

section section_scope_17

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def try_extend_resolution_step (s : deformation_data_ideal_sheaf_smooth_resolution p I m E) (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : tower_with_ideal_data (s.proj s.length ≫ p) J μ (s.boundary s.length)) :
    Option (deformation_data_ideal_sheaf_smooth_resolution (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)) :=
  if h : (scheme_tower.to_diagram t.toblowup_sequence).tower_conditions (s.proj s.length ≫ p) (s.ideal s.length) m
      (s.boundary s.length) then
    some ((scheme_tower.to_diagram t.toblowup_sequence).build_tower_object (s.proj s.length ≫ p)
      (s.ideal s.length) m (s.boundary s.length) h)
  else
    none

def extend_resolution_with_inversion (hinv : ideal_sheaf_data_compat_class.{u}) (s : deformation_data_ideal_sheaf_smooth_resolution p I m E)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ)
    (t : tower_with_ideal_data (s.proj s.length ≫ p) J μ (s.boundary s.length)) :
    deformation_data_ideal_sheaf_smooth_resolution p I m E :=
  match try_extend_resolution_step s J μ t with
  | some d => s.build_combined_tower d hinv
  | none => s

end section_scope_17

section section_scope

def update_resolution_data (T : torsion_data.{u})
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) : torsion_data.{u} where
  base := T.base
  instField := T.instField
  scheme := s.obj s.length
  stratum_inclusion := s.proj s.length ≫ T.stratum_inclusion
  ideal := J
  mult := μ
  boundary := s.boundary s.length

def conditional_resolution_step (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism)
    (s : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary)
    (J : (s.obj s.length).IdealSheafData) (μ : ℕ) :
    deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary :=
  if h : (update_resolution_data T s J μ).dim ≤ T.dim then
    extend_resolution_with_inversion hinv s J μ (rc (update_resolution_data T s J μ) h)
  else s

def iterate_resolution_sequence (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism) :
    ℕ → deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary
  | 0 => trivial_tower_data T.stratum_inclusion T.ideal T.mult T.boundary
  | n + 1 =>
    if T.mult ≤
          global_bound_of_ideal_sheaf (decomposition_second_component ((iterate_resolution_sequence hinv T rc n).boundary
            (iterate_resolution_sequence hinv T rc n).length)
            ((iterate_resolution_sequence hinv T rc n).ideal (iterate_resolution_sequence hinv T rc n).length)) ∧
        (ideal_sheaf_vanishing_set
            (decomposition_second_component ((iterate_resolution_sequence hinv T rc n).boundary
              (iterate_resolution_sequence hinv T rc n).length)
              ((iterate_resolution_sequence hinv T rc n).ideal (iterate_resolution_sequence hinv T rc n).length))
            (global_bound_of_ideal_sheaf (decomposition_second_component ((iterate_resolution_sequence hinv T rc n).boundary
              (iterate_resolution_sequence hinv T rc n).length)
              ((iterate_resolution_sequence hinv T rc n).ideal
                (iterate_resolution_sequence hinv T rc n).length)))).Nonempty then
      conditional_resolution_step hinv T rc (iterate_resolution_sequence hinv T rc n)
        (decomposition_second_component ((iterate_resolution_sequence hinv T rc n).boundary
          (iterate_resolution_sequence hinv T rc n).length)
          ((iterate_resolution_sequence hinv T rc n).ideal (iterate_resolution_sequence hinv T rc n).length))
        (global_bound_of_ideal_sheaf (decomposition_second_component ((iterate_resolution_sequence hinv T rc n).boundary
          (iterate_resolution_sequence hinv T rc n).length)
          ((iterate_resolution_sequence hinv T rc n).ideal (iterate_resolution_sequence hinv T rc n).length)))
    else iterate_resolution_sequence hinv T rc n

def resolve_to_stabilization (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism) :
    deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary :=
  iterate_resolution_sequence hinv T rc (global_bound_of_ideal_sheaf (decomposition_second_component T.boundary T.ideal) + 1)

def iterate_multiplicity_resolution (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism)
    (s₀ : deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary) :
    ℕ → deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary
  | 0 => s₀
  | n + 1 =>
    if 1 ≤
        bound_on_set_of_ideal_sheaf
          (decomposition_second_component ((iterate_multiplicity_resolution hinv T rc s₀ n).boundary
            (iterate_multiplicity_resolution hinv T rc s₀ n).length)
            ((iterate_multiplicity_resolution hinv T rc s₀ n).ideal (iterate_multiplicity_resolution hinv T rc s₀ n).length))
          (ideal_sheaf_vanishing_set ((iterate_multiplicity_resolution hinv T rc s₀ n).ideal
            (iterate_multiplicity_resolution hinv T rc s₀ n).length) T.mult) then
      conditional_resolution_step hinv T rc (iterate_multiplicity_resolution hinv T rc s₀ n)
        (decomposition_second_component ((iterate_multiplicity_resolution hinv T rc s₀ n).boundary
            (iterate_multiplicity_resolution hinv T rc s₀ n).length)
            ((iterate_multiplicity_resolution hinv T rc s₀ n).ideal (iterate_multiplicity_resolution hinv T rc s₀ n).length) ^ T.mult ⊔
          (iterate_multiplicity_resolution hinv T rc s₀ n).ideal (iterate_multiplicity_resolution hinv T rc s₀ n).length ^
            bound_on_set_of_ideal_sheaf
              (decomposition_second_component ((iterate_multiplicity_resolution hinv T rc s₀ n).boundary
                (iterate_multiplicity_resolution hinv T rc s₀ n).length)
                ((iterate_multiplicity_resolution hinv T rc s₀ n).ideal (iterate_multiplicity_resolution hinv T rc s₀ n).length))
              (ideal_sheaf_vanishing_set ((iterate_multiplicity_resolution hinv T rc s₀ n).ideal
                (iterate_multiplicity_resolution hinv T rc s₀ n).length) T.mult))
        (T.mult *
          bound_on_set_of_ideal_sheaf
            (decomposition_second_component ((iterate_multiplicity_resolution hinv T rc s₀ n).boundary
              (iterate_multiplicity_resolution hinv T rc s₀ n).length)
              ((iterate_multiplicity_resolution hinv T rc s₀ n).ideal (iterate_multiplicity_resolution hinv T rc s₀ n).length))
            (ideal_sheaf_vanishing_set ((iterate_multiplicity_resolution hinv T rc s₀ n).ideal
              (iterate_multiplicity_resolution hinv T rc s₀ n).length) T.mult))
    else iterate_multiplicity_resolution hinv T rc s₀ n

def resolve_multiplicity_sequence (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism) :
    deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary :=
  iterate_multiplicity_resolution hinv T rc (resolve_to_stabilization hinv T rc)
    (bound_on_set_of_ideal_sheaf
      (decomposition_second_component ((resolve_to_stabilization hinv T rc).boundary (resolve_to_stabilization hinv T rc).length)
        ((resolve_to_stabilization hinv T rc).ideal (resolve_to_stabilization hinv T rc).length))
      (ideal_sheaf_vanishing_set ((resolve_to_stabilization hinv T rc).ideal (resolve_to_stabilization hinv T rc).length) T.mult) + 1)

def final_resolution_with_inversion (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism) :
    deformation_data_ideal_sheaf_smooth_resolution T.stratum_inclusion T.ideal T.mult T.boundary :=
  (resolve_multiplicity_sequence hinv T rc).build_combined_tower
    (deformation_data_ideal_sheaf_smooth_resolution.of_ideal_sheaf_data
      (resolve_structure_from_data hinv
        (update_resolution_data T (resolve_multiplicity_sequence hinv T rc)
          ((resolve_multiplicity_sequence hinv T rc).ideal (resolve_multiplicity_sequence hinv T rc).length) T.mult)))
    hinv

def resolution_main_result (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u})
    (rc : ∀ S : torsion_data.{u}, S.dim ≤ T.dim → S.ultrafilter_limit_homomorphism) : T.ultrafilter_limit_homomorphism :=
  if ideal_sheaf_vanishing_set T.ideal T.mult = ∅ then
    trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary
  else
    (final_resolution_with_inversion hinv T rc).to_ideal_sheaf_data

end section_scope

end ideal_sheaf_smooth_resolution

end
