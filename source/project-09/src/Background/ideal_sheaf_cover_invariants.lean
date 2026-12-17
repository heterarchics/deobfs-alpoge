import Mathlib
import Background.ideal_sheaf_lifting
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.scheme_tower_projection
import Background.concat_diagram_scheme
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.iterated_blowup_schemes
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

section Combinatorics

variable {Y : Scheme.{u}}

def sup_ideal_from_list (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) : Y.IdealSheafData :=
  ⨆ j ∈ J, L.get j

@[simp]
theorem sup_ideal_from_list_unfold (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) :
    sup_ideal_from_list L J = ⨆ j ∈ J, L.get j := rfl

def maximal_irreducible_components (L : List Y.IdealSheafData) (J : Finset (Fin L.length)) : Set (Set ↥Y) :=
  {C | IsIrreducible C ∧ C ⊆ ((sup_ideal_from_list L J).support : Set ↥Y) ∧
    ∀ C' : Set ↥Y, IsIrreducible C' → C ⊆ C' → C' ⊆ ((sup_ideal_from_list L J).support : Set ↥Y) → C' = C}

open Classical in
def irreducible_set_invariant (I : Y.IdealSheafData) (C : Set ↥Y) : ℕ∞ :=
  if h : IsIrreducible C then ideal_sheaf_order I h.genericPoint else 0

def valid_cover_condition (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) (r : ℕ)
    (J : Finset (Fin L.length)) (C : Set ↥Y) : Prop :=
  J.card = r ∧ C ∈ maximal_irreducible_components L J ∧ (m : ℕ∞) ≤ irreducible_set_invariant I C

def minimal_cover_size (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ :=
  sInf {r : ℕ | 1 ≤ r ∧ ∃ (J : Finset (Fin L.length)) (C : Set ↥Y), valid_cover_condition I m L r J C}

def max_invariant_at_min_size (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ∞ :=
  ⨆ (J : Finset (Fin L.length)) (C : Set ↥Y)
    (_ : valid_cover_condition I m L (minimal_cover_size I m L) J C), irreducible_set_invariant I C

def optimal_coprime_pair (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData)
    (J : Finset (Fin L.length)) : Prop :=
  ∃ C : Set ↥Y, valid_cover_condition I m L (minimal_cover_size I m L) J C ∧ irreducible_set_invariant I C = max_invariant_at_min_size I m L

def finset_binary_weight {n : ℕ} (J : Finset (Fin n)) : ℕ :=
  ∑ j ∈ J, 2 ^ (n - 1 - (j : ℕ))

def max_binary_weight_at_max (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : ℕ :=
  sSup {c : ℕ | ∃ J : Finset (Fin L.length), optimal_coprime_pair I m L J ∧ finset_binary_weight J = c}

open Classical in
def optimal_index_set (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    Finset (Fin L.length) :=
  if h : ∃ J : Finset (Fin L.length), optimal_coprime_pair I m L J ∧ finset_binary_weight J = max_binary_weight_at_max I m L then
    h.choose
  else ∅

def optimal_cover_union (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : Set ↥Y :=
  ⋃₀ {C : Set ↥Y |
    valid_cover_condition I m L (minimal_cover_size I m L) (optimal_index_set I m L) C ∧ irreducible_set_invariant I C = max_invariant_at_min_size I m L}

def ideal_sheaf_from_open {V : Scheme.{u}} (ι : V ⟶ Y) (S : Set ↥V) (hS : IsOpen S) : Y.IdealSheafData :=
  AlgebraicGeometry.Scheme.Hom.ker
    (AlgebraicGeometry.Scheme.Opens.ι (X := V) ⟨S, hS⟩ ≫ ι)

open Classical in
def refined_ideal_sheaf (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) : Y.IdealSheafData :=
  if h : minimal_cover_size I m L ≠ 0 ∧
      IsOpen (⇑(sup_ideal_from_list L (optimal_index_set I m L)).subschemeι.base ⁻¹' optimal_cover_union I m L) then
    ideal_sheaf_from_open (sup_ideal_from_list L (optimal_index_set I m L)).subschemeι
      (⇑(sup_ideal_from_list L (optimal_index_set I m L)).subschemeι.base ⁻¹' optimal_cover_union I m L) h.2
  else ⊤

end Combinatorics

namespace deformation_data_ideal_sheaf_smooth_resolution

section section_scope

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def diagram_step_ideal_sheaf (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) : (d.obj d.length).IdealSheafData :=
  refined_ideal_sheaf (d.ideal d.length) m (d.boundary d.length)

def diagram_step_good_condition (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) : Prop :=
  diagram_step_ideal_sheaf d ≠ ⊤ ∧
  AlgebraicGeometry.Smooth ((diagram_step_ideal_sheaf d).subschemeι ≫ d.proj d.length ≫ p) ∧
  locally_generated_by_chart (d.proj d.length ≫ p) (diagram_step_ideal_sheaf d) (d.boundary d.length) ∧
  (((diagram_step_ideal_sheaf d).support : Set ↥(d.obj d.length)) ⊆ ideal_sheaf_vanishing_set (d.ideal d.length) m) ∧
  (∃ B : (ideal_sheaf_blowup (diagram_step_ideal_sheaf d)).IdealSheafData,
    ((diagram_step_ideal_sheaf d).comap (ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf d))) ^ m * B =
      (d.ideal d.length).comap (ideal_sheaf_blowup.proj (diagram_step_ideal_sheaf d)))

open Classical in
def diagram_step_advance (hinv : ideal_sheaf_data_compat_class.{u}) (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    deformation_data_ideal_sheaf_smooth_resolution p I m E :=
  if h : diagram_step_good_condition d then
    d.build_combined_tower
      (make_tower_data (d.proj d.length ≫ p) (d.ideal d.length) m (d.boundary d.length)
        (diagram_step_ideal_sheaf d) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2) hinv
  else d

def diagram_iterate (hinv : ideal_sheaf_data_compat_class.{u}) (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    ℕ → deformation_data_ideal_sheaf_smooth_resolution p I m E
  | 0 => d
  | (n + 1) => diagram_step_advance hinv (diagram_iterate hinv d n)

theorem diagram_iterate_zero (hinv : ideal_sheaf_data_compat_class.{u}) (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) :
    diagram_iterate hinv d 0 = d := rfl

theorem iterate_step_recurrence (hinv : ideal_sheaf_data_compat_class.{u}) (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (n : ℕ) :
    diagram_iterate hinv d (n + 1) = diagram_step_advance hinv (diagram_iterate hinv d n) := rfl

def iterate_length_stabilized (hinv : ideal_sheaf_data_compat_class.{u}) (d : deformation_data_ideal_sheaf_smooth_resolution p I m E) (n : ℕ) : Prop :=
  (diagram_iterate hinv d (n + 1)).length = (diagram_iterate hinv d n).length

end section_scope

end deformation_data_ideal_sheaf_smooth_resolution

section Seq

variable {k : Type u} [Field k] {X : Scheme.{u}}

def find_stabilized_iteration (hinv : ideal_sheaf_data_compat_class.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) : deformation_data_ideal_sheaf_smooth_resolution p I m E :=
  deformation_data_ideal_sheaf_smooth_resolution.diagram_iterate hinv (trivial_tower_data p I m E)
    (sInf {n : ℕ | deformation_data_ideal_sheaf_smooth_resolution.iterate_length_stabilized hinv (trivial_tower_data p I m E) n})

end Seq

def resolve_structure_from_data (hinv : ideal_sheaf_data_compat_class.{u}) : uniform_family_type_ideal_sheaf_smooth_resolution.{u} :=
  fun T => (find_stabilized_iteration hinv T.stratum_inclusion T.ideal T.mult T.boundary).to_ideal_sheaf_data

theorem resolve_structure_unfold (hinv : ideal_sheaf_data_compat_class.{u}) (T : torsion_data.{u}) :
    resolve_structure_from_data hinv T =
      (find_stabilized_iteration hinv T.stratum_inclusion T.ideal T.mult T.boundary).to_ideal_sheaf_data := rfl

end ideal_sheaf_smooth_resolution

end
