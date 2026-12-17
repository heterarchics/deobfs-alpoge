import Mathlib
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

structure single_step_resolution_data {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) : Type (u + 1) where
  center : X.IdealSheafData
  boundary_chart_smooth_morphism : AlgebraicGeometry.Smooth (center.subschemeι ≫ p)
  boundary_chart_satisfies_condition : locally_generated_by_chart p center E
  ideal_sheaf_le_2 : ideal_sheaf_le I center
  obj : Scheme.{u}
  map : obj ⟶ X
  blowup_map : normalized_blowup map center
  ideal_sheaf_data_4 : obj.IdealSheafData
  comap_factor_eq : ideal_sheaf_data_comap map center * ideal_sheaf_data_4 = I.comap map

namespace single_step_resolution_data

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

def stratum_inclusion (s : single_step_resolution_data p I E) : s.obj ⟶ Spec (CommRingCat.of k) := s.map ≫ p

theorem single_step_composite_map_eq (s : single_step_resolution_data p I E) : s.stratum_inclusion = s.map ≫ p := rfl

def next_ideal_sheaf_data (s : single_step_resolution_data p I E) : s.obj.IdealSheafData :=
  ideal_sheaf_data_comap s.map s.center

theorem next_ideal_eq_comap (s : single_step_resolution_data p I E) : s.next_ideal_sheaf_data = s.center.comap s.map := rfl

def boundary_data (s : single_step_resolution_data p I E) : List s.obj.IdealSheafData :=
  E.map (ideal_sheaf_data_ker_of_morphism s.map s.center) ++ [s.next_ideal_sheaf_data]

theorem single_step_boundary_list_eq (s : single_step_resolution_data p I E) :
    s.boundary_data = E.map (ideal_sheaf_data_ker_of_morphism s.map s.center) ++ [s.next_ideal_sheaf_data] := rfl

theorem single_step_ideal_factorization (s : single_step_resolution_data p I E) :
    ideal_sheaf_data_pullback_eq_ideal_sheaf_smooth_resolution s.map s.center I s.ideal_sheaf_data_4 := s.comap_factor_eq

end single_step_resolution_data

structure tower_resolution_data {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData)
    (E : List X.IdealSheafData) extends blowup_sequence X where
  ideal : ∀ i : ℕ, (toblowup_sequence.blowup_sequence_term i).IdealSheafData
  boundary : ∀ i : ℕ, List (toblowup_sequence.blowup_sequence_term i).IdealSheafData
  derivation_closed_ideal_is_zero : ideal 0 = I.comap (toblowup_sequence.stratum_inclusion 0)
  boundary_zero : boundary 0 = E.map (fun D => D.comap (toblowup_sequence.stratum_inclusion 0))
  boundary_chart_smooth_morphism : ∀ i, i < toblowup_sequence.length →
    AlgebraicGeometry.Smooth
      ((toblowup_sequence.center i).subschemeι ≫ toblowup_sequence.stratum_inclusion i ≫ p)
  boundary_chart_satisfies_condition : ∀ i, i < toblowup_sequence.length →
    locally_generated_by_chart (toblowup_sequence.stratum_inclusion i ≫ p) (toblowup_sequence.center i) (boundary i)
  ideal_sheaf_le_2 : ∀ i, i < toblowup_sequence.length →
    ideal_sheaf_le (ideal i) (toblowup_sequence.center i)
  tower_index_bound : ∀ i, i < toblowup_sequence.length →
    ideal_sheaf_data_comap (toblowup_sequence.blowup_sequence_step i) (toblowup_sequence.center i) * ideal (i + 1) =
      (ideal i).comap (toblowup_sequence.blowup_sequence_step i)
  h_tower : ∀ i, i < toblowup_sequence.length →
    boundary (i + 1) =
      (boundary i).map (ideal_sheaf_data_ker_of_morphism (toblowup_sequence.blowup_sequence_step i) (toblowup_sequence.center i)) ++
        [ideal_sheaf_data_comap (toblowup_sequence.blowup_sequence_step i) (toblowup_sequence.center i)]

namespace tower_resolution_data

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {E : List X.IdealSheafData}

def tower_step_composite_map_to_base (s : tower_resolution_data p I E) (i : ℕ) :
    s.toblowup_sequence.blowup_sequence_term i ⟶ Spec (CommRingCat.of k) :=
  s.toblowup_sequence.stratum_inclusion i ≫ p

theorem tower_map_eq_composition (s : tower_resolution_data p I E) (i : ℕ) :
    s.tower_step_composite_map_to_base i = s.toblowup_sequence.stratum_inclusion i ≫ p := rfl

theorem smooth_composite_at_index (s : tower_resolution_data p I E) (i : ℕ) (h : i < s.toblowup_sequence.length) :
    AlgebraicGeometry.Smooth ((s.toblowup_sequence.center i).subschemeι ≫ s.tower_step_composite_map_to_base i) :=
  s.boundary_chart_smooth_morphism i h

theorem boundary_condition_holds (s : tower_resolution_data p I E) (i : ℕ) (h : i < s.toblowup_sequence.length) :
    locally_generated_by_chart (s.tower_step_composite_map_to_base i) (s.toblowup_sequence.center i) (s.boundary i) :=
  s.boundary_chart_satisfies_condition i h

def next_ideal_sheaf_data (s : tower_resolution_data p I E) (i : ℕ) : (s.toblowup_sequence.blowup_sequence_term (i + 1)).IdealSheafData :=
  ideal_sheaf_data_comap (s.toblowup_sequence.blowup_sequence_step i) (s.toblowup_sequence.center i)

theorem next_ideal_eq_comap (s : tower_resolution_data p I E) (i : ℕ) :
    s.next_ideal_sheaf_data i = (s.toblowup_sequence.center i).comap (s.toblowup_sequence.blowup_sequence_step i) := rfl

theorem ideal_relation_between_stages (s : tower_resolution_data p I E) (i : ℕ)
    (h : i < s.toblowup_sequence.length) :
    ideal_sheaf_data_pullback_eq_ideal_sheaf_smooth_resolution (s.toblowup_sequence.blowup_sequence_step i) (s.toblowup_sequence.center i)
      (s.ideal i) (s.ideal (i + 1)) :=
  s.tower_index_bound i h

theorem tower_exceptional_list_recurrence (s : tower_resolution_data p I E) (i : ℕ) (h : i < s.toblowup_sequence.length) :
    s.boundary (i + 1) =
      (s.boundary i).map
          (ideal_sheaf_data_ker_of_morphism (s.toblowup_sequence.blowup_sequence_step i) (s.toblowup_sequence.center i)) ++
        [s.next_ideal_sheaf_data i] :=
  s.h_tower i h

def terminal_ideal (s : tower_resolution_data p I E) :
    (s.toblowup_sequence.blowup_sequence_term s.toblowup_sequence.length).IdealSheafData :=
  s.ideal s.toblowup_sequence.length

theorem terminal_ideal_unfold (s : tower_resolution_data p I E) :
    s.terminal_ideal = s.ideal s.toblowup_sequence.length := rfl

def terminal_boundary (s : tower_resolution_data p I E) :
    List (s.toblowup_sequence.blowup_sequence_term s.toblowup_sequence.length).IdealSheafData :=
  s.boundary s.toblowup_sequence.length

theorem terminal_boundary_unfold (s : tower_resolution_data p I E) :
    s.terminal_boundary = s.boundary s.toblowup_sequence.length := rfl

def terminal_ideal_is_top (s : tower_resolution_data p I E) : Prop := s.terminal_ideal = ⊤

theorem terminal_ideal_is_top_iff (s : tower_resolution_data p I E) : s.terminal_ideal_is_top ↔ s.terminal_ideal = ⊤ := Iff.rfl

end tower_resolution_data

end ideal_sheaf_smooth_resolution
