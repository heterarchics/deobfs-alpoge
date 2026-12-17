import Mathlib
import Background.cosimplicial_transitions
import Background.ideal_sheaf_comap_support
import Background.ideal_sheaf_localization_4
import Background.stalk_ideal_germ
import Background.single_step_resolution
import Background.normalized_blowup_sequence

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

def withbot_enat_to_nat_succ : WithBot ℕ∞ → ℕ
  | ⊥ => 0
  | (n : ℕ∞) => n.toNat + 1

theorem withbot_enat_to_nat_bot_eq_zero : withbot_enat_to_nat_succ ⊥ = 0 := rfl

theorem withbot_enat_to_nat_coe_eq (n : ℕ∞) : withbot_enat_to_nat_succ (n : WithBot ℕ∞) = n.toNat + 1 := rfl

def scheme_dim (X : Scheme.{u}) : ℕ := withbot_enat_to_nat_succ (topologicalKrullDim ↥X)

theorem scheme_dim_unfold (X : Scheme.{u}) : scheme_dim X = withbot_enat_to_nat_succ (topologicalKrullDim ↥X) := rfl

theorem scheme_dim_monotone (X Y : Scheme.{u})
    (h : topologicalKrullDim ↥X ≤ topologicalKrullDim ↥Y)
    (hY : topologicalKrullDim ↥Y < ⊤) :
    scheme_dim X ≤ scheme_dim Y := by
  rcases eq_or_ne (topologicalKrullDim ↥X) ⊥ with hX | hX
  · simp [scheme_dim_unfold, hX, withbot_enat_to_nat_bot_eq_zero]
  · obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hX
    have h_second_7 : topologicalKrullDim ↥Y ≠ ⊥ := by
      intro corollary_Q
      rw [corollary_Q, le_bot_iff] at h
      exact hX h
    obtain ⟨b, hb⟩ := WithBot.ne_bot_iff_exists.mp h_second_7
    have hab : a ≤ b := by
      rw [← ha, ← hb] at h
      exact_mod_cast h
    have top_le_span_2 : b ≠ ⊤ := by
      intro hbt
      rw [← hb, hbt] at hY
      exact lt_irrefl _ hY
    have a_ne_top : a ≠ ⊤ := by
      intro hat
      rw [hat, top_le_iff] at hab
      exact top_le_span_2 hab
    have hle : a.toNat ≤ b.toNat := by
      lift a to ℕ using a_ne_top
      lift b to ℕ using top_le_span_2
      simpa using hab
    rw [scheme_dim_unfold X, scheme_dim_unfold Y, ← ha, ← hb, withbot_enat_to_nat_coe_eq, withbot_enat_to_nat_coe_eq]
    omega

structure torsion_data : Type (u + 1) where
  base : Type u
  [instField : Field base]
  scheme : Scheme.{u}
  stratum_inclusion : scheme ⟶ Spec (CommRingCat.of base)
  ideal : scheme.IdealSheafData
  mult : ℕ
  boundary : List scheme.IdealSheafData

attribute [instance] torsion_data.instField

theorem torsion_data.eq_iff_tendsto_zero {k : Type u} [inst_field : Field k] (X : Scheme.{u}) (m : ℕ)
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData}
    {E E' : List X.IdealSheafData} (hp : p = p') (hI : I = I') (hE : E = E') :
    @torsion_data.mk k inst_field X p I m E = @torsion_data.mk k inst_field X p' I' m E' := by
  subst hp
  subst hI
  subst hE
  rfl

abbrev torsion_data.dim (T : torsion_data.{u}) : ℕ := scheme_dim T.scheme

theorem torsion_data.dim_eq_under_morphism (T : torsion_data.{u}) : T.dim = scheme_dim T.scheme := rfl

structure torsion_data.good_hypotheses (T : torsion_data.{u}) : Prop where
  charZero : CharZero T.base
  locally_finite_type_13 : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion
  generic_preservation_2 : gen_generic_preservation T.ideal
  one_le_mult : 1 ≤ T.mult
  quasi_compact_hyp : AlgebraicGeometry.QuasiCompact T.stratum_inclusion
  smooth : AlgebraicGeometry.Smooth T.stratum_inclusion
  tale_covering_3 : tale_covering_condition T.stratum_inclusion T.boundary

theorem torsion_data.good_hypotheses.charZero_2 {T : torsion_data.{u}} (h : T.good_hypotheses) :
    CharZero T.base := h.charZero

theorem torsion_data.good_hypotheses.smooth_2 {T : torsion_data.{u}} (h : T.good_hypotheses) :
    AlgebraicGeometry.Smooth T.stratum_inclusion := h.smooth

theorem torsion_data.good_hypotheses.locally_of_finite_type {T : torsion_data.{u}} (h : T.good_hypotheses) :
    AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion := h.locally_finite_type_13

theorem torsion_data.good_hypotheses.quasi_compact {T : torsion_data.{u}} (h : T.good_hypotheses) :
    AlgebraicGeometry.QuasiCompact T.stratum_inclusion := h.quasi_compact_hyp

theorem torsion_data.good_hypotheses.ideal_property_2 {T : torsion_data.{u}} (h : T.good_hypotheses) :
    gen_generic_preservation T.ideal := h.generic_preservation_2

theorem torsion_data.good_hypotheses.boundary_condition_from_structure {T : torsion_data.{u}} (h : T.good_hypotheses) :
    tale_covering_condition T.stratum_inclusion T.boundary := h.tale_covering_3

theorem torsion_data.good_hypotheses.multiplicity_at_least_one_ideal_sheaf_smooth_resolution {T : torsion_data.{u}} (h : T.good_hypotheses) :
    1 ≤ T.mult := h.one_le_mult

structure tower_with_ideal_data {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) extends blowup_sequence X where
  ideal : ∀ i : ℕ, (toblowup_sequence.blowup_sequence_term i).IdealSheafData
  boundary : ∀ i : ℕ, List (toblowup_sequence.blowup_sequence_term i).IdealSheafData
  derivation_closed_ideal_is_zero : ideal 0 = I.comap toblowup_sequence.isoZero.hom
  boundary_zero : boundary 0 = E.map (fun D => D.comap toblowup_sequence.isoZero.hom)
  boundary_chart_smooth_morphism : ∀ i, i < toblowup_sequence.length →
    AlgebraicGeometry.Smooth
      ((toblowup_sequence.center i).subschemeι ≫ toblowup_sequence.stratum_inclusion i ≫ p)
  boundary_chart_satisfies_condition : ∀ i, i < toblowup_sequence.length →
    locally_generated_by_chart (toblowup_sequence.stratum_inclusion i ≫ p) (toblowup_sequence.center i) (boundary i)
  h_tower_cond : ∀ i, i < toblowup_sequence.length →
    ((toblowup_sequence.center i).support : Set ↥(toblowup_sequence.blowup_sequence_term i)) ⊆ ideal_sheaf_vanishing_set (ideal i) m
  tower_index_bound : ∀ i, i < toblowup_sequence.length →
    ideal_sheaf_data_comap (toblowup_sequence.blowup_sequence_step i) (toblowup_sequence.center i) ^ m * ideal (i + 1) =
      (ideal i).comap (toblowup_sequence.blowup_sequence_step i)
  h_tower : ∀ i, i < toblowup_sequence.length →
    boundary (i + 1) =
      (boundary i).map (ideal_sheaf_data_ker_of_morphism (toblowup_sequence.blowup_sequence_step i) (toblowup_sequence.center i)) ++
        [ideal_sheaf_data_comap (toblowup_sequence.blowup_sequence_step i) (toblowup_sequence.center i)]

namespace tower_with_ideal_data

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def composed_projection (s : tower_with_ideal_data p I m E) (i : ℕ) :
    s.toblowup_sequence.blowup_sequence_term i ⟶ Spec (CommRingCat.of k) :=
  s.toblowup_sequence.stratum_inclusion i ≫ p

theorem composed_projection_unfold (s : tower_with_ideal_data p I m E) (i : ℕ) :
    s.composed_projection i = s.toblowup_sequence.stratum_inclusion i ≫ p := rfl

def next_ideal_sheaf_data (s : tower_with_ideal_data p I m E) (i : ℕ) :
    (s.toblowup_sequence.blowup_sequence_term (i + 1)).IdealSheafData :=
  ideal_sheaf_data_comap (s.toblowup_sequence.blowup_sequence_step i) (s.toblowup_sequence.center i)

theorem next_ideal_eq_comap (s : tower_with_ideal_data p I m E) (i : ℕ) :
    s.next_ideal_sheaf_data i = (s.toblowup_sequence.center i).comap (s.toblowup_sequence.blowup_sequence_step i) := rfl

def terminal_ideal (s : tower_with_ideal_data p I m E) :
    (s.toblowup_sequence.blowup_sequence_term s.toblowup_sequence.length).IdealSheafData :=
  s.ideal s.toblowup_sequence.length

theorem terminal_ideal_unfold (s : tower_with_ideal_data p I m E) :
    s.terminal_ideal = s.ideal s.toblowup_sequence.length := rfl

def terminal_boundary (s : tower_with_ideal_data p I m E) :
    List (s.toblowup_sequence.blowup_sequence_term s.toblowup_sequence.length).IdealSheafData :=
  s.boundary s.toblowup_sequence.length

theorem terminal_boundary_unfold (s : tower_with_ideal_data p I m E) :
    s.terminal_boundary = s.boundary s.toblowup_sequence.length := rfl

def terminal_ideal_is_top (s : tower_with_ideal_data p I m E) : Prop :=
  ideal_sheaf_vanishing_set s.terminal_ideal m = ∅

theorem terminal_ideal_is_top_iff (s : tower_with_ideal_data p I m E) :
    s.terminal_ideal_is_top ↔ ideal_sheaf_vanishing_set s.terminal_ideal m = ∅ := Iff.rfl

end tower_with_ideal_data

def trivial_tower (X : Scheme.{u}) : blowup_sequence X where
  length := 0
  is_scalar_tower_map := (CategoryTheory.Functor.const ℕᵒᵖ).obj X
  isoZero := Iso.refl X
  center := fun _ => ⊥
  blowup_map := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem trivial_tower_length_zero_ideal_sheaf_smooth_resolution_3 (X : Scheme.{u}) : (trivial_tower X).length = 0 := rfl

def trivial_tower_with_data {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) : tower_with_ideal_data p I m E where
  toblowup_sequence := trivial_tower X
  ideal := fun _ => I.comap (trivial_tower X).isoZero.hom
  boundary := fun _ => E.map (fun D => D.comap (trivial_tower X).isoZero.hom)
  derivation_closed_ideal_is_zero := rfl
  boundary_zero := rfl
  boundary_chart_smooth_morphism := fun i hi => absurd hi (Nat.not_lt_zero i)
  boundary_chart_satisfies_condition := fun i hi => absurd hi (Nat.not_lt_zero i)
  h_tower_cond := fun i hi => absurd hi (Nat.not_lt_zero i)
  tower_index_bound := fun i hi => absurd hi (Nat.not_lt_zero i)
  h_tower := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem empty_chain_length_zero {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (trivial_tower_with_data p I m E).toblowup_sequence.length = 0 := rfl

abbrev torsion_data.ultrafilter_limit_homomorphism (T : torsion_data.{u}) : Type (u + 1) :=
  tower_with_ideal_data T.stratum_inclusion T.ideal T.mult T.boundary

def uniform_family_type_ideal_sheaf_smooth_resolution : Type (u + 1) := ∀ T : torsion_data.{u}, T.ultrafilter_limit_homomorphism

theorem uniform_family_type_ideal_sheaf_smooth_resolution.uniform_family_heq (L : uniform_family_type_ideal_sheaf_smooth_resolution.{u})
    {T T' : torsion_data.{u}} (h : T = T') :
    HEq (L T).toblowup_sequence (L T').toblowup_sequence := by
  subst h; rfl

def canonical_uniform_family : uniform_family_type_ideal_sheaf_smooth_resolution.{u} :=
  fun (T : torsion_data.{u}) => trivial_tower_with_data T.stratum_inclusion T.ideal T.mult T.boundary

structure pair_of_uniform_families : Type (u + 1) where
  borel_condition : uniform_family_type_ideal_sheaf_smooth_resolution.{u}
  h_uniform_family : uniform_family_type_ideal_sheaf_smooth_resolution.{u}

def diagonal_pair : pair_of_uniform_families.{u} where
  borel_condition := canonical_uniform_family
  h_uniform_family := canonical_uniform_family

section section_name_81

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def maximality_condition_ideal_sheaf_smooth_resolution (s : tower_with_ideal_data p I m E) : Prop :=
  ∀ i, i < s.toblowup_sequence.length → ∀ J : (s.toblowup_sequence.blowup_sequence_term i).IdealSheafData,
    ((s.toblowup_sequence.center i).support : Set ↥(s.toblowup_sequence.blowup_sequence_term i)) ⊆
        (J.support : Set ↥(s.toblowup_sequence.blowup_sequence_term i)) →
      J ≤ s.toblowup_sequence.center i

theorem ideal_zero_comap (s : tower_with_ideal_data p I m E) :
    s.ideal 0 = I.comap (s.toblowup_sequence.stratum_inclusion 0) := by
  rw [s.derivation_closed_ideal_is_zero, s.toblowup_sequence.tower_iso_zero_at_zero]

theorem boundary_zero_comap_ideal_sheaf_smooth_resolution_3 (s : tower_with_ideal_data p I m E) :
    s.boundary 0 = E.map (fun D => D.comap (s.toblowup_sequence.stratum_inclusion 0)) := by
  rw [s.boundary_zero, s.toblowup_sequence.tower_iso_zero_at_zero]

theorem ideal_succ_recurrence (s : tower_with_ideal_data p I 1 E) (i : ℕ)
    (h : i < s.toblowup_sequence.length) :
    ideal_sheaf_data_comap (s.toblowup_sequence.blowup_sequence_step i) (s.toblowup_sequence.center i) * s.ideal (i + 1) =
      (s.ideal i).comap (s.toblowup_sequence.blowup_sequence_step i) := by
  have hs := s.tower_index_bound i h
  rwa [pow_one] at hs

theorem ideal_is_maximal_ideal_sheaf_smooth_resolution (s : tower_with_ideal_data p I 1 E)
    (hmax : maximality_condition_ideal_sheaf_smooth_resolution s) (i : ℕ) (h : i < s.toblowup_sequence.length) :
    ideal_sheaf_le (s.ideal i) (s.toblowup_sequence.center i) := by
  rw [ideal_sheaf_le_iff]
  refine hmax i h (s.ideal i) ?_
  intro x hx
  have hx' := s.h_tower_cond i h hx
  rw [ideal_sheaf_vanishing_one_iff_support] at hx'
  exact hx'

def tower_with_ideal_data.to_ideal_sheaf_data (s : tower_with_ideal_data p I 1 E) (hmax : maximality_condition_ideal_sheaf_smooth_resolution s) :
    tower_resolution_data p I E where
  toblowup_sequence := s.toblowup_sequence
  ideal := s.ideal
  boundary := s.boundary
  derivation_closed_ideal_is_zero := ideal_zero_comap s
  boundary_zero := boundary_zero_comap_ideal_sheaf_smooth_resolution_3 s
  boundary_chart_smooth_morphism := s.boundary_chart_smooth_morphism
  boundary_chart_satisfies_condition := s.boundary_chart_satisfies_condition
  ideal_sheaf_le_2 := fun i h => ideal_is_maximal_ideal_sheaf_smooth_resolution s hmax i h
  tower_index_bound := fun i h => ideal_succ_recurrence s i h
  h_tower := s.h_tower

@[simp]
theorem tower_with_ideal_data.lift_preserves_chain (s : tower_with_ideal_data p I 1 E)
    (hmax : maximality_condition_ideal_sheaf_smooth_resolution s) :
    (s.to_ideal_sheaf_data hmax).toblowup_sequence = s.toblowup_sequence := rfl

@[simp]
theorem tower_with_ideal_data.lift_preserves_field (s : tower_with_ideal_data p I 1 E)
    (hmax : maximality_condition_ideal_sheaf_smooth_resolution s) :
    (s.to_ideal_sheaf_data hmax).terminal_ideal = s.terminal_ideal := rfl

end section_name_81

end ideal_sheaf_smooth_resolution
