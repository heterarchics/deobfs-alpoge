import Mathlib
import Background.noetherian_preservation
import Background.cosimplicial_transitions
import Background.stalk_ideal_germ
import Background.ideal_sheaf_comap_stalk
import Background.ideal_sheaf_power_iteration
import Background.closed_immersion_pullback
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace tower_with_ideal_data

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

theorem tower_iso_zero_at_zero (s : tower_with_ideal_data p I m E) :
    s.toblowup_sequence.stratum_inclusion 0 = s.toblowup_sequence.isoZero.hom := by
  have h0 : s.toblowup_sequence.val_tendsto_inf (le_refl 0) = 𝟙 (s.toblowup_sequence.blowup_sequence_term 0) := by
    rw [blowup_sequence.cosimplicial_object_transition_compat]
    have fiber_product_construction : (CategoryTheory.homOfLE (le_refl (0 : ℕ))).op = 𝟙 (Opposite.op (0 : ℕ)) := rfl
    rw [fiber_product_construction, CategoryTheory.Functor.map_id]
  rw [blowup_sequence.cosimplicial_object_zeroth_map_formula, h0, Category.id_comp]

theorem tower_succ_base_compatibility (s : tower_with_ideal_data p I m E) (i : ℕ)
    (x : ↥(s.toblowup_sequence.blowup_sequence_term (i + 1))) :
    (s.toblowup_sequence.stratum_inclusion (i + 1)).base x =
      (s.toblowup_sequence.stratum_inclusion i).base ((s.toblowup_sequence.blowup_sequence_step i).base x) := by
  have h : s.toblowup_sequence.blowup_sequence_step i ≫ s.toblowup_sequence.stratum_inclusion i =
      s.toblowup_sequence.stratum_inclusion (i + 1) := by
    rw [s.toblowup_sequence.cosimplicial_object_succ_transition i]
    exact s.toblowup_sequence.stratum_inclusion_compat (Nat.le_succ i)
  rw [← h]
  rfl

theorem tower_le_base_compatibility (s : tower_with_ideal_data p I m E) {j i : ℕ} (hj : j ≤ i)
    (x : ↥(s.toblowup_sequence.blowup_sequence_term (i + 1))) :
    (s.toblowup_sequence.val_tendsto_inf (hj.trans (Nat.le_succ i))).base x =
      (s.toblowup_sequence.val_tendsto_inf hj).base ((s.toblowup_sequence.blowup_sequence_step i).base x) := by
  have h : s.toblowup_sequence.blowup_sequence_step i ≫ s.toblowup_sequence.val_tendsto_inf hj =
      s.toblowup_sequence.val_tendsto_inf (hj.trans (Nat.le_succ i)) := by
    rw [s.toblowup_sequence.cosimplicial_object_succ_transition i]
    exact s.toblowup_sequence.cosimplicial_object_transition_compose hj (Nat.le_succ i)
  rw [← h]
  rfl

theorem boundary_length_formula (s : tower_with_ideal_data p I m E) (i : ℕ) (hi : i ≤ s.toblowup_sequence.length) :
    (s.boundary i).length = E.length + i := by
  revert hi
  induction i with
  | zero =>
    intro _
    simp [s.boundary_zero]
  | succ n ih =>
    intro hi
    have hn : n < s.toblowup_sequence.length := Nat.lt_of_succ_le hi
    have h1 : (s.boundary (n + 1)).length = (s.boundary n).length + 1 := by
      rw [s.h_tower n hn]
      simp
    have h2 : (s.boundary n).length = E.length + n := ih (le_of_lt hn)
    omega

theorem tower_ideal_comap_le_next (s : tower_with_ideal_data p I m E) (i : ℕ)
    (hi : i < s.toblowup_sequence.length) :
    (s.ideal i).comap (s.toblowup_sequence.blowup_sequence_step i) ≤ s.ideal (i + 1) := by
  rw [← s.tower_index_bound i hi]
  exact fun U => Ideal.mul_le_right

theorem tower_ideal_support_preimage (s : tower_with_ideal_data p I m E) (i : ℕ)
    (hi : i < s.toblowup_sequence.length) :
    (((s.ideal (i + 1)).support : Set ↥(s.toblowup_sequence.blowup_sequence_term (i + 1)))) ⊆
      ⇑(s.toblowup_sequence.blowup_sequence_step i).base ⁻¹'
        (((s.ideal i).support : Set ↥(s.toblowup_sequence.blowup_sequence_term i))) := by
  refine subset_trans (SetLike.coe_subset_coe.mpr
    (Scheme.IdealSheafData.support_antitone (s.tower_ideal_comap_le_next i hi))) ?_
  exact (Scheme.IdealSheafData.support_comap _ _).le

theorem tower_ideal_support_maps_to_I (s : tower_with_ideal_data p I m E) (i : ℕ)
    (hi : i ≤ s.toblowup_sequence.length) :
    (((s.ideal i).support : Set ↥(s.toblowup_sequence.blowup_sequence_term i))) ⊆
      ⇑(s.toblowup_sequence.stratum_inclusion i).base ⁻¹' ((I.support : Set ↥X)) := by
  revert hi
  induction i with
  | zero =>
    intro _
    rw [s.derivation_closed_ideal_is_zero, s.tower_iso_zero_at_zero]
    exact (Scheme.IdealSheafData.support_comap _ _).le
  | succ n ih =>
    intro hi x hx
    have hn : n < s.toblowup_sequence.length := Nat.lt_of_succ_le hi
    have h1 : (s.toblowup_sequence.blowup_sequence_step n).base x ∈
        ((s.ideal n).support : Set ↥(s.toblowup_sequence.blowup_sequence_term n)) :=
      s.tower_ideal_support_preimage n hn hx
    have h2 : (s.toblowup_sequence.stratum_inclusion n).base ((s.toblowup_sequence.blowup_sequence_step n).base x) ∈
        (I.support : Set ↥X) := ih (le_of_lt hn) h1
    show (s.toblowup_sequence.stratum_inclusion (n + 1)).base x ∈ (I.support : Set ↥X)
    rw [s.tower_succ_base_compatibility n x]
    exact h2

theorem tower_center_support_subset_preimage (s : tower_with_ideal_data p I m E) (hm : 1 ≤ m) (i : ℕ)
    (hi : i < s.toblowup_sequence.length) :
    (((s.toblowup_sequence.center i).support : Set ↥(s.toblowup_sequence.blowup_sequence_term i))) ⊆
      ⇑(s.toblowup_sequence.stratum_inclusion i).base ⁻¹' ((I.support : Set ↥X)) := by
  intro x hx
  have h1 : x ∈ ideal_sheaf_vanishing_set (s.ideal i) m := s.h_tower_cond i hi hx
  have h2 : x ∈ ideal_sheaf_vanishing_set (s.ideal i) 1 :=
    ideal_sheaf_vanishing_antitone (s.ideal i) hm h1
  have h3 : x ∈ ((s.ideal i).support : Set ↥(s.toblowup_sequence.blowup_sequence_term i)) :=
    (ideal_sheaf_vanishing_one_iff_support (s.ideal i) x).mp h2
  exact s.tower_ideal_support_maps_to_I i (le_of_lt hi) h3

theorem tower_satisfies_condition_blowup_tower_ideal_boundary (s : tower_with_ideal_data p I m E) (hm : 1 ≤ m) :
    s.toblowup_sequence.strata_in_set ((I.support : Set ↥X)) := by
  intro i hi
  exact s.tower_center_support_subset_preimage hm i hi

end tower_with_ideal_data

theorem torsion_data.good_hypotheses.noetherian_scheme_from_condition {T : torsion_data.{u}} (hV : T.good_hypotheses) :
    AlgebraicGeometry.IsNoetherian T.scheme := by
  have : AlgebraicGeometry.LocallyOfFiniteType T.stratum_inclusion := hV.locally_finite_type_13
  have : AlgebraicGeometry.QuasiCompact T.stratum_inclusion := hV.quasi_compact_hyp
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) := inferInstance
  exact noetherian_of_locally_finite_type T.stratum_inclusion

end ideal_sheaf_smooth_resolution
