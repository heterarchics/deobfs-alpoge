import Mathlib
import Background.pushforward_ideal_filtration
import Background.cosimplicial_transitions
import Background.koszul_transition_maps
import Background.pullback_flat_lift
import Background.scheme_tower_limits
import Background.single_step_resolution
import Background.scheme_iso_vanishing_ideal
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace ideal_sheaf_smooth_resolution

private theorem flat_pullback_scheme_component {X X' : Scheme.{u}} (s : blowup_sequence X)
    (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.pullback_koszul_complex φ).stratum_inclusion i = pullback.fst φ (s.stratum_inclusion i) := by
  induction i with
  | zero =>
    rw [blowup_sequence.tower_iso_zero_at_zero, blowup_sequence.pullback_sequence_iso_zero]
  | succ n ih =>
    have hb : (s.pullback_koszul_complex φ).blowup_sequence_step n ≫ (s.pullback_koszul_complex φ).stratum_inclusion n
        = (s.pullback_koszul_complex φ).stratum_inclusion (n + 1) := by
      rw [blowup_sequence.cosimplicial_object_succ_transition]
      exact blowup_sequence.stratum_inclusion_compat _ _
    rw [← hb, ih, blowup_sequence.pullback_sequence_proj_compatibility]
    exact blowup_sequence.pullback_fst_naturality s φ _

theorem blowup_sequence.flat_pullback_scheme_component_eqToHom {X X' : Scheme.{u}} (s : blowup_sequence X)
    (φ : X' ⟶ X) [AlgebraicGeometry.Flat φ] (i : ℕ) :
    (s.pullback_koszul_complex φ).stratum_inclusion i
      = eqToHom (s.pullback_sequence_terms_are_pullbacks φ i) ≫ pullback.fst φ (s.stratum_inclusion i) := by
  rw [flat_pullback_scheme_component]
  exact (Category.id_comp _).symm

structure pullback_data_structure {W Y : Scheme.{u}} (g : W ⟶ Y) (t : blowup_sequence W) where
  iso : ∀ i : ℕ, i ≤ t.length → (pullback_fst_component g t i ≅ pullback_snd_component g t i)
  comp_fst : ∀ (i : ℕ) (hi : i ≤ t.length),
    (iso i hi).hom ≫ pullback.fst (pullback.snd g g) (t.stratum_inclusion i)
      = pullback.fst (pullback.fst g g) (t.stratum_inclusion i)
  h_comap_eq_center : ∀ (i : ℕ) (hi : i < t.length),
    ((t.center i).comap (pullback.snd (pullback.snd g g) (t.stratum_inclusion i))).comap
        (iso i hi.le).hom
      = (t.center i).comap (pullback.snd (pullback.fst g g) (t.stratum_inclusion i))
  comp_step_formula : ∀ (i : ℕ) (hi : i < t.length),
    (iso (i + 1) (Nat.succ_le_of_lt hi)).hom ≫ t.pullback_stratum_map (pullback.snd g g) (Nat.le_succ i)
      = t.pullback_stratum_map (pullback.fst g g) (Nat.le_succ i) ≫ (iso i hi.le).hom

private structure partial_pullback_step {W Y : Scheme.{u}} (g : W ⟶ Y) (t : blowup_sequence W)
    (D : pullback_data_structure g t) (n : ℕ) where
  X : Scheme.{u}
  str : X ⟶ Y
  indicator_nnreal_module_map_teichmuller : t.blowup_sequence_term n ⟶ X
  hsq : n ≤ t.length → IsPullback indicator_nnreal_module_map_teichmuller (t.stratum_inclusion n) str g
  h_length_bound_2 : ∀ hn : n ≤ t.length,
    (D.iso n hn).hom ≫ pullback.snd (pullback.snd g g) (t.stratum_inclusion n) ≫ indicator_nnreal_module_map_teichmuller
      = pullback.snd (pullback.fst g g) (t.stratum_inclusion n) ≫ indicator_nnreal_module_map_teichmuller

private structure inductive_pullback_step_with_next {W Y : Scheme.{u}} (g : W ⟶ Y) (t : blowup_sequence W)
    (D : pullback_data_structure g t) (n : ℕ) (P : partial_pullback_step g t D n) where
  next : partial_pullback_step g t D (n + 1)
  down : next.X ⟶ P.X
  intersection_of_kers : P.X.IdealSheafData
  blowup_down : n < t.length → normalized_blowup down intersection_of_kers
  hpb : n < t.length → IsPullback next.indicator_nnreal_module_map_teichmuller (t.blowup_sequence_step n) down P.indicator_nnreal_module_map_teichmuller
  center_eq_comap_3 : n < t.length → t.center n = intersection_of_kers.comap P.indicator_nnreal_module_map_teichmuller

private def base_case_pullback_step {W Y : Scheme.{u}} (g : W ⟶ Y) (t : blowup_sequence W)
    (D : pullback_data_structure g t) : partial_pullback_step g t D 0 where
  X := Y
  str := 𝟙 Y
  indicator_nnreal_module_map_teichmuller := t.stratum_inclusion 0 ≫ g
  hsq := fun _ => (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  h_length_bound_2 := fun h0 => by
    have c1 : pullback.fst (pullback.fst g g) (t.stratum_inclusion 0) ≫ pullback.fst g g
        = pullback.snd (pullback.fst g g) (t.stratum_inclusion 0) ≫ t.stratum_inclusion 0 := pullback.condition
    have c2 : pullback.fst (pullback.snd g g) (t.stratum_inclusion 0) ≫ pullback.snd g g
        = pullback.snd (pullback.snd g g) (t.stratum_inclusion 0) ≫ t.stratum_inclusion 0 := pullback.condition
    have matrix_divisibility_implies_subspace_preservation : pullback.fst g g ≫ g = pullback.snd g g ≫ g := pullback.condition
    have hf := D.comp_fst 0 h0
    calc (D.iso 0 h0).hom ≫ pullback.snd (pullback.snd g g) (t.stratum_inclusion 0) ≫
          (t.stratum_inclusion 0 ≫ g)
        = ((D.iso 0 h0).hom ≫ pullback.snd (pullback.snd g g) (t.stratum_inclusion 0) ≫
            t.stratum_inclusion 0) ≫ g := by
          simp only [Category.assoc]
      _ = (pullback.fst (pullback.fst g g) (t.stratum_inclusion 0) ≫ pullback.snd g g) ≫ g := by
          rw [← c2, ← Category.assoc, hf]
      _ = (pullback.fst (pullback.fst g g) (t.stratum_inclusion 0) ≫ pullback.fst g g) ≫ g := by
          rw [Category.assoc, Category.assoc, matrix_divisibility_implies_subspace_preservation]
      _ = pullback.snd (pullback.fst g g) (t.stratum_inclusion 0) ≫ (t.stratum_inclusion 0 ≫ g) := by
          rw [c1, Category.assoc]

private def inductive_step_pullback_construction {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : blowup_sequence W) (D : pullback_data_structure g t)
    (n : ℕ) (P : partial_pullback_step g t D n) : inductive_pullback_step_with_next g t D n P :=
  if hn : n < t.length then
    let S := blowup_square_main_step g t hn P.str P.indicator_nnreal_module_map_teichmuller (P.hsq hn.le) (D.iso n hn.le)
      (D.iso (n + 1) (Nat.succ_le_of_lt hn)) (D.comp_step_formula n hn) (D.h_comap_eq_center n hn)
      (D.comp_fst n hn.le) (P.h_length_bound_2 hn.le)
    { next :=
        { X := S.total
          str := S.total_to_y
          indicator_nnreal_module_map_teichmuller := S.lift_morphism
          hsq := fun _ => S.h_is_pullback_5
          h_length_bound_2 := fun _ => S.blowup_field }
      down := S.down
      intersection_of_kers := S.ideal_sheaf_data_def
      blowup_down := fun _ => S.normalized_blowup_5
      hpb := fun _ => S.is_pullback
      center_eq_comap_3 := fun _ => S.h_comap_eq_center.symm }
  else
    { next :=
        { X := t.blowup_sequence_term (n + 1)
          str := t.stratum_inclusion (n + 1) ≫ g
          indicator_nnreal_module_map_teichmuller := 𝟙 (t.blowup_sequence_term (n + 1))
          hsq := fun hle => absurd (Nat.lt_of_succ_le hle) hn
          h_length_bound_2 := fun hle => absurd (Nat.lt_of_succ_le hle) hn }
      down := t.blowup_sequence_step n ≫ P.indicator_nnreal_module_map_teichmuller
      intersection_of_kers := ⊤
      blowup_down := fun hlt => absurd hlt hn
      hpb := fun hlt => absurd hlt hn
      center_eq_comap_3 := fun hlt => absurd hlt hn }

private def recursive_pullback_tower {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : blowup_sequence W) (D : pullback_data_structure g t)
    (n : ℕ) : partial_pullback_step g t D n :=
  Nat.rec (motive := fun m => partial_pullback_step g t D m) (base_case_pullback_step g t D)
    (fun m P => (inductive_step_pullback_construction g t D m P).next) n

private def pullback_tower_scheme_at_n {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : blowup_sequence W) (D : pullback_data_structure g t)
    (n : ℕ) : Scheme.{u} :=
  (recursive_pullback_tower g t D n).X

private def pullback_tower_transition_map {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : blowup_sequence W) (D : pullback_data_structure g t)
    (n : ℕ) : pullback_tower_scheme_at_n g t D (n + 1) ⟶ pullback_tower_scheme_at_n g t D n :=
  (inductive_step_pullback_construction g t D n (recursive_pullback_tower g t D n)).down

private def flat_quasiconvex_op_sequence {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : blowup_sequence W) (D : pullback_data_structure g t) :
    ℕᵒᵖ ⥤ Scheme.{u} :=
  Functor.ofOpSequence (pullback_tower_transition_map g t D)

private def pushforward_tower_along_flat {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : blowup_sequence W) (D : pullback_data_structure g t) :
    blowup_sequence Y where
  length := t.length
  sub_fin_succ := flat_quasiconvex_op_sequence g t D
  isoZero := Iso.refl Y
  center := fun i => (inductive_step_pullback_construction g t D i (recursive_pullback_tower g t D i)).intersection_of_kers
  blowup_map := fun i hi => by
    have is_unit_preserved_under_ring_map : (flat_quasiconvex_op_sequence g t D).map (homOfLE (Nat.le_succ i)).op = pullback_tower_transition_map g t D i :=
      Functor.ofOpSequence_map_homOfLE_succ (pullback_tower_transition_map g t D) i
    rw [is_unit_preserved_under_ring_map]
    exact (inductive_step_pullback_construction g t D i (recursive_pullback_tower g t D i)).blowup_down hi

private theorem exists_tower_satisfying_divisor_condition {W Y : Scheme.{u}} (g : W ⟶ Y)
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (t : blowup_sequence W)
    (D : pullback_data_structure g t) : ∃ s : blowup_sequence Y, morphism_respects_complexes g t s := by
  refine ⟨pushforward_tower_along_flat g t D, rfl, fun i _ => (recursive_pullback_tower g t D i).indicator_nnreal_module_map_teichmuller, ?_, ?_, ?_⟩
  · show (recursive_pullback_tower g t D 0).indicator_nnreal_module_map_teichmuller ≫ (pushforward_tower_along_flat g t D).isoZero.hom = t.isoZero.hom ≫ g
    have h0 : (recursive_pullback_tower g t D 0).indicator_nnreal_module_map_teichmuller = t.stratum_inclusion 0 ≫ g := rfl
    rw [h0, blowup_sequence.tower_iso_zero_at_zero]
    exact Category.comp_id _
  · intro i hi
    have is_unit_preserved_under_ring_map : (pushforward_tower_along_flat g t D).blowup_sequence_step i = pullback_tower_transition_map g t D i := by
      rw [blowup_sequence.cosimplicial_object_succ_transition, blowup_sequence.cosimplicial_object_transition_compat]
      exact Functor.ofOpSequence_map_homOfLE_succ (pullback_tower_transition_map g t D) i
    rw [is_unit_preserved_under_ring_map]
    exact (inductive_step_pullback_construction g t D i (recursive_pullback_tower g t D i)).hpb hi
  · intro i hi
    exact (inductive_step_pullback_construction g t D i (recursive_pullback_tower g t D i)).center_eq_comap_3 hi

theorem exists_tower_under_pullback_condition {W Y : Scheme.{u}}
    (g : W ⟶ Y) [AlgebraicGeometry.Flat g] [AlgebraicGeometry.QuasiCompact g] (t : blowup_sequence W)
    (h : (t.pullback_koszul_complex (pullback.fst g g)).filtration_isomorphic (t.pullback_koszul_complex (pullback.snd g g))) :
    ∃ s : blowup_sequence Y, morphism_respects_complexes g t s := by
  obtain ⟨-, e, house_zero_eq_zero_house_function_and_theta_polynomials, reduce_polynomial_identity_to_S, center_eq_comap_3⟩ := h
  have ring_equiv_mul_div_identity : (t.pullback_koszul_complex (pullback.fst g g)).length = t.length :=
    t.pullback_sequence_length_preserved (pullback.fst g g)
  refine exists_tower_satisfying_divisor_condition g t
    { iso := fun i hi => e i (by rw [ring_equiv_mul_div_identity]; exact hi)
      comp_fst := ?_
      h_comap_eq_center := ?_
      comp_step_formula := ?_ }
  · intro i hi
    have key := blowup_sequence.tower_limit_iso_commutes (t.pullback_koszul_complex (pullback.fst g g))
      (t.pullback_koszul_complex (pullback.snd g g)) _ e reduce_polynomial_identity_to_S house_zero_eq_zero_house_function_and_theta_polynomials i (by rw [ring_equiv_mul_div_identity]; exact hi)
    rw [flat_pullback_scheme_component, flat_pullback_scheme_component] at key
    exact key
  · intro i hi
    have key := center_eq_comap_3 i (by rw [ring_equiv_mul_div_identity]; exact hi)
    rw [blowup_sequence.pullback_sequence_center_comap, blowup_sequence.pullback_sequence_center_comap] at key
    exact key
  · intro i hi
    have key := reduce_polynomial_identity_to_S i (by rw [ring_equiv_mul_div_identity]; exact hi)
    rw [blowup_sequence.pullback_sequence_proj_compatibility, blowup_sequence.pullback_sequence_proj_compatibility] at key
    exact key

end ideal_sheaf_smooth_resolution
