import Mathlib
import Background.closed_immersion_pullback
import Background.ideal_sheaf_cover_invariants
import Background.single_step_resolution
import Background.scheme_dim_torsion_data
import Background.normalized_blowup_sequence

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ideal_sheaf_smooth_resolution

namespace ideal_sheaf_list_equivalence

def monomial_ideal_sheaf {X : Scheme.{u}} (E : List X.IdealSheafData) (M : X.IdealSheafData) : Prop :=
  ∀ x : ↥X, ∃ U : X.Opens, x ∈ U ∧ ∃ a : Fin E.length → ℕ,
    M.comap U.ι =
      (List.ofFn (fun i : Fin E.length => (E.get i).comap U.ι ^ a i)).foldr (· * ·) ⊤

structure valid_monomial_triple (T : torsion_data.{u}) : Prop where
  valid : T.good_hypotheses
  monomial : monomial_ideal_sheaf T.boundary T.ideal

def positions_list {n : ℕ} (J : Finset (Fin n)) : List ℕ :=
  (J.sort (· ≤ ·)).map Fin.val

theorem sorted_finset_to_nat_list_eq {n : ℕ} (J : Finset (Fin n)) :
    positions_list J = (J.sort (· ≤ ·)).map Fin.val := rfl

theorem mem_sorted_finset_to_nat_list {n : ℕ} (J : Finset (Fin n)) (a : ℕ) :
    a ∈ positions_list J ↔ ∃ j ∈ J, (j : ℕ) = a := by
  simp [positions_list, List.mem_map, Finset.mem_sort]

structure monomial_key (n : ℕ) : Type where
  positions : Finset (Fin n)
  rank : ℕ
  value : ℕ∞

def monomial_key.positions_list {n : ℕ} (K : monomial_key n) : List ℕ :=
  _root_.ideal_sheaf_smooth_resolution.ideal_sheaf_list_equivalence.positions_list K.positions

def monomial_key.join_of_ring_hom_ranges {n n' : ℕ} (K : monomial_key n) (K' : monomial_key n') : Prop :=
  K.rank < K'.rank ∨
    (K.rank = K'.rank ∧
      (K'.value < K.value ∨
        (K.value = K'.value ∧
          List.Lex (· < ·) K.positions_list K'.positions_list)))

def monomial_key.Le {n n' : ℕ} (K : monomial_key n) (K' : monomial_key n') : Prop :=
  K.join_of_ring_hom_ranges K' ∨
    (K.rank = K'.rank ∧ K.value = K'.value ∧ K.positions_list = K'.positions_list)

def monomial_key.extend_2 {n : ℕ} (K : monomial_key n) : monomial_key (n + 1) where
  positions := K.positions.image Fin.castSucc
  rank := K.rank
  value := K.value

def def_reindex_slice {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ) (L : List Y.IdealSheafData) :
    monomial_key L.length where
  positions := optimal_index_set I m L
  rank := minimal_cover_size I m L
  value := max_invariant_at_min_size I m L

@[simp] theorem monomial_key_of_ideal_positions {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (def_reindex_slice I m L).positions = optimal_index_set I m L := rfl

@[simp] theorem monomial_key_of_ideal_rank {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (def_reindex_slice I m L).rank = minimal_cover_size I m L := rfl

@[simp] theorem monomial_key_of_ideal_value {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) : (def_reindex_slice I m L).value = max_invariant_at_min_size I m L := rfl

@[simp] theorem monomial_key_of_ideal_positions_list {Y : Scheme.{u}} (I : Y.IdealSheafData) (m : ℕ)
    (L : List Y.IdealSheafData) :
    (def_reindex_slice I m L).positions_list = positions_list (optimal_index_set I m L) := rfl

def monomial_comparison_main : Prop :=
  ∀ (T : torsion_data.{u}), valid_monomial_triple T →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.stratum_inclusion = q →
      valid_monomial_triple (T.pullback_structure Y q h) →
      ((minimal_cover_size (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0 ∨
          (def_reindex_slice T.ideal T.mult T.boundary).Le
            (def_reindex_slice (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h))) ∧
        (((def_reindex_slice T.ideal T.mult T.boundary).rank =
              (def_reindex_slice (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).rank ∧
            (def_reindex_slice T.ideal T.mult T.boundary).value =
              (def_reindex_slice (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)).value ∧
            (def_reindex_slice T.ideal T.mult T.boundary).positions_list =
              (def_reindex_slice (T.ideal.comap h) T.mult
                (T.boundary.map fun D => D.comap h)).positions_list) →
          refined_ideal_sheaf (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) =
            (refined_ideal_sheaf T.ideal T.mult T.boundary).comap h) ∧
        ((refined_ideal_sheaf T.ideal T.mult T.boundary).comap h = ⊤ →
          (def_reindex_slice T.ideal T.mult T.boundary).join_of_ring_hom_ranges
              (def_reindex_slice (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h)) ∨
            minimal_cover_size (T.ideal.comap h) T.mult (T.boundary.map fun D => D.comap h) = 0))

def strict_mono_preserves_lex_order : Prop :=
  ∀ (n n' : ℕ) (f : Fin n → Fin n'), StrictMono f →
    ∀ J J' : Finset (Fin n), J.card = J'.card →
      (List.Lex (· < ·) (positions_list J) (positions_list J') ↔
        List.Lex (· < ·) (positions_list (J.image f)) (positions_list (J'.image f)))

end ideal_sheaf_list_equivalence

end ideal_sheaf_smooth_resolution

end
