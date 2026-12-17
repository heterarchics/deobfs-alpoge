module
public import Proofs.bounded_solution_recurrence_bounds
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

open Encodable

private theorem natAbs_from_encode (z : ℤ) : z.natAbs = (encode z + 1) / 2 := by
  rcases z with m | m
  · change m = (2 * m + 1) / 2
    omega
  · change m + 1 = (2 * m + 1 + 1) / 2
    omega

private theorem primrec_natAbs {α : Type} [Primcodable α] {f : α → ℤ} (hf : Primrec f) :
    Primrec fun a => (f a).natAbs :=
  ((Primrec.nat_div.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)).comp
      (Primrec.encode.comp hf)).of_eq fun a => (natAbs_from_encode (f a)).symm

private def max_nat_abs_of_pair (p : List ℤ × List ℤ) : ℕ :=
  ((p.1 ++ p.2).map Int.natAbs).foldr max 0

private theorem primrec_max_nat_abs_of_pair : Primrec max_nat_abs_of_pair :=
  (Primrec.list_foldr (Primrec.list_map (Primrec.list_append.comp Primrec.fst Primrec.snd)
    (primrec_natAbs Primrec.snd).to₂) (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

private theorem nat_abs_leq_fold_max {l : List ℤ} {z : ℤ} (hz : z ∈ l) :
    z.natAbs ≤ (l.map Int.natAbs).foldr max 0 := by
  induction l with
  | nil => simp at hz
  | cons a l ih =>
    rw [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.1 hz with rfl | hz
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hz)

private theorem abs_leq_max_nat_abs_pair {p : List ℤ × List ℤ} {z : ℤ} (hz : z ∈ p.1 ++ p.2) :
    |z| ≤ (max_nat_abs_of_pair p : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast nat_abs_leq_fold_max hz

private theorem first_list_element_bounded (p : List ℤ × List ℤ) (i : Fin p.1.length) :
    |p.1.get i| ≤ (max_nat_abs_of_pair p : ℤ) :=
  abs_leq_max_nat_abs_pair (List.mem_append_left _ (List.get_mem _ _))

private theorem second_list_element_bounded (p : List ℤ × List ℤ) (i : ℕ) :
    |p.2.getD i 0| ≤ (max_nat_abs_of_pair p : ℤ) := by
  by_cases hi : i < p.2.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact abs_leq_max_nat_abs_pair (List.mem_append_right _ (List.getElem_mem hi))
  · rw [List.getD_eq_default _ _ (by omega), abs_zero]
    exact Int.natCast_nonneg _

private def exists_zero_up_to_n (p : List ℤ × List ℤ) : ℕ → Bool
  | 0 => decide (list_recurrence_height_and_lattice_definitions p.1 p.2 0 = 0)
  | n + 1 => exists_zero_up_to_n p n || decide (list_recurrence_height_and_lattice_definitions p.1 p.2 (n + 1) = 0)

private theorem exists_zero_up_to_n_iff (p : List ℤ × List ℤ) (n : ℕ) :
    exists_zero_up_to_n p n = true ↔ ∃ k ≤ n, list_recurrence_height_and_lattice_definitions p.1 p.2 k = 0 := by
  induction n with
  | zero =>
    rw [exists_zero_up_to_n, decide_eq_true_iff]
    exact ⟨fun h => ⟨0, le_rfl, h⟩, fun ⟨k, hk, h⟩ => by rwa [Nat.le_zero.1 hk] at h⟩
  | succ n ih =>
    rw [exists_zero_up_to_n, Bool.or_eq_true, ih, decide_eq_true_iff]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, by omega, h⟩
      · exact ⟨n + 1, le_rfl, h⟩
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · exact Or.inl ⟨k, by omega, h⟩
      · exact Or.inr h

private theorem computable_decide_eq_zero {α : Type} [Primcodable α] {f : α → ℤ}
    (hf : Computable f) : Computable fun a => decide (f a = 0) :=
  ((Primrec.eq.decide : Primrec₂ fun a b : ℤ => decide (a = b)).to_comp.comp hf
    (Computable.const 0)).of_eq fun _ => decide_eq_decide.2 Iff.rfl

private theorem computable_exists_zero_up_to (hu : computability_of_recurrence_solver_height_and_lattice_definitions_3) :
    Computable fun x : (List ℤ × List ℤ) × ℕ => exists_zero_up_to_n x.1 x.2 := by
  have hu' : Computable fun q : (List ℤ × List ℤ) × ℕ => list_recurrence_height_and_lattice_definitions q.1.1 q.1.2 q.2 := hu
  have hd := computable_decide_eq_zero hu'
  have h0 : Computable fun x : (List ℤ × List ℤ) × ℕ => decide (list_recurrence_height_and_lattice_definitions x.1.1 x.1.2 0 = 0) :=
    (hd.comp (Computable.fst.pair (Computable.const 0))).of_eq fun _ => rfl
  have hz : Computable fun y : ((List ℤ × List ℤ) × ℕ) × (ℕ × Bool) =>
      decide (list_recurrence_height_and_lattice_definitions y.1.1.1 y.1.1.2 (y.2.1 + 1) = 0) :=
    (hd.comp ((Computable.fst.comp Computable.fst).pair
      (Computable.succ.comp (Computable.fst.comp Computable.snd)))).of_eq fun _ => rfl
  have hs : Computable₂ fun (x : (List ℤ × List ℤ) × ℕ) (y : ℕ × Bool) =>
      (y.2 || decide (list_recurrence_height_and_lattice_definitions x.1.1 x.1.2 (y.1 + 1) = 0)) :=
    ((Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd) hz).of_eq fun _ => rfl).to₂
  refine (Computable.nat_rec Computable.snd h0 hs).of_eq ?_
  rintro ⟨p, n⟩
  induction n with
  | zero => exact (exists_zero_up_to_n.eq_1 p).symm
  | succ n ih =>
    rw [exists_zero_up_to_n.eq_2, ← ih]

theorem complexity_from_computability_result : complexity_from_computability := by
  intro hu B hB hbound
  unfold list_recurrence_zero_decidable_height_and_lattice_definitions_2
  rw [ComputablePred.computable_iff]
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : Computable fun p : List ℤ × List ℤ => B p.1.length (max_nat_abs_of_pair p) :=
    (hB.comp (Computable.list_length.comp Computable.fst) primrec_max_nat_abs_of_pair.to_comp).of_eq
      fun _ => rfl
  refine ⟨fun p => exists_zero_up_to_n p (B p.1.length (max_nat_abs_of_pair p)),
    ((computable_exists_zero_up_to hu).comp (Computable.id.pair homogeneous_poly_eval_bound_galois_valuation_analytic_structure)).of_eq fun _ => rfl, ?_⟩
  funext p
  refine propext ⟨fun h => (exists_zero_up_to_n_iff p _).2 ?_, fun h => ?_⟩
  · exact hbound p.1.length (max_nat_abs_of_pair p) (fun i => p.1.get i) (fun i => p.2.getD i 0)
      (first_list_element_bounded p) (fun i => second_list_element_bounded p i) h
  · obtain ⟨k, -, hk⟩ := (exists_zero_up_to_n_iff p _).1 h
    exact ⟨k, hk⟩

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
