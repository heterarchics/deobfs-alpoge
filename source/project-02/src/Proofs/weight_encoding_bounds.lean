module

public import Proofs.circuit_complexity_encoding_9

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
variable [V : Val]
namespace has_nat_size

lemma concat_eq_check {ι : Type} [Nonempty ι] {m n : ℕ} {a : (ι → F) → Fin m → F} {b : (ι → F) → Fin n → F}
    (ha : ∀ i, depends_on_single_coord (a · i)) (hb : ∀ i, depends_on_single_coord (b · i)) : expressible_by_small_circuit (m + n) fun x => is_unit_of_is_unit_submodule (fin_function_fin_equiv_combinatorics (a x) = fin_function_fin_equiv_combinatorics (b x)) := by
  refine (agreement_indicator_degree_bound (pad_preserves_polynomial_bound (w := m + n) ha) (pad_preserves_polynomial_bound (w := m + n) hb)).mono (by simp) fun x => prop_to_field_indicator_iff ?_
  rw [← encode_injective_combinatorics.eq_iff, pad_preserves_encoding (Nat.le_add_right m n), pad_preserves_encoding (Nat.le_add_left n m)]

omit V in
lemma sum_weight_bound_weight_encoding_bounds {J : Type} {v n : ℕ} {S : Finset J} (h : #S ≤ 2 ^ n) (a : J → Fin v → F) :
    ∑ j ∈ S, fin_function_fin_equiv_combinatorics (a j) < 2 ^ (v + n) := by
  have h1 : ∑ j ∈ S, fin_function_fin_equiv_combinatorics (a j) ≤ #S * (2 ^ v - 1) :=
    sum_le_card_nsmul _ _ _ fun j _ => Nat.le_sub_one_of_lt (encode_lt_two_pow _)
  have h2 : 2 ^ n * (2 ^ v - 1) < 2 ^ n * 2 ^ v :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_one_lt (by positivity)) (by positivity)
  have h3 := Nat.mul_le_mul_right (2 ^ v - 1) h
  rw [pow_add, mul_comm]; omega

omit V in
lemma split_finset_in_two {J : Type} {m : ℕ} {S : Finset J} (h : #S ≤ 2 * m) :
    ∃ H : Bool → Finset J, (∀ b, #(H b) ≤ m) ∧ ∀ f : J → ℕ, ∑ j ∈ S, f j = ∑ j ∈ H true, f j + ∑ j ∈ H false, f j := by
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (s := S) (n := min m #S) (min_le_right _ _)
  refine ⟨fun b => cond b (S \ A) A, ?_, fun f => (sum_sdiff hA).symm⟩
  rintro (_ | _)
  · simp [hc]
  · simp only [Bool.cond_true, card_sdiff_of_subset hA, hc]; omega

lemma sum_encoding_exists {J : Type} {v : ℕ} (n : ℕ) : ∃ s, s + 8 * (v + n) + 15 ≤ 2 ^ n * (15 * (v + 1)) ∧
    ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin v → F) (o : (ι → F) → Fin (v + n) → F),
      #S ≤ 2 ^ n → (∀ j i, depends_on_single_coord (a · j i)) → (∀ i, depends_on_single_coord (o · i)) →
      expressible_by_small_circuit s fun x => is_unit_of_is_unit_submodule (fin_function_fin_equiv_combinatorics (o x) = ∑ j ∈ S, fin_function_fin_equiv_combinatorics (a x j)) := by
  induction n with
  | zero =>
    refine ⟨2 * v, by omega, fun S ι _ a o hS ha ho => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · exact (concat_eq_check (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [encode_eq_sum]
    · obtain rfl : S = {j} := eq_singleton_iff_unique_mem.2 ⟨hj, fun i hi => card_le_one.1 hS i hi j hj⟩
      exact (concat_eq_check ho (ha j)).mono (by omega) fun x => by simp
  | succ n ih =>
    obtain ⟨s, hs, ih⟩ := ih
    refine ⟨2 * (v + n) + (2 * s + (6 * (v + (n + 1)) + 1)), by rw [pow_succ, mul_right_comm]; omega,
      fun S ι _ a o hS ha ho => ?_⟩
    obtain ⟨H, hH, e⟩ := split_finset_in_two (m := 2 ^ n) (hS.trans_eq (pow_succ' 2 n))
    have hw : v + n ≤ v + (n + 1) := by omega
    refine (encode_group_function_constraint (w := v + n) (v := fun x b => ∑ j ∈ H b, fin_function_fin_equiv_combinatorics (a x j))
      (p := fun x c => fin_function_fin_equiv_combinatorics (o x) = c true + c false) (fun x b => sum_weight_bound_weight_encoding_bounds (hH b) _)
      (measurable_forall fun b => ih (H b) (ι ⊕ Bool × Fin (v + n)) (fun x => a fun i => x (.inl i))
        (fun x i => x (.inr (b, i))) (hH b) (fun j i => (ha j i).reindex_chain Sum.inl) fun i => depends_on_single_coord.block_to_move _)
      (measurable_congr_circuit_complexity_encoding (linear_combination_witness (v + (n + 1)) (a := fun x => pad_to_width _ fun i => x (.inr (true, i)))
        (b := fun x => pad_to_width _ fun i => x (.inr (false, i))) (pad_preserves_polynomial_bound fun _ => depends_on_single_coord.block_to_move _) (pad_preserves_polynomial_bound fun _ => depends_on_single_coord.block_to_move _)
        (fun i => (ho i).reindex_chain Sum.inl) (depends_on_single_coord.const 0)) fun x => ?_)).mono (by simp) fun x => by rw [e]
    simp only [pad_preserves_encoding hw, ZMod.val_zero, add_zero]

omit V in
lemma exists_small_positive_r (m : ℕ) : ∃ n, m ≤ 2 ^ n ∧ 2 ^ n ≤ 2 * m + 1 := by
  refine ⟨Nat.clog 2 m, Nat.le_pow_clog one_lt_two _, ?_⟩
  rcases le_or_gt m 1 with h | h
  · simp [Nat.clog_of_right_le_one h]
  · have := Nat.pow_pred_clog_lt_self one_lt_two h
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h), pow_succ]; omega

variable {ι J : Type} [Nonempty ι] [Fintype J]

lemma sum_encoding_bound_weight_encoding_bounds {v w : ℕ} {a : (ι → F) → J → Fin v → F} {o : (ι → F) → Fin w → F} (ha : ∀ j i, depends_on_single_coord (a · j i))
    (ho : ∀ i, depends_on_single_coord (o · i)) :
    expressible_by_small_circuit (45 * (card J * (v + 1)) + w) fun x => is_unit_of_is_unit_submodule (fin_function_fin_equiv_combinatorics (o x) = ∑ j, fin_function_fin_equiv_combinatorics (a x j)) := by
  rcases isEmpty_or_nonempty J with _ | _
  · exact (concat_eq_check (b := fun _ => (0 : Fin 0 → F)) ho nofun).mono (by omega) fun x => by simp [encode_eq_sum]
  obtain ⟨n, h1, h2⟩ := exists_small_positive_r (card J)
  obtain ⟨s, hs, ht⟩ := sum_encoding_exists (J := J) (v := v) n
  refine (encode_group_function_constraint (G := Unit) (w := v + n) (v := fun x _ => ∑ j, fin_function_fin_equiv_combinatorics (a x j))
    (p := fun x c => fin_function_fin_equiv_combinatorics (o x) = c ()) (fun x _ => sum_weight_bound_weight_encoding_bounds h1 _)
    (measurable_forall fun b => ht univ (ι ⊕ Unit × Fin (v + n)) (fun x => a fun i => x (.inl i))
      (fun x i => x (.inr (b, i))) h1 (fun j i => (ha j i).reindex_chain Sum.inl) fun i => depends_on_single_coord.block_to_move _)
    (concat_eq_check (fun i => (ho i).reindex_chain Sum.inl) fun i => depends_on_single_coord.block_to_move (Sum.inr ((), i)))).mono ?_ fun x => rfl
  have h3 : 2 ^ n ≤ 3 * card J := by have : 0 < card J := Fintype.card_pos; omega
  have h4 := Nat.mul_le_mul_right (15 * (v + 1)) h3
  have h5 : 3 * card J * (15 * (v + 1)) = 45 * (card J * (v + 1)) := by ring
  simp only [Fintype.card_unit]; omega

omit [Nonempty ι] in
lemma wt_eq_sum_indicator (a : J → F) : wt a = ∑ j, fin_function_fin_equiv_combinatorics fun _ : Fin 1 => a j := by
  rw [wt, card_filter]
  refine sum_congr rfl fun j _ => ?_
  rcases field_element_is_zero_or_one (a j) with e | e <;> simp [e, encode_eq_sum, ZMod.val_one]

omit V [Nonempty ι] in
lemma weight_bound_from_phi_gap (a : J → F) : wt a ≤ card J := card_le_univ _

lemma fiber_card {w : ℕ} {a : (ι → F) → J → F} {o : (ι → F) → Fin w → F} (ha : ∀ j, depends_on_single_coord (a · j))
    (ho : ∀ i, depends_on_single_coord (o · i)) : expressible_by_small_circuit (90 * card J + w) fun x => is_unit_of_is_unit_submodule (fin_function_fin_equiv_combinatorics (o x) = wt (a x)) :=
  (sum_encoding_bound_weight_encoding_bounds (a := fun x j (_ : Fin 1) => a x j) (fun j _ => ha j) ho).mono (by omega) fun x => by rw [wt_eq_sum_indicator]

def fin_pred {n : ℕ} (j : Fin n) : Fin n := ⟨j - 1, (Nat.sub_le _ _).trans_lt j.2⟩

lemma threshold_characterization {n N : ℕ} (o : Fin n → F) : (∀ j, o j = is_unit_of_is_unit_submodule (j.1 < N)) ↔
    (∀ j, o j = 1 → o (fin_pred j) = 1) ∧ wt o ≤ N ∧ (wt o < N → ∀ j, o j = 1) := by
  simp only [eq_one_iff_prop]
  have key : (∀ j, o j = 1 → o (fin_pred j) = 1) → ∀ j : Fin n, j.1 < wt o ↔ o j = 1 := fun h j => by
    refine Fin.lt_card_filter_univ_iff_apply_of_imp (o · = 1) fun i k hk hi => ?_
    obtain ⟨i, hi'⟩ := i
    induction i with
    | zero => rwa [show k = ⟨0, hi'⟩ from Fin.ext (Nat.le_zero.1 hk)]
    | succ i ih =>
      rcases hk.eq_or_lt with e | l
      exacts [e ▸ hi, ih (by omega) (Nat.le_of_lt_succ l) (h _ hi)]
  have hn : wt o ≤ n := (weight_bound_from_phi_gap o).trans_eq (Fintype.card_fin n)
  constructor
  · intro h
    have mono : ∀ j, o j = 1 → o (fin_pred j) = 1 := fun j hj => (h _).2 ((Nat.sub_le _ _).trans_lt ((h j).1 hj))
    refine ⟨mono, not_lt.1 fun l => ?_, fun l j => ?_⟩
    · exact lt_irrefl N ((h ⟨N, l.trans_le hn⟩).1 ((key mono _).1 l))
    · rcases hn.eq_or_lt with e | l'
      · exact (key mono j).1 (j.2.trans_eq e.symm)
      · exact absurd ((key mono ⟨_, l'⟩).2 ((h _).2 l)) (lt_irrefl _)
  · rintro ⟨mono, h1, h2⟩ j
    rcases h1.eq_or_lt with e | l
    · rw [← key mono, e]
    · exact iff_of_true (h2 l j) (((key mono j).2 (h2 l j)).trans l)

omit [Nonempty ι] in
lemma threshold_encoding_bound {n w : ℕ} {a : (ι → F) → Fin w → F} {o : (ι → F) → Fin n → F} (ha : ∀ i, depends_on_single_coord (a · i))
    (ho : ∀ i, depends_on_single_coord (o · i)) : expressible_by_small_circuit (200 * (n + w + 1)) fun x => is_unit_of_is_unit_submodule (∀ j, o x j = is_unit_of_is_unit_submodule (j.1 < fin_function_fin_equiv_combinatorics (a x))) := by
  have c : ∀ t, depends_on_single_coord fun x : ι ⊕ Option (Fin (n + w)) → F => x (.inr t) := fun t => depends_on_single_coord.block_to_move _
  have ho' := fun j => (ho j).reindex_chain (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  have ha' := pad_preserves_polynomial_bound (w := n + w) fun j => (ha j).reindex_chain (Sum.inl : ι → ι ⊕ Option (Fin (n + w)))
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (measurable_and (fiber_card ho' fun i => c (some i))
    (h_sum_indicator_eq.lexicographic_order_comparison (n + w) (fun i => c (some i)) ha' (depends_on_single_coord.const 0) (c none)))
    (measurable_and (measurable_forall fun j => measurable_ternary_op (ho' j) (ho' (fin_pred j)) (ho' j) fun p q _ => p = 1 → q = 1)
    (measurable_and (h_sum_indicator_eq.lexicographic_order_comparison (n + w) (fun i => c (some i)) ha' (depends_on_single_coord.const 1) (depends_on_single_coord.const 1))
      (measurable_forall fun j => measurable_ternary_op (c none) (ho' j) (ho' j) fun p q _ => p = 1 → q = 1))))
    (fun x t => t.elim (is_unit_of_is_unit_submodule (wt (o x) < fin_function_fin_equiv_combinatorics (a x))) (inv_fun_decode (n + w) (wt (o x)))) fun x u => ?_) (by simp; omega)
  have hlt : wt (o x) < 2 ^ (n + w) :=
    ((weight_bound_from_phi_gap _).trans (by simp)).trans_lt (Nat.lt_two_pow_self (n := n + w))
  simp only [Sum.elim_inl, Sum.elim_inr, pad_preserves_encoding (Nat.le_add_left w n), zero_ne_one, and_false, or_false, and_true,
    true_iff, ← le_iff_lt_or_eq, threshold_characterization]
  refine (and_congr_left' ⟨fun h => funext ?_, ?_⟩).trans (and_congr_right ?_)
  · rintro (_ | i)
    exacts [eq_one_iff_prop.2 (h.1 ▸ h.2), congrFun (encode_injective_circuit_complexity_encoding_2 h.1) i]
  · rintro rfl
    simp only [Option.elim, encode_decode_roundtrip_combinatorics hlt, bool_to_field_eq_one_iff_circuit_complexity_encoding_3, and_self]
  · rintro rfl
    simp only [Option.elim, encode_decode_roundtrip_combinatorics hlt, bool_to_field_eq_one_iff_circuit_complexity_encoding_3, imp_forall_iff]

end has_nat_size
end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
