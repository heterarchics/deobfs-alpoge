module

public import Proofs.circuit_complexity_encoding_9

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.consistency_structure
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil_list

def geometric_bound_sequence (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | κ + 1 => 2 ^ κ * a + 1

def local_data_structure_local_embedding_approximation_2 (a κ n : ℕ) : Prop := geometric_bound_sequence a κ ≤ n ∧ n < geometric_bound_sequence a (κ + 1)

variable {a j k n κ w : ℕ}

lemma local_data_structure_local_embedding_approximation_2.le (h : local_data_structure_local_embedding_approximation_2 a κ n) : n ≤ 2 ^ κ * a := Nat.le_of_lt_succ h.2

lemma exists_interval_index (h : n ≤ 2 ^ j * a) : ∃ κ : Fin (j + 1), local_data_structure_local_embedding_approximation_2 a κ n := by
  have ex : ∃ κ, n < geometric_bound_sequence a (κ + 1) := ⟨j, Nat.lt_succ_of_le h⟩
  refine ⟨⟨Nat.find ex, Nat.lt_succ_of_le (Nat.find_min' ex (Nat.lt_succ_of_le h))⟩, ?_, Nat.find_spec ex⟩
  show geometric_bound_sequence a (Nat.find ex) ≤ n
  rcases e : Nat.find ex with _ | κ
  · exact Nat.zero_le _
  · exact not_lt.1 (Nat.find_min ex (by omega))

lemma seq_power_of_two_bound (hκ : κ ≤ j + 1) (ha : a ≤ 2 ^ k) : geometric_bound_sequence a κ < 2 ^ (j + k + 1 + 1) := by
  rcases κ with _ | κ
  · exact Nat.two_pow_pos _
  · have h1 : 2 ^ κ * a ≤ 2 ^ j * 2 ^ k := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega)) ha
    have h2 : 0 < 2 ^ j * 2 ^ k := by positivity
    show 2 ^ κ * a + 1 < _
    rw [pow_succ, pow_succ, pow_add]; omega

section
variable {G Q J ι : Type} [Fintype G] [Fintype Q] [Fintype J]

lemma wt_eq_sum_indicator (S : G × Q × J → F) : wt S = ∑ p : G × Q, wt fun i => S (p.1, p.2, i) := by
  simp only [wt, card_filter, Fintype.sum_prod_type]

lemma weighted_slice_bound {N : ℕ} (a0 : 0 < a) (hN : card G * card Q ≤ N) (S : G × Q × J → F) (h : wt S ≤ a * N) :
    2 ^ κ * wt (fun p : G × Q => (is_unit_of_is_unit_submodule (local_data_structure_local_embedding_approximation_2 a κ (wt fun i => S (p.1, p.2, i))) : F)) ≤ 2 * N := by
  rcases κ with _ | κ
  · have : wt (fun p : G × Q => (is_unit_of_is_unit_submodule (local_data_structure_local_embedding_approximation_2 a 0 (wt fun i => S (p.1, p.2, i))) : F)) ≤ card G * card Q :=
      (card_le_univ _).trans (by simp)
    omega
  have key : wt (fun p : G × Q => (is_unit_of_is_unit_submodule (local_data_structure_local_embedding_approximation_2 a (κ + 1) (wt fun i => S (p.1, p.2, i))) : F)) * (2 ^ κ * a) ≤ wt S := by
    rw [wt_eq_sum_indicator S, wt, card_filter, sum_mul]
    refine sum_le_sum fun p _ => ?_
    split_ifs with c
    · rw [one_mul]; exact Nat.le_of_succ_le (bool_to_field_eq_one_iff_circuit_complexity_encoding_3.1 c).1
    · simp
  refine Nat.le_of_mul_le_mul_left ?_ a0
  rw [pow_succ]; nlinarith

lemma decidable_comparison_small_index {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, depends_on_single_coord (act · i)) (ho : depends_on_single_coord o)
    (left_kernel_of_one_minus_eps : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    is_pi_partial_homeomorph (20 * (card J + 1) * (w + 1)) fun x => is_unit_of_is_unit_submodule (o x = is_unit_of_is_unit_submodule (wt (act x) < n)) := by
  have v : ∀ t, depends_on_single_coord fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => depends_on_single_coord.G_base_variable _
  have hc : ∀ (p : J → Prop) t, fin_function_fin_equiv_combinatorics (inv_fun_decode (w + 1) (bound_card_product_function_space p t)) = bound_card_product_function_space p t := fun p t =>
    encode_decode_roundtrip_combinatorics ((card_le_univ _).trans_lt left_kernel_of_one_minus_eps)
  have hw : ∀ x, wt (act x) = bound_card_product_function_space (act x · = 1) (card J) := fun x => by rw [full_count_equals_card, wt]; congr
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (indexed_counting_witness (fun j => (ha j).multi_poly_index_map Sum.inl) fun t k => v (t, k))
    (decomposition_data_ball_containment_transcendence.h_sum_indicator_eq.lexicographic_order_comparison (w + 1) (fun k => v (.last _, k)) (fun k => depends_on_single_coord.const (inv_fun_decode (w + 1) n k))
      (depends_on_single_coord.const 0) (ho.multi_poly_index_map Sum.inl))) (fun x p => inv_fun_decode (w + 1) (bound_card_product_function_space (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, encode_decode_roundtrip_combinatorics hn, eq_one_iff_prop, hw]
  refine ⟨fun h => ⟨funext fun p => congrFun (encode_injective_combinatorics ((h.1 p.1).trans (hc _ _).symm)) p.2, ?_⟩, ?_⟩
  · have := h.2
    rwa [h.1 (.last _)] at this
  · rintro ⟨rfl, h⟩
    refine ⟨fun t => hc (act x · = 1) t, ?_⟩
    exact h.trans (by rw [← hc (act x · = 1) (card J)]; rfl)

lemma decidable_interval_comparison {act : (ι → F) → J → F} {o : (ι → F) → F} (ha : ∀ i, depends_on_single_coord (act · i)) (ho : depends_on_single_coord o)
    (left_kernel_of_one_minus_eps : card J ≤ 2 ^ j * a) (hk : a ≤ 2 ^ k) (hκ : κ ≤ j) :
    is_pi_partial_homeomorph (50 * (card J + 1) * (j + k + 2)) fun x => is_unit_of_is_unit_submodule (o x = is_unit_of_is_unit_submodule (local_data_structure_local_embedding_approximation_2 a κ (wt (act x)))) := by
  have v : ∀ t, depends_on_single_coord fun x : ι ⊕ Bool → F => x (.inr t) := fun t => depends_on_single_coord.G_base_variable _
  have hJ' : card J < 2 ^ (j + k + 1 + 1) :=
    lt_trans (Nat.lt_succ_of_le left_kernel_of_one_minus_eps) (seq_power_of_two_bound (κ := j + 1) le_rfl hk)
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (measurable_and
    (decidable_comparison_small_index (fun i => (ha i).multi_poly_index_map Sum.inl) (v false) hJ' (seq_power_of_two_bound (κ := κ) (by omega) hk))
    (decidable_comparison_small_index (fun i => (ha i).multi_poly_index_map Sum.inl) (v true) hJ' (seq_power_of_two_bound (κ := κ + 1) (by omega) hk)))
    (measurable_ternary_op (ho.multi_poly_index_map Sum.inl) (v false) (v true) fun o p q => o = 1 ↔ p ≠ 1 ∧ q = 1))
    (fun x b => is_unit_of_is_unit_submodule (wt (act x) < geometric_bound_sequence a (cond b (κ + 1) κ))) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * (j + k))])
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Bool.forall_bool, cond]
  refine and_congr_right fun h => ?_
  rw [h.1, h.2, eq_one_iff_prop, ne_eq, bool_to_field_eq_one_iff_circuit_complexity_encoding_3, bool_to_field_eq_one_iff_circuit_complexity_encoding_3, not_lt, local_data_structure_local_embedding_approximation_2]

end

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.consistency_structure
