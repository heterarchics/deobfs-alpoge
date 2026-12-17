module

public import Proofs.poly_circuit_encoding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.polynomial_eval_degree
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord normed_field_to_absolute_value_eq_norm inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
variable {G C : Type} [Fintype G] [Fintype C] {r D : ℕ} {H : ℕ → ℕ}

def partial_sum_by_rank (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) : ℕ := ∑ g, ∑ c with vr c ≤ j, n g c

def parameter_conditions (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : Prop := ∀ j,
  partial_sum_by_rank vr (fun (_ : G) _ => D) j < H 0 + partial_sum_by_rank vr n j ∧ H 0 + partial_sum_by_rank vr n j ≤ H j + partial_sum_by_rank vr (fun (_ : G) _ => D) j

def action_2 (H : ℕ → ℕ) (D : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) : ℤ :=
  if parameter_conditions H D vr n then 2 ^ (partial_sum_by_rank vr (fun (_ : G) _ => D) (.last r) - partial_sum_by_rank vr n (.last r)) else 0

lemma partial_sum_upper_bound (vr : C → Fin r) {n : G → C → ℕ} {m : ℕ} (h : ∀ g c, n g c ≤ m) (j : Fin r) :
    partial_sum_by_rank vr n j ≤ card G * (card C * m) :=
  sum_le_card_nsmul _ _ _ fun g _ => (sum_le_card_nsmul _ _ m fun c _ => h g c).trans
    (Nat.mul_le_mul_right m (card_le_univ _))

def degree_bound_polynomial_unit_cancellation (h D : ℕ) (vr : C → Fin r) (n : G → C → ℕ) : search_witness :=
  Finsupp.single 0 (h : ℤ) + ∑ g, ∑ c, Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)

lemma partial_sum_equals_h_plus_difference (h : ℕ) (vr : C → Fin r) (n : G → C → ℕ) (j : Fin r) :
    ∑ k ∈ range (j + 1), degree_bound_polynomial_unit_cancellation h D vr n k = h + partial_sum_by_rank vr n j - partial_sum_by_rank vr (fun (_ : G) _ => D) j := by
  have one : ∀ (i : ℕ) (a : ℤ), ∑ k ∈ range (j + 1), Finsupp.single i a k = if i ≤ j then a else 0 :=
    fun i a => by simp [Finsupp.single_apply]
  simp only [degree_bound_polynomial_unit_cancellation, Finsupp.add_apply, sum_add_distrib, Finsupp.finsetSum_apply]
  rw [one, ite_eq_left (Nat.zero_le _), sum_comm, add_sub_assoc]
  congr 1
  simp only [partial_sum_by_rank, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm, sum_filter]
  exact sum_congr rfl fun c _ => by rw [one]; rfl

lemma full_sum_equals_h_plus_difference_at_last (h : ℕ) (vr : C → Fin (r + 1)) (n : G → C → ℕ) :
    step_integral (degree_bound_polynomial_unit_cancellation h D vr n) = h + partial_sum_by_rank vr n (.last r) - partial_sum_by_rank vr (fun (_ : G) _ => D) (.last r) := by
  rw [← partial_sum_equals_h_plus_difference, step_integral]
  refine Finsupp.sum_of_support_subset _ (fun k hk => ?_) _ fun _ _ => rfl
  by_contra hk'
  have transition_matrix_existence : r + 1 ≤ k := by simpa using hk'
  have : ∀ c, (vr c : ℕ) ≠ k := fun c => ((vr c).2.trans_le transition_matrix_existence).ne
  have h0 : 0 ≠ k := by omega
  simp [degree_bound_polynomial_unit_cancellation, this, h0] at hk

lemma iff_pseudorandom_weight_compression (vr : C → Fin r) (n : G → C → ℕ) : partial_sum_bound_circuit_complexity_encoding H r (degree_bound_polynomial_unit_cancellation (H 0) D vr n) ↔ parameter_conditions H D vr n := by
  refine ⟨fun h j => ?_, fun h j hj => ?_⟩
  · have := h j j.2
    rw [partial_sum_equals_h_plus_difference] at this; omega
  · have := h ⟨j, hj⟩
    have e := partial_sum_equals_h_plus_difference (D := D) (H 0) vr n ⟨j, hj⟩
    simp only at this e
    rw [e]; omega

lemma product_of_singles_is_single_of_sum_prod {X : Type} (S : Finset X) (e : X → search_witness) (z : X → ℤ) :
    ∏ x ∈ S, (AddMonoidAlgebra.single (e x) (z x) : nnreal_weighted_index) = AddMonoidAlgebra.single (∑ x ∈ S, e x) (∏ x ∈ S, z x) := by
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [prod_insert ha, sum_insert ha, prod_insert ha, ih, AddMonoidAlgebra.single_mul_single]

lemma scaled_product_equals_rational_expression (hH : H r = H 0) (vr : C → Fin (r + 1)) (n : G → C → ℕ) (z : G → C → ℤ) :
    2 ^ H 0 * eval_with_bound H (r + 1) (single_element_monomial (Finsupp.single 0 (H 0)) *
      ∏ g, ∏ c, AddMonoidAlgebra.single (Finsupp.single (vr c : ℕ) ((n g c : ℤ) - D)) (z g c)) =
      (((∏ g, ∏ c, z g c) * action_2 H D vr n : ℤ) : ℚ) := by
  simp only [product_of_singles_is_single_of_sum_prod, single_element_monomial, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [eval_with_bound, eval_single_circuit_complexity_encoding]
  change _ * (if partial_sum_bound_circuit_complexity_encoding H (r + 1) (degree_bound_polynomial_unit_cancellation (H 0) D vr n) then _ * (2 : ℚ) ^ (-step_integral (degree_bound_polynomial_unit_cancellation (H 0) D vr n)) else 0) = _
  rw [iff_pseudorandom_weight_compression, action_2, full_sum_equals_h_plus_difference_at_last]
  split_ifs with hw
  · have := (hw (.last r)).2
    rw [Fin.val_last, hH] at this
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_le_add_left this)
    rw [hq, Nat.add_sub_cancel_left, mul_left_comm, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
    push_cast
    rw [← zpow_natCast]
    congr 2; ring
  · simp

end
end entropy_decomposition_determinant.circuit_complexity_encoding.polynomial_eval_degree
