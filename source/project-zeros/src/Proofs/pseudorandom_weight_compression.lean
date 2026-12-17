module
public import Proofs.circuit_complexity_encoding_10
import Mathlib.Algebra.Order.Floor.BigOperators

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.polynomial_eval_degree
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T w n : ℕ}

lemma small_value_counting [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_single_coord (a · i)) (c : ℕ) :
    expressible_by_small_circuit (5 * w + 1) fun x => of_submodule (fin_function_fin_equiv_combinatorics (a x) < c) := by
  by_cases hc : c < 2 ^ w
  · exact measurable_congr_circuit_complexity_encoding (h_sum_indicator_eq.vector_comparison_complexity w ha (fun i => depends_on_single_coord.const (inv_fun_decode w c i)) (depends_on_single_coord.const 0) (depends_on_single_coord.const 1))
      fun x => by simp [binary_inverse_left hc]
  · exact measurable_congr_circuit_complexity_encoding constant_one_complexity fun x => positive_eq_one (by have := encoding_bounded_by_power (a x); omega)

lemma large_value_counting [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_single_coord (a · i)) (c : ℕ) :
    expressible_by_small_circuit (5 * w + 1) fun x => of_submodule (c ≤ fin_function_fin_equiv_combinatorics (a x)) := by
  by_cases hc : c < 2 ^ w
  · exact measurable_congr_circuit_complexity_encoding (h_sum_indicator_eq.vector_comparison_complexity w ha (fun i => depends_on_single_coord.const (inv_fun_decode w c i)) (depends_on_single_coord.const 0) (depends_on_single_coord.const 0))
      fun x => by simp [binary_inverse_left hc]
  · exact degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding (measurable_ternary_op (depends_on_single_coord.const 0) (depends_on_single_coord.const 0) (depends_on_single_coord.const 0) fun _ _ _ => False)
      fun x => prop_to_field_indicator_iff (iff_false_intro (by have := encoding_bounded_by_power (a x); omega))) (by omega)

lemma interval_rank_counting [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_single_coord (a · i)) (h off H : ℕ) :
    expressible_by_small_circuit (10 * w + 2) fun x => of_submodule (off < h + fin_function_fin_equiv_combinatorics (a x) ∧ h + fin_function_fin_equiv_combinatorics (a x) ≤ H + off) :=
  degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding (conjunction_measure_additive (large_value_counting ha (off + 1 - h)) (small_value_counting ha (H + off + 1 - h)))
    fun x => prop_to_field_indicator_iff (by omega)) (by omega)

omit [Val] in
lemma indicator_product_sum (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (of_submodule (of_submodule (k.1 < m) = (0 : F) → z k = 0) : valuation_and_derivative_properties) =
    2 ^ min n m := by
  refine (sum_prod_distrib_finite (X := fun _ => F)
    fun (k : Fin n) (y : F) => (of_submodule (of_submodule (k.1 < m) = (0 : F) → y = 0) : valuation_and_derivative_properties)).trans ?_
  have h (k : Fin n) :
      ∑ y : F, (of_submodule (of_submodule (k.1 < m) = (0 : F) → y = 0) : valuation_and_derivative_properties) = if k.1 < m then 2 else 1 := by
    by_cases hk : k.1 < m <;> simp [hk, of_submodule, ZMod]
  simp_rw [h, prod_ite, prod_const_one, mul_one, prod_const, Fin.card_filter_val_lt]

lemma power_of_min_n_bound [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_single_coord (a · i)) (n : ℕ) :
    expressible_by_small_circuit (1003 * (n + w + 1)) fun x => 2 ^ min n (fin_function_fin_equiv_combinatorics (a x)) := by
  have h1 : expressible_by_small_circuit (1000 * (n + w + 1)) fun y : ι ⊕ (Fin n ⊕ Fin n) → F =>
      of_submodule (∀ j, y (.inr (.inl j)) = of_submodule (j.1 < fin_function_fin_equiv_combinatorics fun i => a (fun k => y (.inl k)) i)) :=
    comparison_decoding_complexity (fun i => (ha i).reindex_2 Sum.inl) fun j => depends_on_single_coord.block_to_move _
  have h2 : expressible_by_small_circuit (Fintype.card (Fin n) * 1) fun y : ι ⊕ (Fin n ⊕ Fin n) → F =>
      of_submodule (∀ k, y (.inr (.inl k)) = 0 → y (.inr (.inr k)) = 0) :=
    universal_quantifier_measure_bound fun k => measurable_ternary_op (depends_on_single_coord.block_to_move _) (depends_on_single_coord.block_to_move _) (depends_on_single_coord.const 0) fun p q _ => p = 0 → q = 0
  refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding (measurable_sum_elim (conjunction_measure_additive h1 h2)) fun x => ?_) (by simp; omega)
  have e (o : Fin n → F) : (of_submodule (∀ j, o j = of_submodule (j.1 < fin_function_fin_equiv_combinatorics (a x))) : valuation_and_derivative_properties) =
      of_submodule (o = fun j => of_submodule (j.1 < fin_function_fin_equiv_combinatorics (a x))) := prop_to_field_indicator_iff funext_iff.symm
  rw [sum_split_sum_type_circuit_complexity_encoding_2, ← indicator_product_sum (fin_function_fin_equiv_combinatorics (a x))]
  simp only [Sum.elim_inl, Sum.elim_inr, ← prop_to_field_indicator_mul, ← mul_sum]
  eta_reduce
  simp only [e, indicator_delta_right, indicator_prod_eq_forall]

omit [Val] in
lemma shift_tail_evaluation_divides (z : Fin (T + w) → F) : fin_function_fin_equiv_combinatorics (fun k => z (Fin.natAdd T k)) = fin_function_fin_equiv_combinatorics z / 2 ^ T := by
  have hl := encoding_bounded_by_power fun i : Fin T => z (Fin.castAdd w i)
  rw [encode_eq_sum] at hl
  rw [encode_eq_sum z, Fin.sum_univ_add, encode_eq_sum]
  simp_rw [Fin.val_natAdd, pow_add, ← mul_assoc, mul_right_comm _ (2 ^ T), ← sum_mul]
  rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by simpa using hl), zero_add]

private lemma product_of_bounded_functions_pseudorandom_weight_compression {s s' : ℕ} {Φ Ψ : (ι → F) → valuation_and_derivative_properties} (h : expressible_by_small_circuit s Φ) (h' : expressible_by_small_circuit s' Ψ) :
    expressible_by_small_circuit (s + s') fun x => Φ x * Ψ x :=
  expressible_by_small_circuit.mono (expressible_by_small_circuit.prod_complexity (J := Bool) (s := fun t => if t then s else s')
    (Φ := fun t => if t then Φ else Ψ) fun t => by cases t <;> assumption) (by simp) fun x => by simp

lemma combined_slices_with_offset_bound [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, depends_on_single_coord (a · i))
    (hd : ∀ i, depends_on_single_coord (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → valuation_and_derivative_properties, expressible_by_small_circuit (1100 * (n + T + w + 1)) f ∧
      ∀ x, fin_function_fin_equiv_combinatorics (a x) ≤ off → f x = 2 ^ min n ((off - fin_function_fin_equiv_combinatorics (a x) + fin_function_fin_equiv_combinatorics (ad x)) / 2 ^ T) := by
  let c (y : ι ⊕ Bool × Fin (T + w) → F) (i : Fin (T + w)) := y (.inr (false, i))
  let q (y : ι ⊕ Bool × Fin (T + w) → F) (i : Fin (T + w)) := y (.inr (true, i))
  let a' (y : ι ⊕ Bool × Fin (T + w) → F) := a fun j => y (.inl j)
  let mem_A_j_div_mem_A_j (y : ι ⊕ Bool × Fin (T + w) → F) := ad fun j => y (.inl j)
  have hA := field_element_equality_decoding (T + w) (a := fun _ => inv_fun_decode (T + w) off) (b := fun y => box_expand (T + w) (mem_A_j_div_mem_A_j y))
    (c := c) (fun _ => depends_on_single_coord.const _) (pad_preserves_bounded fun i => (hd i).reindex_2 Sum.inl) (fun _ => depends_on_single_coord.block_to_move _) (depends_on_single_coord.const 0)
  have hB := field_element_equality_decoding (T + w) (a := q) (b := fun y => box_expand (T + w) (a' y)) (c := c)
    (fun _ => depends_on_single_coord.block_to_move _) (pad_preserves_bounded fun i => (ha i).reindex_2 Sum.inl) (fun _ => depends_on_single_coord.block_to_move _) (depends_on_single_coord.const 0)
  have hP := power_of_min_n_bound (a := fun y k => q y (Fin.natAdd T k)) (fun _ => depends_on_single_coord.block_to_move _) n
  refine ⟨_, degree_monotone_circuit_complexity_encoding (measurable_sum_elim (product_of_bounded_functions_pseudorandom_weight_compression (conjunction_measure_additive hA hB) hP)) (by simp; omega), fun x hx => ?_⟩
  have hT : 2 ^ w + 2 ^ T ≤ 2 ^ (T + w) + 1 := by
    rw [pow_add]; nlinarith [Nat.one_le_two_pow (n := T), Nat.one_le_two_pow (n := w)]
  have hX : off + fin_function_fin_equiv_combinatorics (ad x) < 2 ^ (T + w) := by have := encoding_bounded_by_power (ad x); omega
  set b₀ : Bool × Fin (T + w) → F :=
    fun p => inv_fun_decode (T + w) (if p.1 then off + fin_function_fin_equiv_combinatorics (ad x) - fin_function_fin_equiv_combinatorics (a x) else off + fin_function_fin_equiv_combinatorics (ad x)) p.2
  have key (b : Bool × Fin (T + w) → F) : (fin_function_fin_equiv_combinatorics (fun i => b (false, i)) = off + fin_function_fin_equiv_combinatorics (ad x) ∧
      fin_function_fin_equiv_combinatorics (fun i => b (false, i)) = fin_function_fin_equiv_combinatorics (fun i => b (true, i)) + fin_function_fin_equiv_combinatorics (a x)) ↔ b = b₀ := by
    simp only [b₀, funext_iff, Prod.forall, Bool.forall_bool, ↓reduceIte, Bool.false_eq_true]
    refine ⟨fun ⟨h1, h2⟩ => ⟨congrFun (encode_injective_circuit_complexity_encoding_4 h1), congrFun (encode_injective_circuit_complexity_encoding_4 (by omega))⟩, fun ⟨h1, h2⟩ => ?_⟩
    rw [funext h1, funext h2, binary_inverse_left hX, binary_inverse_left (by omega)]
    omega
  have ho : off < 2 ^ (T + w) := hoff.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  simp only [Sum.elim_inl, Sum.elim_inr, c, q, a', mem_A_j_div_mem_A_j, encode_pad_preserves (Nat.le_add_left _ _),
    encode_pad_preserves (Nat.le_add_right _ _), binary_inverse_left ho, ZMod.val_zero, add_zero]
  eta_reduce
  simp only [key, indicator_delta_right, b₀, ↓reduceIte]
  rw [shift_tail_evaluation_divides, binary_inverse_left (by omega)]
  congr 3
  omega

omit [Val] in
lemma sum_of_quotients_equals_quotient {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  exact_mod_cast Int.sum_range_add_ediv (q : ℤ) hN

omit [Val] in
lemma sum_min_division_identity {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : bool_vec T, min n ((q + fin_function_fin_equiv_combinatorics g) / 2 ^ T) = q := by
  have h2 : 0 < 2 ^ T := by positivity
  have (g : bool_vec T) : min n ((q + fin_function_fin_equiv_combinatorics g) / 2 ^ T) = (q + fin_function_fin_equiv_combinatorics g) / 2 ^ T :=
    min_eq_right (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul h2).2 (by have := encoding_bounded_by_power g; nlinarith)))
  simp_rw [this]
  conv_rhs => rw [← sum_of_quotients_equals_quotient h2 q, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun _ => rfl

lemma existence_of_bounded_function_from_slices [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, depends_on_single_coord (a · i))
    (hd : ∀ i, depends_on_single_coord (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (bool_vec T → ι → F) → valuation_and_derivative_properties, expressible_by_small_shifted_circuit (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, fin_function_fin_equiv_combinatorics (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, hfx⟩ := combined_slices_with_offset_bound ha hd n hoff
  refine ⟨_, complexity_class_axioms_instance.loc (T := T) hf, fun x S hx hS hSo h_sqrt_bound_14 => ?_⟩
  simp only [fun g => hfx (x g) ((hS g).trans_le hSo), hS, hx, prod_pow_eq_pow_sum]
  rw [sum_min_division_identity (by omega)]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.polynomial_eval_degree
