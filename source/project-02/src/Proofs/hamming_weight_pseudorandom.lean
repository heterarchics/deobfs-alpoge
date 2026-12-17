module

public import Proofs.poly_circuit_encoding

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.polynomial_eval_degree
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T w n : ℕ}

lemma hamming_weight_lt_is_pseudorandom [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_single_coord (a · i)) (c : ℕ) :
    expressible_by_small_circuit (5 * w + 1) fun x => is_unit_of_is_unit_submodule (fin_function_fin_equiv_combinatorics (a x) < c) := by
  by_cases hc : c < 2 ^ w
  · refine measurable_congr_circuit_complexity_encoding (decomposition_data_ball_containment_transcendence.h_sum_indicator_eq.lexicographic_order_comparison w ha (fun i => depends_on_single_coord.const (inv_fun_decode w c i)) (depends_on_single_coord.const 0) (depends_on_single_coord.const 1)) fun x => ?_
    simp [encode_decode_roundtrip_combinatorics hc]
  · exact measurable_congr_circuit_complexity_encoding constant_one_is_low_complexity fun x => indicator_of_true ((encode_lt_two_pow _).trans_le (not_lt.1 hc))

lemma hamming_weight_ge_is_pseudorandom [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_single_coord (a · i)) (c : ℕ) :
    expressible_by_small_circuit (5 * w + 1) fun x => is_unit_of_is_unit_submodule (c ≤ fin_function_fin_equiv_combinatorics (a x)) := by
  by_cases hc : c < 2 ^ w
  · refine measurable_congr_circuit_complexity_encoding (decomposition_data_ball_containment_transcendence.h_sum_indicator_eq.lexicographic_order_comparison w ha (fun i => depends_on_single_coord.const (inv_fun_decode w c i)) (depends_on_single_coord.const 0) (depends_on_single_coord.const 0)) fun x => ?_
    simp [encode_decode_roundtrip_combinatorics hc]
  · refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_ternary_op (depends_on_single_coord.const 0) (depends_on_single_coord.const 0) (depends_on_single_coord.const 0) fun _ _ _ => False) (by omega))
      fun x => prop_to_field_indicator_iff (iff_false_intro fun h => hc (h.trans_lt (encode_lt_two_pow _)))

lemma hamming_weight_interval_is_pseudorandom [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_single_coord (a · i)) (h off H : ℕ) :
    expressible_by_small_circuit (10 * w + 2) fun x => is_unit_of_is_unit_submodule (off < h + fin_function_fin_equiv_combinatorics (a x) ∧ h + fin_function_fin_equiv_combinatorics (a x) ≤ H + off) :=
  (measurable_and (hamming_weight_ge_is_pseudorandom ha (off + 1 - h)) (hamming_weight_lt_is_pseudorandom ha (H + off + 1 - h))).mono (by omega)
    fun x => prop_to_field_indicator_iff (by omega)

omit [Val] in
lemma sum_product_indicator_eq_pow_two (m : ℕ) : ∑ z : Fin n → F, ∏ k : Fin n, (is_unit_of_is_unit_submodule (is_unit_of_is_unit_submodule (k.1 < m) = (0 : F) → z k = 0) : nnreal_weighted_index) =
    2 ^ min n m := by
  have one : ∀ k : ℕ, ∑ y : F, (is_unit_of_is_unit_submodule (is_unit_of_is_unit_submodule (k < m) = (0 : F) → y = 0) : nnreal_weighted_index) = if k < m then 2 else 1 := fun k => by
    rw [show (univ : Finset F) = {0, 1} from rfl]
    by_cases h : k < m <;> simp [h, one_add_one_eq_two]
  rw [sum_prod_distrib_finite fun (k : Fin n) (y : F) => (is_unit_of_is_unit_submodule (is_unit_of_is_unit_submodule (k.1 < m) = (0 : F) → y = 0) : nnreal_weighted_index)]
  simp only [one]
  rw [Fin.prod_univ_eq_prod_range (fun k => if k < m then (2 : nnreal_weighted_index) else 1), prod_ite, prod_const_one, mul_one,
    prod_const]
  congr 1
  rw [← card_range (min n m)]
  congr 1
  ext k; simp

lemma pow_min_hw_is_pseudorandom [Nonempty ι] {a : (ι → F) → Fin w → F} (ha : ∀ i, depends_on_single_coord (a · i)) (n : ℕ) :
    expressible_by_small_circuit (1003 * (n + w + 1)) fun x => 2 ^ min n (fin_function_fin_equiv_combinatorics (a x)) := by
  have threshold_encoding_bound := poly_lt_check (ι := ι ⊕ Fin n) (o := fun x k => x (.inr k)) (fun i => (ha i).reindex_chain Sum.inl)
    fun _ => depends_on_single_coord.block_to_move _
  have free := measurable_sum_elim (ι := ι ⊕ Fin n) (B := Fin n) (measurable_finprod fun k : Fin n =>
    measurable_ternary_op (depends_on_single_coord.block_to_move (.inl (.inr k))) (depends_on_single_coord.block_to_move (.inr k)) (depends_on_single_coord.block_to_move (.inr k)) fun m z _ => m = 0 → z = 0)
  refine (measurable_sum_elim (threshold_encoding_bound.mul free)).mono (by simp; omega) fun x => ?_
  rw [← sum_product_indicator_eq_pow_two, ← sum_ite_eq_right (fun k : Fin n => (is_unit_of_is_unit_submodule (k.1 < fin_function_fin_equiv_combinatorics (a x)) : F))
    fun o => ∑ z : Fin n → F, ∏ k, (is_unit_of_is_unit_submodule (o k = 0 → z k = 0) : nnreal_weighted_index)]
  exact sum_congr rfl fun o _ => congrArg (· * _) (prop_to_field_indicator_iff funext_iff.symm)

omit [Val] in
lemma hamming_weight_drop_prefix (z : Fin (T + w) → F) : fin_function_fin_equiv_combinatorics (fun k => z (Fin.natAdd T k)) = fin_function_fin_equiv_combinatorics z / 2 ^ T := by
  have e : fin_function_fin_equiv_combinatorics z = fin_function_fin_equiv_combinatorics (fun k => z (Fin.castAdd w k)) + 2 ^ T * fin_function_fin_equiv_combinatorics fun k => z (Fin.natAdd T k) := by
    simp only [encode_eq_sum, Fin.sum_univ_add, mul_sum, Fin.val_castAdd, Fin.val_natAdd, pow_add]
    congr 1; exact sum_congr rfl fun i _ => by ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (encode_lt_two_pow _), zero_add]

lemma exists_pseudorandom_pow_min_offset [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, depends_on_single_coord (a · i))
    (hd : ∀ i, depends_on_single_coord (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ f : (ι → F) → nnreal_weighted_index, expressible_by_small_circuit (1100 * (n + T + w + 1)) f ∧
      ∀ x, fin_function_fin_equiv_combinatorics (a x) ≤ off → f x = 2 ^ min n ((off - fin_function_fin_equiv_combinatorics (a x) + fin_function_fin_equiv_combinatorics (ad x)) / 2 ^ T) := by
  let B := Bool × Fin (T + w)
  have v : ∀ t, depends_on_single_coord fun x : ι ⊕ B → F => x (.inr t) := fun t => depends_on_single_coord.block_to_move _
  have sum_k_n_le_F_R := linear_combination_witness (T + w) (ι := ι ⊕ B) (a := fun _ => inv_fun_decode (T + w) off)
    (b := fun x => pad_to_width (T + w) (ad fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => depends_on_single_coord.const _) (pad_preserves_polynomial_bound fun i => (hd i).reindex_chain Sum.inl) (fun _ => v _) (depends_on_single_coord.const 0)
  have sc_growth_lower_bound := linear_combination_witness (T + w) (ι := ι ⊕ B) (a := fun x k => x (.inr (true, k)))
    (b := fun x => pad_to_width (T + w) (a fun j => x (.inl j))) (c := fun x k => x (.inr (false, k)))
    (fun _ => v _) (pad_preserves_polynomial_bound fun i => (ha i).reindex_chain Sum.inl) (fun _ => v _) (depends_on_single_coord.const 0)
  have pow := pow_min_hw_is_pseudorandom (ι := ι ⊕ B) (a := fun x k => x (.inr (true, Fin.natAdd T k))) (fun _ => v _) n
  refine ⟨_, degree_monotone_circuit_complexity_encoding (measurable_sum_elim ((measurable_and sum_k_n_le_F_R sc_growth_lower_bound).mul pow)) (by simp [B]; omega), fun x hx => ?_⟩
  have sigma_tendsto_at_top : off + fin_function_fin_equiv_combinatorics (ad x) < 2 ^ (T + w) := by
    have := encode_lt_two_pow (ad x)
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos T)
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_lt (Nat.two_pow_pos w)
    rw [pow_add, hp, hq]; nlinarith [Nat.zero_le (p * q)]
  let b₀ : B → F := fun t => inv_fun_decode (T + w) (cond t.1 (off - fin_function_fin_equiv_combinatorics (a x) + fin_function_fin_equiv_combinatorics (ad x)) (off + fin_function_fin_equiv_combinatorics (ad x))) t.2
  have h0 : fin_function_fin_equiv_combinatorics (fun k => b₀ (false, k)) = off + fin_function_fin_equiv_combinatorics (ad x) := encode_decode_roundtrip_combinatorics sigma_tendsto_at_top
  have h1 : fin_function_fin_equiv_combinatorics (fun k => b₀ (true, k)) = off - fin_function_fin_equiv_combinatorics (a x) + fin_function_fin_equiv_combinatorics (ad x) :=
    encode_decode_roundtrip_combinatorics (k := off - fin_function_fin_equiv_combinatorics (a x) + fin_function_fin_equiv_combinatorics (ad x)) (by omega)
  simp only [Sum.elim_inl, Sum.elim_inr, pad_preserves_encoding (Nat.le_add_right T w), pad_preserves_encoding (Nat.le_add_left w T),
    encode_decode_roundtrip_combinatorics (show off < 2 ^ (T + w) by omega), ZMod.val_zero, add_zero]
  rw [← h1, ← hamming_weight_drop_prefix, ← sum_ite_eq_right b₀ fun b => (2 : nnreal_weighted_index) ^ min n (fin_function_fin_equiv_combinatorics fun k => b (true, Fin.natAdd T k))]
  refine sum_congr rfl fun b _ => congrArg (· * _) (prop_to_field_indicator_iff ?_)
  change fin_function_fin_equiv_combinatorics (fun k => b (false, k)) = off + fin_function_fin_equiv_combinatorics (ad x) ∧
    fin_function_fin_equiv_combinatorics (fun k => b (false, k)) = fin_function_fin_equiv_combinatorics (fun k => b (true, k)) + fin_function_fin_equiv_combinatorics (a x) ↔ _
  refine ⟨fun h => funext ?_, ?_⟩
  · rintro ⟨_ | _, k⟩
    · exact congrFun (encode_injective_circuit_complexity_encoding_2 h.1) k
    · exact congrFun (encode_injective_circuit_complexity_encoding_2 (show fin_function_fin_equiv_combinatorics (fun k => b (true, k)) = off - fin_function_fin_equiv_combinatorics (a x) + fin_function_fin_equiv_combinatorics (ad x) by omega)) k
  · rintro rfl
    omega

omit [Val] in
lemma sum_div_range_eq {N : ℕ} (hN : 0 < N) (q : ℕ) : ∑ g ∈ range N, (q + g) / N = q := by
  induction q with
  | zero => exact sum_eq_zero fun g hg => by simpa using Or.inr (mem_range.1 hg)
  | succ q ih =>
    have h1 := sum_range_succ (fun g => (q + g) / N) N
    have h2 := sum_range_succ' (fun g => (q + g) / N) N
    simp only [Nat.add_div_right _ hN, add_zero, ih] at h1 h2
    have : ∀ g, q + 1 + g = q + (g + 1) := fun g => by omega
    simp only [this]; omega

omit [Val] in
lemma weight_nnratio_sum {q : ℕ} (hq : q ≤ n * 2 ^ T) : ∑ g : bool_vec T, min n ((q + fin_function_fin_equiv_combinatorics g) / 2 ^ T) = q := by
  have h : ∀ g : bool_vec T, min n ((q + fin_function_fin_equiv_combinatorics g) / 2 ^ T) = (q + fin_function_fin_equiv_combinatorics g) / 2 ^ T := fun g => by
    refine min_eq_right (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).2 ?_))
    have := encode_lt_two_pow g
    rw [Nat.succ_mul]; omega
  simp only [h]
  refine Eq.trans ?_ (sum_div_range_eq (Nat.two_pow_pos T) q)
  rw [← Fin.sum_univ_eq_sum_range fun g => (q + g) / 2 ^ T]
  exact Fintype.sum_equiv (finFunctionFinEquiv (m := 2)) _ _ fun _ => rfl

lemma exists_pseudorandom_pow_diff_offset [Nonempty ι] {a : (ι → F) → Fin w → F} {ad : (ι → F) → Fin T → F} (ha : ∀ i, depends_on_single_coord (a · i))
    (hd : ∀ i, depends_on_single_coord (ad · i)) (n : ℕ) {off : ℕ} (hoff : off < 2 ^ w) :
    ∃ Θ : (bool_vec T → ι → F) → nnreal_weighted_index, expressible_by_small_shifted_circuit (1100 * (n + T + w + 1)) Θ ∧ ∀ x S, (∀ g, ad (x g) = g) →
      (∀ g, fin_function_fin_equiv_combinatorics (a (x g)) = S) → S ≤ off → off ≤ S + n * 2 ^ T → Θ x = 2 ^ (off - S) := by
  obtain ⟨f, hf, e⟩ := exists_pseudorandom_pow_min_offset ha hd n hoff
  refine ⟨_, frobenius_power_apply.loc hf, fun x S h1 h2 h3 h4 => ?_⟩
  rw [prod_congr rfl fun g _ => e (x g) (h2 g ▸ h3), prod_pow_eq_pow_sum]
  simp only [h1, h2]
  rw [weight_nnratio_sum (by omega)]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.polynomial_eval_degree
