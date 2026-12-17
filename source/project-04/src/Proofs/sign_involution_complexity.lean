module

public import Proofs.circuit_complexity_encoding_10

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι κ J coproduct_type Kv : Type} [Fintype ι] [Fintype κ] [Fintype J] [Fintype coproduct_type] [Fintype Kv] {s s' : ℕ}
def sign_of_bool (u f : F) : main_structure_valuation_derivation_bounds_2 := if u = 1 then ite_one_zero (f = 1) else if f = 1 then -1 else 1
lemma involution_sign_cancellation {α : Type} {P : α → Prop} {f : α → α} {W : α → main_structure_valuation_derivation_bounds_2} (e : ∀ a, f (f a) = a) (h : ∀ a, P a → P (f a))
    (w : ∀ a, P a → W (f a) = -W a) (a) : W a * ite_one_zero (P a) + W (f a) * ite_one_zero (P (f a)) = 0 := by
  rw [propext (⟨fun o => e a ▸ h _ o, h a⟩ : P (f a) ↔ P a)]
  by_cases q : P a <;> simp [q, w]
lemma singleton_support_sum {A : Type} [Fintype A] {p : A → Prop} {q : Prop} {W : A → main_structure_valuation_derivation_bounds_2} (a : A) (w : W a = 1)
    (h : ∀ b, p b ↔ b = a ∧ q) : ∑ b, W b * ite_one_zero (p b) = ite_one_zero q := by
  simp only [h, ← prop_to_field_indicator_mul, mul_left_comm (W _), sum_ite_eq_right, w, one_mul]
lemma decompose_function_with_bounded_type {k : ℕ} (left_kernel_of_one_minus_eps : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → main_structure_valuation_derivation_bounds_2)
    (r : J × ((Unit ⊕ coproduct_type) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    expressible_by_small_circuit (card J * (card Kv + 2 * k + 3)) L ∧ (∀ x, is_sign_type_value (L x)) ∧ ∀ x : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F,
      valuation_adic_condition x = ∑ a, L (Sum.elim x a) * valid_construction fun i => Sum.elim x a (r i) := by
  obtain ⟨e, e0⟩ : ∃ e : J ↪ (Fin (k + 1) → F), ∀ j, e j 0 = 0 := by
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := Fin k → F) (by simpa using left_kernel_of_one_minus_eps)
    exact ⟨⟨fun j => Fin.cons 0 (e j), (Fin.cons_right_injective _).comp e.injective⟩, fun _ => rfl⟩
  refine ⟨J × (Kv ⊕ Bool × Fin (k + 1)), inferInstance, _, fun y => y.2.elim (fun t => .inl (y.1, .inl (t.map (fun _ => true) id)))
    fun t => .inr (y.1, t), by simp [mul_add, add_assoc], degree_monotone_circuit_complexity_encoding (expressible_by_small_circuit.mul (measurable_finprod fun j => expressible_by_small_circuit.val (.block_to_move (.inr (j, .inr (false, 0))))
      (.block_to_move (.inr (j, .inr (true, 0)))) (.block_to_move (.inr (j, .inr (true, 0)))) fun u v _ => sign_of_bool 0 (u + v)) (measurable_forall fun j => measurable_and (measurable_forall fun t => measurable_ternary_op (.block_to_move (.inr (j, .inl t)))
      (.block_to_move (.inl (j, .inl (.inl true)))) (.block_to_move (.inl (j, .inr t))) fun u a v => u = a * v) (measurable_forall fun t : Bool × _ =>
      measurable_ternary_op (.block_to_move (.inr (j, .inr t))) (.block_to_move (.inl (j, .inl (.inl true)))) (.block_to_move (.inl (j, .inl (.inl false)))) fun u a r =>
      (a = 0 → u = 0) ∧ (a = 1 → decide (r = 1) = t.1 → u = e j t.2)))) (by simp; linarith),
    fun _ => (is_sign_type_value.finset_prod_x fun _ => by unfold sign_of_bool; tactic_2).mul (is_sign_type_value.ite_one_zero _), fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, valid_construction, mul_assoc, prop_to_field_indicator_mul, valuation_adic_condition, Sum.forall, Sum.map_inl, Sum.map_inr, id, forall_const, Prod.forall]
  generalize hc : (fun j k => x (j, .inl k)) = c
  simp only [congrFun₂ hc]
  have first_coord_increases : ∀ i j, decide (c i (.inl false) = 1) = decide (c j (.inl false) = 1) ↔ c i (.inl false) = c j (.inl false) :=
    fun i j => by generalize c i _ = p, c j _ = q; revert p q; decide
  have ac := fun j => field_element_is_zero_or_one (c j (.inl true))
  by_cases q : ∀ i, c i (.inl true) = 1 → ∃ j, compatible_pair_circuit_complexity_encoding c i j ∧ c i (.inl false) ≠ c j (.inl false)
  · choose! μ hμ using q
    refine (singleton_support_sum (fun y => c y.1 (.inl true) * y.2.elim (fun t => x (y.1, .inr t)) fun t =>
      e (if decide (c y.1 (.inl false) = 1) = t.1 then y.1 else μ y.1) t.2) (by simp [e0, sign_of_bool]) fun a => ⟨?_, ?_⟩).symm
    · rintro ⟨h1, h2⟩
      have m := fun i j (m : compatible_pair_circuit_complexity_encoding c i j) => h2 i j ⟨m.1.trans m.2.1.symm, m.2.2⟩
      have u : ∀ i j, compatible_pair_circuit_complexity_encoding c i j → c i (.inl false) = c j (.inl false) → i = j := fun i j o r => e.injective (funext fun t =>
        (((h1 i).2 _ t).2 o.1 rfl).symm.trans (((m i j o).2 _ t).trans (((h1 j).2 _ t).2 o.2.1 (by rw [r]))))
      refine ⟨funext ?_, fun i o => ⟨_, (hμ i o).1, (hμ i o).2, fun j p => or_iff_not_imp_left.2 fun n =>
        (u _ _ ⟨(hμ i o).1.2.1, p.2.1, fun t => ((hμ i o).1.2.2 t).symm.trans (p.2.2 t)⟩ ?_).symm⟩, fun i j o t => by
        simpa [(h1 _).1, o.1, o.2.1] using (m i j o).1 t⟩
      · rintro ⟨j, t | ⟨b, t⟩⟩
        · exact (h1 j).1 t
        rcases ac j with o | o
        · simp [o, ((h1 j).2 b t).1 o]
        simp only [o, one_mul, Sum.elim_inr]; split_ifs with r
        · exact ((h1 j).2 b t).2 o r
        · exact ((m _ _ (hμ j o).1).2 b t).trans (((h1 _).2 b t).2 (hμ j o).1.2.1 (by have := mt (first_coord_increases _ _).1 (hμ j o).2; grind))
      · have := mt (first_coord_increases _ _).1 (hμ i o).2; have := mt (first_coord_increases _ _).1 (mt (u i j p) (Ne.symm n))
        exact (first_coord_increases _ _).1 (by grind)
    · rintro ⟨rfl, h1, h2⟩
      refine ⟨fun j => ⟨fun _ => rfl, fun b t => ⟨fun o => by simp [o], fun o r => by simp [o, r]⟩⟩, fun i j o => ?_⟩
      rcases ac i with r | r
      · simp [← o.1, r]
      have m : compatible_pair_circuit_complexity_encoding c i j := ⟨r, o.1 ▸ r, o.2⟩
      refine ⟨fun t => by simp [o.1, h2 i j m], fun b t => ?_⟩
      obtain ⟨l, l1, q_times_H1_times_exp_le_H1_pi, H1_pi_plus_terms_le_exp_T⟩ := h1 i r
      rcases H1_pi_plus_terms_le_exp_T j m with rfl | rfl
      · rfl
      have a1 := (H1_pi_plus_terms_le_exp_T _ (hμ i r).1).resolve_left fun p => (hμ i r).2 (by rw [p])
      have a2 := (H1_pi_plus_terms_le_exp_T (μ j) ⟨r, (hμ j m.2.1).1.2.1, fun t => (o.2 t).trans ((hμ j m.2.1).1.2.2 t)⟩).resolve_right
        fun p => (hμ j m.2.1).2 (by rw [p])
      have := mt (first_coord_increases _ _).1 q_times_H1_times_exp_le_H1_pi
      simp only [o.1, a1, a2, Sum.elim_inr]; congr 2; grind
  rw [indicator_of_false fun o => q fun i r => (o.1 i r).imp fun _ o => ⟨o.1, o.2.1⟩]
  push Not at q
  obtain ⟨i, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := q
  let δ : J × (Kv ⊕ Bool × Fin (k + 1)) → F := fun y => ite_one_zero (compatible_pair_circuit_complexity_encoding c i y.1 ∧ y.2 = .inr (!decide (c i (.inl false) = 1), 0))
  have generator_difference : ∀ a, a + δ + δ = a := fun a => by ext; simp [add_assoc, CharTwo.add_self_eq_zero]
  refine (sum_ninvolution (· + δ) (involution_sign_cancellation generator_difference ?_ fun a ⟨h1, h2⟩ => ?_) (fun a _ o => by
    simpa [δ, compatible_pair_circuit_complexity_encoding, choice_I2_lower_bound] using congrFun o (i, .inr (!decide (c i (.inl false) = 1), 0))) (fun _ => mem_univ _) generator_difference).symm
  swap
  · have u : ∀ j, compatible_pair_circuit_complexity_encoding c i j ↔ j = i := fun j => ⟨fun o => e.injective (funext fun t => (((h1 j).2 _ t).2 o.2.1
      (by rw [choice_alpha_exponential_bound j o])).symm.trans (((h2 i j ⟨o.1.trans o.2.1.symm, o.2.2⟩).2 _ t).symm.trans (((h1 i).2 _ t).2 o.1 rfl))),
      by rintro rfl; exact ⟨choice_I2_lower_bound, choice_I2_lower_bound, fun _ => rfl⟩⟩
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ (mem_univ i), ← neg_mul]
    refine congrArg₂ _ ?_ (prod_congr rfl fun j hj => by simp [δ, u, (mem_erase.1 hj).1])
    simp only [Pi.add_apply, δ, u]
    cases decide (c i (.inl false) = 1) <;> rcases field_element_is_zero_or_one (a (i, .inr (false, 0))) with p | p <;>
      rcases field_element_is_zero_or_one (a (i, .inr (true, 0))) with q | q <;> simp [p, q, sign_of_bool, CharTwo.add_self_eq_zero]
  refine fun a ⟨h1, h2⟩ => ⟨fun j => ⟨fun t => by simp [δ, (h1 j).1], fun b t => ⟨fun o => ?_, fun o r => ?_⟩⟩, fun j l o => ?_⟩
  · simp [δ, compatible_pair_circuit_complexity_encoding, o, ((h1 j).2 b t).1 o]
  · rw [Pi.add_apply, ((h1 j).2 b t).2 o r, add_eq_left]
    exact indicator_of_false fun p => by have := (first_coord_increases _ _).2 (choice_alpha_exponential_bound j p.1); grind
  · simp only [Pi.add_apply, δ, compatible_pair_circuit_complexity_encoding, o.1, o.2, (h2 j l o).1, (h2 j l o).2, implies_true, and_self]
lemma decompose_function_without_nonvanishing {k : ℕ} (left_kernel_of_one_minus_eps : card J ≤ 2 ^ k) : ∃ (A : Type) (_ : Fintype A) (L : (_ ⊕ A → F) → main_structure_valuation_derivation_bounds_2)
    (r : J × ((Unit ⊕ coproduct_type) ⊕ Kv ⊕ Bool × Fin (k + 1)) → _ ⊕ A), card A ≤ card J * (card Kv + 2 * k + 2) ∧
    expressible_by_small_circuit (card J * (card Kv + 2 * k + 3)) L ∧ ∀ x : J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F,
      valuation_adic_condition x = ∑ a, L (Sum.elim x a) * valid_construction fun i => Sum.elim x a (r i) :=
  let ⟨A, i, L, r, h1, h2, _, h3⟩ := decompose_function_with_bounded_type left_kernel_of_one_minus_eps
  ⟨A, i, L, r, h1, h2, h3⟩

lemma complexity_bound_for_indicator {σ : ℕ} (h : card J ≤ 2 ^ σ) :
    expressible_by_small_circuit (1000 * card J * (card coproduct_type + card Kv + 1) * (σ + 1) ^ 2) (valid_construction (J := J) (coproduct_type := coproduct_type) (Kv := Kv)) :=
  measurable_congr_circuit_complexity_encoding (tag_value_consistency_decidable_in_bounded_steps _ J coproduct_type Kv σ (fun x j k => x (j, .inl k)) (fun x j k => x (j, .inr k)) h (fun _ _ => .block_to_move _)
    fun _ _ => .block_to_move _) fun x => by simp only [valid_construction, funext_iff]
variable {N k τ v b : ℕ}
lemma complexity_bound_via_parameters_circuit_complexity_encoding (left_kernel_of_one_minus_eps : card J ≤ N) (hN : N ≤ 2 ^ k) (hb : card coproduct_type + card Kv + 2 * k + 4 ≤ b) :
    expressible_by_small_circuit (1002 * (N * b * (k + 1) ^ 2)) (valuation_adic_condition (J := J) (coproduct_type := coproduct_type) (Kv := Kv)) := by
  obtain ⟨A, _, L, ρ, a1, a2, a3⟩ := decompose_function_without_nonvanishing (J := J) (coproduct_type := coproduct_type) (Kv := Kv) (k := k) (by omega)
  have := (card J).zero_le
  have := (Nat.mul_le_mul left_kernel_of_one_minus_eps (show card Kv + 2 * k + 3 ≤ b by omega)).trans (Nat.le_mul_of_pos_right _ (pow_pos k.succ_pos 2))
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_sum_elim (a2.mul (degree_monotone_circuit_complexity_encoding (s' := 1000 * N * b * (k + 1) ^ 2) (measurable_precompose (complexity_bound_for_indicator (left_kernel_of_one_minus_eps.trans hN)) ρ)
    (by gcongr; simp; omega)))) (by linarith)) a3

def gray_code_binary_enumeration {n h : ℕ} (span_decomposition_modular : Fin h → Kv) (z : Bool × Fin n × Kv → F) : main_structure_valuation_derivation_bounds_2 :=
  ite_one_zero (∀ p i, z (true, p, i) = z (false, Tuple.sort (fun q => fin_function_fin_equiv_combinatorics fun b => z (false, q, span_decomposition_modular b)) p, i))
lemma decompose_sorted_symmetry_with_nonvanishing {n h : ℕ} (span_decomposition_modular : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → main_structure_valuation_derivation_bounds_2)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, depends_on_single_coord (r · i)) ∧
    expressible_by_small_circuit (n * (5 * (h + τ) + 3)) L ∧ (∀ x, is_sign_type_value (L x)) ∧
    ∀ z, gray_code_binary_enumeration (n := n + 1) span_decomposition_modular z = ∑ a, L (Sum.elim z a) * valuation_adic_condition (r (Sum.elim z a)) := by
  refine ⟨_, fun x y => y.2.elim (Sum.elim (fun b => cond (b || y.1.1) 1 0) fun t => cond y.1.1 (x (.inr (y.1.2, t)))
    (inv_fun_decode τ y.1.2 t)) fun i => x (.inl (y.1.1, y.1.2, i)), ?_, degree_monotone_circuit_complexity_encoding (measurable_forall fun p : Fin n => expressible_by_small_circuit.concatenated_vector_comparison_circuit_complexity_encoding_2
    (fun b => .block_to_move (.inl (true, p.castSucc, span_decomposition_modular b))) (fun b => .block_to_move (.inl (true, p.succ, span_decomposition_modular b)))
    (fun b => .block_to_move (.inr (p.castSucc, b))) fun b => .block_to_move (.inr (p.succ, b))) (by simp), fun _ => is_sign_type_value.ite_one_zero _, fun z => ?_⟩
  · rintro ⟨⟨_ | _, p⟩, (_ | _) | _⟩ <;> first | exact .block_to_move _ | exact .const _
  have decode_inv_roundtrip : ∀ p : Fin (n + 1), fin_function_fin_equiv_combinatorics (inv_fun_decode τ p) = p := fun p => encode_decode_roundtrip_combinatorics (p.2.trans_le hn)
  have coeffs_in_subring_eventually_holds : ∀ p q : Fin (n + 1), (∀ t, inv_fun_decode τ p t = inv_fun_decode τ q t) ↔ p = q := fun p q =>
    ⟨fun e => Fin.ext (by rw [← decode_inv_roundtrip, funext e, decode_inv_roundtrip]), fun e _ => e ▸ rfl⟩
  have lex : ∀ (f : Fin (n + 1) → ℕ) (σ : Equiv.Perm (Fin (n + 1))), σ = Tuple.sort f ↔ ∀ p : Fin n,
      f (σ p.castSucc) * 2 ^ τ + σ p.castSucc < f (σ p.succ) * 2 ^ τ + σ p.succ := fun f σ => by
    rw [Tuple.eq_sort_iff', Fin.strictMono_iff_lt_succ]
    refine forall_congr' fun p => Prod.Lex.toLex_lt_toLex.trans ?_
    generalize σ p.castSucc = u, σ p.succ = v
    have := u.2; have := v.2
    rcases lt_trichotomy (f u) (f v) with o | o | o
    · simp [o]; nlinarith
    · simp [o]
    · simp [o.ne', o.not_gt]; nlinarith
  simp only [gray_code_binary_enumeration, valuation_adic_condition, prop_to_field_indicator_mul, Sum.elim_inl, Sum.elim_inr, mf_truncation, compatible_pair_circuit_complexity_encoding, Bool.true_or, Bool.false_or, cond_true, true_and,
    forall_const]
  refine (circuit_complexity_encoding.h_sum_indicator_eq.sum_ite_eq_left (fun y => inv_fun_decode τ (Tuple.sort (fun q => fin_function_fin_equiv_combinatorics fun b => z (false, q, span_decomposition_modular b)) y.1) y.2) fun a =>
    ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩).symm
  · choose σ s1 s2 using fun p => show ∃ q : Fin (n + 1), (∀ t, a (p, t) = inv_fun_decode τ q t) ∧ ∀ p', (∀ t, a (p, t) = a (p', t)) → p' = p from by
      obtain ⟨⟨_ | _, q⟩, one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2⟩ := h2 (true, p)
      exacts [⟨q, one_le_I1, fun p' e => by simpa using one_le_Co_choice_cardinality_bounds_2 (true, p') e⟩, absurd rfl three_le_two_pow_I1]
    have e := fun p => h3 (true, p) (false, σ p) (s1 p)
    rw [← (lex _ (.ofBijective σ (Finite.injective_iff_bijective.1 fun p q o => s2 q p fun t => by rw [s1, s1, o]))).2
      (by simpa only [s1, e, decode_inv_roundtrip, Equiv.ofBijective_apply] using h1)]
    exact ⟨funext fun y => s1 _ _, e⟩
  · generalize hσ : Tuple.sort (α := ℕ) _ = σ at h1 h2
    subst h1
    refine ⟨by simpa only [h2, decode_inv_roundtrip] using (lex _ σ).1 hσ.symm, ?_, ?_⟩
    · rintro ⟨_ | _, p⟩
      · exact ⟨(true, σ.symm p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [coeffs_in_subring_eventually_holds, eq_comm (a := p), σ.eq_symm_apply]⟩
      · exact ⟨(false, σ p), by simp, by simp, by rintro ⟨_ | _, q⟩ <;> simp +contextual [coeffs_in_subring_eventually_holds, eq_comm (a := q)]⟩
    · rintro ⟨_ | _, p⟩ ⟨_ | _, q⟩ <;> simp +contextual [coeffs_in_subring_eventually_holds, h2]
lemma decompose_sorted_symmetry_without_nonvanishing {n h : ℕ} (span_decomposition_modular : Fin h → Kv) (hn : n + 1 ≤ 2 ^ τ) [Nonempty Kv] : ∃ (L : (_ ⊕ Fin (n + 1) × Fin τ → F) → main_structure_valuation_derivation_bounds_2)
    (r : (_ ⊕ Fin (n + 1) × Fin τ → F) → (Bool × Fin (n + 1)) × ((Bool ⊕ Fin τ) ⊕ Kv) → F), (∀ i, depends_on_single_coord (r · i)) ∧
    expressible_by_small_circuit (n * (5 * (h + τ) + 3)) L ∧ ∀ z, gray_code_binary_enumeration (n := n + 1) span_decomposition_modular z = ∑ a, L (Sum.elim z a) * valuation_adic_condition (r (Sum.elim z a)) :=
  let ⟨L, r, h1, h2, _, h3⟩ := decompose_sorted_symmetry_with_nonvanishing span_decomposition_modular hn
  ⟨L, r, h1, h2, h3⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding
