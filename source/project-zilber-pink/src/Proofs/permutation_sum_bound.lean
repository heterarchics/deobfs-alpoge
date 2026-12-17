module

public import Proofs.circuit_complexity_encoding_9
import Proofs.circuit_complexity_encoding_8

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent

private lemma mapped_subspace_bound {m M : ℕ} (u w : Fin m → ℕ) (hu : ∀ i, u i ≤ M)
    (h : ∀ i j : Fin m, i.val < j.val → u i ≤ w j) : ∑ i, u i ≤ ∑ i, w i + M := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := w)]
    have := Finset.sum_le_sum (s := univ) fun (i : Fin m) _ => h i.castSucc i.succ (by simp)
    linarith [hu (Fin.last m)]

lemma injective_pairing_sum_bound (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  let e := Fintype.equivFin A
  refine ⟨fun p => (finProdFinEquiv (e p.1, Fintype.equivFin C p.2) : ℕ), Fin.val_injective.comp
    (finProdFinEquiv.injective.comp (e.injective.prodMap (Fintype.equivFin C).injective)),
    fun v M hM boolean_component_weight c => ?_⟩
  have key : ∀ c', ∑ a, v (a, c) ≤ ∑ a, v (a, c') + M := fun c' => by
    rw [← e.symm.sum_comp, ← e.symm.sum_comp]
    refine mapped_subspace_bound _ _ (fun _ => hM _) fun i j hij => boolean_component_weight _ _ ?_
    show _ + card C * (e (e.symm i)).val < _ + card C * (e (e.symm j)).val
    simp only [Equiv.apply_symm_apply]
    nlinarith [(Fintype.equivFin C c).2,
      Nat.mul_le_mul_left (card C) (show i.val + 1 ≤ j.val by omega)]
  simpa [sum_add_distrib, Fintype.sum_prod_type_right] using
    sum_le_sum fun c' (_ : c' ∈ univ) => key c'

lemma bracket_structure.gray_code_list_alt {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv]
    {h τ : ℕ} (period_domain_implies_product_expansion : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q →
      approx_norm (fun b => x (σ x p, period_domain_implies_product_expansion b)) ≤ approx_norm fun b => x (σ x q, period_domain_implies_product_expansion b)) ∧
    bracket_structure (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2))
      fun x (p : I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, hn1⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I hn1
  let key : (I × Kv → F) → Fin (n + 1) → ℕ := fun x q => approx_norm fun b => x (o q, period_domain_implies_product_expansion b)
  refine ⟨fun x => o.toEquiv.permCongr (Tuple.sort (key x)), fun x p q hpq =>
    Tuple.monotone_sort (key x) (o.symm.lt_iff_lt.2 hpq).le, ?_⟩
  obtain ⟨L, r, hr, hL, hS⟩ := existence_of_decomposition_circuit_complexity_encoding (τ := τ) period_domain_implies_product_expansion (n := n) (by omega)
  have hN : expressible_by_small_circuit _ (gray_code_binary_enumeration (n := n + 1) period_domain_implies_product_expansion) := measurable_congr_circuit_complexity_encoding (measurable_sum_elim (hL.mul ((complexity_bound_N_b (N := 2 * card I)
    (b := card Kv + 3 * τ + 4) (by simp [hn1]) hn (by simp only [Fintype.card_fin]; omega)).comp
      hr))) hS
  let rr : Bool × Fin (n + 1) × Kv → (I × Kv) ⊕ (I × Kv) := fun j =>
    bif j.1 then .inr (o j.2.1, j.2.2) else .inl (o j.2.1, j.2.2)
  refine (reindex_preserves_measure hN rr).mono ?_ fun x => prop_to_field_indicator_iff ?_
  · simp only [Fintype.card_prod, Fintype.card_fin, hn1, Nat.succ_eq_add_one]
    have key : 6 * τ + 5 * h + 3 + 2004 * (card Kv + 3 * τ + 4) ≤
      3000 * (card Kv + 3 * τ + h + 4) := by omega
    nlinarith [Nat.mul_le_mul_left (n + 1) (Nat.mul_le_mul_right ((τ + 1) ^ 2) key),
      Nat.mul_le_mul_left ((n + 1) * (6 * τ + 5 * h + 3)) (Nat.one_le_pow 2 (τ + 1) (by omega))]
  · simp only [funext_iff, Prod.forall, rr, cond_true, cond_false]
    exact ⟨fun h a b => by simpa [Equiv.permCongr_apply, key] using h (o.symm a) b,
      fun h p i => by simpa [Equiv.permCongr_apply, key] using h (o p) i⟩

lemma bracket_structure.permutation_sum_and_complexity_bound {A C I right_divisibility bounded_by_s_class : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype right_divisibility]
    [Fintype bounded_by_s_class] {N q τ : ℕ} (swap_flag : A × C ≃ I) (ac : bounded_by_s_class ↪ right_divisibility) (h1 : card I * card right_divisibility ≤ N)
    (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × right_divisibility → F) → Equiv.Perm I, (∀ (x : I × right_divisibility → F) (c : C),
      card C * ∑ a : A, wt (fun s => x (σ x (swap_flag (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s => x (p, ac s)) + card C * card bounded_by_s_class) ∧
      bracket_structure (N * q ^ 20) fun x (p : I × right_divisibility) => x (σ x p.1, p.2) := by
  by_cases hE : IsEmpty (I × right_divisibility)
  · refine ⟨fun _ => 1, fun x c => ?_, measurable_congr_circuit_complexity_encoding constant_one_complexity fun _ => positive_eq_one (Subsingleton.elim _ _)⟩
    rcases isEmpty_or_nonempty A with hA | ⟨⟨a⟩⟩
    · simp
    · haveI : IsEmpty bounded_by_s_class := ⟨fun s => hE.false (swap_flag (a, c), ac s)⟩
      simp [wt]
  obtain ⟨⟨i0, height_zero_real⟩⟩ := not_isEmpty_iff.1 hE
  haveI : Nonempty I := ⟨i0⟩
  haveI : Nonempty right_divisibility := ⟨height_zero_real⟩
  have hI := Fintype.card_pos (α := I)
  have hR := Fintype.card_pos (α := right_divisibility)
  have h_smooth_number_bound : card bounded_by_s_class ≤ card right_divisibility := Fintype.card_le_of_embedding ac
  have hIR := Nat.le_mul_of_pos_left (card right_divisibility) hI
  have hRI := Nat.le_mul_of_pos_right (card I) hR
  have hτ : 1 ≤ τ := Nat.one_le_iff_ne_zero.2 fun h => by rw [h, pow_zero] at h2; omega
  have hw : ∀ (x : I × right_divisibility → F) p, wt (fun s => x (p, ac s)) < 2 ^ τ := fun x p =>
    ((card_filter_le _ _).trans_eq card_univ).trans_lt (by omega)
  have boolean_component_weight : ∀ b : bounded_by_s_class → F, ∑ s, approx_norm (pad_prefix τ fun _ : Fin 1 => b s) = wt b := fun b => by
    rw [wt, card_filter]
    refine sum_congr rfl fun s _ => ?_
    rw [encode_pad_preserves hτ, encode_eq_sum, Fin.sum_univ_one]
    generalize b s = f; revert f; decide
  let g1 : (I × right_divisibility → F) → I × (right_divisibility ⊕ Fin τ) → F := fun x p =>
    p.2.elim (fun r => x (p.1, r)) fun t => inv_fun_decode τ (wt fun s => x (p.1, ac s)) t
  have hg1 : bracket_structure (card I * (card right_divisibility + 300 * (card bounded_by_s_class + 1) * (τ + 1))) g1 :=
    (universal_quantifier_measure_bound fun p : I => conjunction_measure_additive (equality_indicator_bound (f := fun y r => y (.inr (p, .inl r)))
      (g := fun y r => y (.inl (p, r))) (fun _ => depends_on_single_coord.projection_2 _) fun _ => depends_on_single_coord.projection_2 _)
      (sum_encoding_bound_circuit_complexity_encoding (J := bounded_by_s_class) (w := τ) (a := fun y s => pad_prefix τ fun _ : Fin 1 => y (.inl (p, ac s)))
        (o := fun y t => y (.inr (p, .inr t))) (fun _ t => pad_preserves_bounded (fun _ => depends_on_single_coord.projection_2 _) t)
        fun _ => depends_on_single_coord.projection_2 _)).mono le_rfl fun y => prop_to_field_indicator_iff <| by
      rw [funext_iff, Prod.forall]
      refine forall_congr' fun p => ?_
      rw [Sum.forall]
      exact and_congr funext_iff ⟨fun h => funext_iff.1 (encode_injective_circuit_complexity_encoding_4 (h.trans (boolean_component_weight _))), fun h => by
        rw [show (fun t => y (.inr (p, .inr t))) = inv_fun_decode τ (wt fun s => y (.inl (p, ac s))) from
          funext h, binary_inverse_left (hw (fun i => y (.inl i)) p), boolean_component_weight]⟩
  obtain ⟨f, finj, hf⟩ := injective_pairing_sum_bound A C
  letI : LinearOrder I := LinearOrder.lift' (fun i => f (swap_flag.symm i)) (finj.comp swap_flag.symm.injective)
  obtain ⟨σ', hσ1, h2'⟩ := bracket_structure.gray_code_list_alt (I := I) (Kv := right_divisibility ⊕ Fin τ) (h := τ) (τ := τ) Sum.inr (by omega)
  refine ⟨fun x => σ' (g1 x), fun x c => ?_, ((hg1.comp h2').comp (bracket_structure.function_from_p fun k =>
    bracket_structure.bounded_select_finite (fun _ : Unit => (k.1, Sum.inl k.2)) fun y => y ())).le ?_ fun x => rfl⟩
  · have := hf (fun p => wt fun s => x (σ' (g1 x) (swap_flag p), ac s)) (card bounded_by_s_class)
      (fun p => (card_filter_le _ _).trans_eq card_univ) (fun p q hpq => by
        have := hσ1 (g1 x) (swap_flag p) (swap_flag q) (by
          show f (swap_flag.symm (swap_flag p)) < f (swap_flag.symm (swap_flag q)); simpa using hpq)
        change approx_norm (inv_fun_decode τ (wt fun s => x (σ' (g1 x) (swap_flag p), ac s))) ≤
          approx_norm (inv_fun_decode τ (wt fun s => x (σ' (g1 x) (swap_flag q), ac s))) at this
        rwa [binary_inverse_left (hw _ _), binary_inverse_left (hw _ _)] at this) c
    rw [← (swap_flag.trans (σ' (g1 x))).sum_comp fun i => wt fun s => x (i, ac s)]
    exact this
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have integral_valued_implies_bounded_denominator : τ + 1 ≤ q := by omega
    have hq4 : 10000 ≤ q := by omega
    have option_equiv_eq := Nat.mul_le_mul_right τ hR
    have e1 : card right_divisibility + τ ≤ card right_divisibility * (τ + 1) := by nlinarith
    have e2 : card right_divisibility + 300 * (card bounded_by_s_class + 1) * (τ + 1) ≤ card right_divisibility * (601 * (τ + 1)) := by
      nlinarith [Nat.mul_le_mul_right (τ + 1) (show card bounded_by_s_class + 1 ≤ 2 * card right_divisibility by omega)]
    have g_inverse_lipschitz : card right_divisibility + τ + 3 * τ + τ + 4 ≤ card right_divisibility * (5 * (τ + 1)) := by nlinarith
    have hT : τ + 1 ≤ (τ + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have hq3 := Nat.mul_le_mul (Nat.pow_le_pow_left hq4 2) (Nat.pow_le_pow_left integral_valued_implies_bounded_denominator 3)
    have coefficients_realizable_as_mvpolynomials : 603 * (τ + 1) + 15000 * (τ + 1) ^ 3 + 32 ≤ q ^ 5 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (card I) e1, Nat.mul_le_mul_left (card I) e2,
      Nat.mul_le_mul_right ((τ + 1) ^ 2) (Nat.mul_le_mul_left (card I) g_inverse_lipschitz), Nat.mul_le_mul h1 coefficients_realizable_as_mvpolynomials,
      Nat.mul_le_mul_left N (Nat.pow_le_pow_right (by omega : q > 0) (by norm_num : 5 ≤ 20))]

end
end entropy_decomposition_determinant.circuit_complexity_encoding
