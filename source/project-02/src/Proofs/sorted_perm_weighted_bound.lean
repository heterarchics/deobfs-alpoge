module

public import Proofs.encoding_existence
import Proofs.sign_involution_complexity

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.valuation_trivial

lemma injective_pair_val_bound (A C : Type) [Fintype A] [Fintype C] : ∃ f : A × C → ℕ, f.Injective ∧
    ∀ (v : A × C → ℕ) (M : ℕ), (∀ p, v p ≤ M) → (∀ p q, f p < f q → v p ≤ v q) →
      ∀ c, card C * ∑ a, v (a, c) ≤ ∑ p, v p + card C * M := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin A
  refine ⟨fun p => finProdFinEquiv (e p.1, Fintype.equivFin C p.2), fun p q h => by
    simpa [Prod.ext_iff] using Fin.ext h, fun v M a b c => ?_⟩
  rw [Fintype.sum_prod_type_right, ← smul_eq_mul, ← smul_eq_mul, ← card_univ, ← sum_const, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun c' _ => ?_
  rw [← e.symm.sum_comp, ← e.symm.sum_comp fun a => v (a, c')]
  have b := fun i j (h : i < j) => b (e.symm i, c) (e.symm j, c') (by
    have := Nat.mul_le_mul_left (card C) h
    have := (Fintype.equivFin C c).2
    simp [Nat.mul_succ] at *; omega)
  cases n with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    linarith [sum_le_sum fun (i : Fin n) (_ : i ∈ univ) => b i.castSucc i.succ i.castSucc_lt_succ,
      a (e.symm (.last n), c), (v (e.symm 0, c')).zero_le]

lemma transcendence_cone_data.sorted_perm_exists {I Kv : Type} [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] {h τ : ℕ}
    (span_decomposition_modular : Fin h → Kv) (hn : 2 * card I ≤ 2 ^ τ) : ∃ σ : (I × Kv → F) → Equiv.Perm I,
    (∀ (x : I × Kv → F) (p q : I), p < q → fin_function_fin_equiv_combinatorics (fun b => x (σ x p, span_decomposition_modular b)) ≤ fin_function_fin_equiv_combinatorics fun b => x (σ x q, span_decomposition_modular b)) ∧
    transcendence_cone_data (3000 * (card I * (card Kv + 3 * τ + h + 4) * (τ + 1) ^ 2)) fun x (p : I × Kv) => x (σ x p.1, p.2) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := I))
  let o := monoEquivOfFin I e
  obtain ⟨L, r, h1, h2, h3⟩ := decompose_sorted_symmetry_without_nonvanishing (τ := τ) span_decomposition_modular (show n + 1 ≤ _ by omega)
  let ρ : Bool × Fin (n + 1) × Kv ⊕ Fin (n + 1) × Fin τ → (I × Kv ⊕ I × Kv) ⊕ Fin (n + 1) × Fin τ :=
    Sum.map (fun p => cond p.1 (.inr (o p.2.1, p.2.2)) (.inl (o p.2.1, p.2.2))) id
  let σ := fun x : I × Kv → F => o.toEquiv.permCongr (Tuple.sort fun q => fin_function_fin_equiv_combinatorics fun b => x (o q, span_decomposition_modular b))
  refine ⟨σ, fun x p q l => Tuple.monotone_sort (fun q => fin_function_fin_equiv_combinatorics fun b => x (o q, span_decomposition_modular b)) (o.symm.strictMono l).le, ?_⟩
  have hp := complexity_bound_via_parameters_circuit_complexity_encoding (J := Bool × Fin (n + 1)) (coproduct_type := Fin τ) (Kv := Kv) (N := 2 * card I) (k := τ)
    (b := card Kv + 3 * τ + h + 4) (by simp [e]) hn (by simp; omega)
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_sum_elim ((measurable_precompose h2 ρ).mul (hp.comp fun i => (h1 i).reindex_chain ρ))) ?_) fun z => ?_
  · have := Nat.le_mul_of_pos_right (card I * (card Kv + 3 * τ + h + 4)) (pow_pos τ.succ_pos 2)
    simp only [Fintype.card_prod, Fintype.card_fin, e] at this ⊢
    nlinarith [Nat.zero_le (n * card Kv), Nat.zero_le (n * τ), Nat.zero_le (n * h)]
  refine (prop_to_field_indicator_iff ?_).trans ((h3 fun y => z (cond y.1 (.inr (o y.2.1, y.2.2)) (.inl (o y.2.1, y.2.2)))).trans
    (sum_congr rfl fun a _ => ?_))
  · rw [funext_iff, Prod.forall]
    exact o.surjective.forall.trans (by simp [σ])
  · congr <;> ext (_ | _) <;> rfl

lemma transcendence_cone_data.sorted_perm_weighted_bound {A C I sign_order_encard_bounds subexponential_growth : Type} [Fintype A] [Fintype C] [Fintype I] [Fintype sign_order_encard_bounds] [Fintype subexponential_growth] {N q τ : ℕ}
    (swap_fin_two_bounded_poly_construction : A × C ≃ I) (ac : subexponential_growth ↪ sign_order_encard_bounds) (h1 : card I * card sign_order_encard_bounds ≤ N) (h2 : 2 * N ≤ 2 ^ τ) (h3 : 5 * τ + 10 ^ 4 ≤ q) :
    ∃ σ : (I × sign_order_encard_bounds → F) → Equiv.Perm I, (∀ (x : I × sign_order_encard_bounds → F) (c : C),
      card C * ∑ a : A, wt (fun s => x (σ x (swap_fin_two_bounded_poly_construction (a, c)), ac s)) ≤
        ∑ p : I, wt (fun s => x (p, ac s)) + card C * card subexponential_growth) ∧
      transcendence_cone_data (N * q ^ 20) fun x (p : I × sign_order_encard_bounds) => x (σ x p.1, p.2) := by
  rcases isEmpty_or_nonempty (I × sign_order_encard_bounds) with hE | hE
  · refine ⟨fun _ => 1, fun x c => ?_, measurable_congr_circuit_complexity_encoding constant_one_is_low_complexity fun x => indicator_of_true (Subsingleton.elim ..)⟩
    rw [sum_eq_zero fun a _ => by
      rw [wt, card_eq_zero, filter_eq_empty_iff]; exact fun s => hE.elim (swap_fin_two_bounded_poly_construction (a, c), ac s)]
    simp
  have : Nonempty I := hE.map Prod.fst
  have : Nonempty sign_order_encard_bounds := hE.map Prod.snd
  have hI : card I ≤ N := (Nat.le_mul_of_pos_right _ Fintype.card_pos).trans h1
  have hS := Fintype.card_le_of_embedding ac
  have hR : card sign_order_encard_bounds ≤ N := (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans h1
  have hIS : card I * card subexponential_growth ≤ N := (Nat.mul_le_mul_left _ hS).trans h1
  have hpos : 0 < card I := Fintype.card_pos
  obtain ⟨f, f1, f2⟩ := injective_pair_val_bound A C
  obtain ⟨σ, s1, s2⟩ := @transcendence_cone_data.sorted_perm_exists I (sign_order_encard_bounds ⊕ Fin τ) _ (.lift' _ (f1.comp swap_fin_two_bounded_poly_construction.symm.injective)) _ _ _ τ τ .inr (by omega)
  have a1_2 : ∀ a : subexponential_growth → F, fin_function_fin_equiv_combinatorics (inv_fun_decode τ (wt a)) = wt a := fun a => encode_decode_roundtrip_combinatorics ((card_le_univ _).trans_lt (by omega))
  let reindex_multiset_element := fun (x : I × sign_order_encard_bounds → F) (p : I × (sign_order_encard_bounds ⊕ Fin τ)) =>
    Sum.elim (fun k => x (p.1, k)) (inv_fun_decode τ (wt fun s => x (p.1, ac s))) p.2
  have hτ : 1 ≤ τ := Nat.pos_of_ne_zero fun o => by rw [o] at h2; omega
  have g1 : transcendence_cone_data (card I * (card sign_order_encard_bounds + 300 * (card subexponential_growth + 1) * (τ + 1))) reindex_multiset_element := by
    refine measurable_congr_circuit_complexity_encoding (measurable_forall fun p : I => measurable_and
      (agreement_indicator_degree_bound (fun k => .block_to_move (.inr (p, .inl k))) fun k => .block_to_move (.inl (p, k)))
      (encode_sum_constraint (a := fun (x : _ ⊕ _ → F) s => pad_to_width τ fun _ : Fin 1 => x (.inl (p, ac s)))
        (fun _ => pad_preserves_polynomial_bound fun _ => .block_to_move _) fun t => .block_to_move (.inr (p, .inr t)))) fun x => prop_to_field_indicator_iff ?_
    have : ∀ a : subexponential_growth → F, ∑ s, fin_function_fin_equiv_combinatorics (pad_to_width τ fun _ : Fin 1 => a s) = wt a := fun a => by
      rw [wt, card_filter]
      exact sum_congr rfl fun s _ => by rw [pad_preserves_encoding hτ]; rcases field_element_is_zero_or_one (a s) with e | e <;> rw [e] <;> rfl
    simp only [this, funext_iff, Prod.forall, Sum.forall, reindex_multiset_element, Sum.elim_inl, Sum.elim_inr]
    exact forall_congr' fun p => and_congr_right fun _ =>
      ⟨fun h => (congrArg fin_function_fin_equiv_combinatorics (funext h)).trans (a1_2 _), fun h => congrFun (encode_injective_circuit_complexity_encoding_2 h)⟩
  refine ⟨fun x => σ (reindex_multiset_element x), fun x c => ?_, ((g1.comp s2).comp (transcendence_cone_data.function_from_p fun p : I × sign_order_encard_bounds =>
    transcendence_cone_data.bounded_select_finite (fun _ : Unit => (p.1, .inl p.2)) fun x => x ())).le ?_ fun _ => rfl⟩
  · refine (f2 (fun p => wt fun s => x (σ (reindex_multiset_element x) (swap_fin_two_bounded_poly_construction p), ac s)) _ (fun p => card_le_univ _)
      (fun p q o => ?_) c).trans_eq ?_
    · rw [← a1_2, ← a1_2 fun s => x (σ _ (swap_fin_two_bounded_poly_construction q), ac s)]
      exact s1 (reindex_multiset_element x) (swap_fin_two_bounded_poly_construction p) (swap_fin_two_bounded_poly_construction q) (by change f (swap_fin_two_bounded_poly_construction.symm (swap_fin_two_bounded_poly_construction p)) < f (swap_fin_two_bounded_poly_construction.symm (swap_fin_two_bounded_poly_construction q)); simpa using o)
    · exact congrArg (· + _) ((swap_fin_two_bounded_poly_construction.trans (σ _)).sum_comp fun p => wt fun s => x (p, ac s))
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have a1 : card I * (card sign_order_encard_bounds + τ) ≤ N * q := by nlinarith [Nat.mul_le_mul hI (show τ + 1 ≤ q by omega)]
  have a2 : card I * (card sign_order_encard_bounds + 300 * (card subexponential_growth + 1) * (τ + 1)) ≤ N * q ^ 2 := by
    have : (601 * (τ + 1)) ≤ q ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left N this, Nat.mul_le_mul_right τ hIS, Nat.mul_le_mul_right τ hI]
  have a3 : card I * (card sign_order_encard_bounds + τ + 3 * τ + τ + 4) ≤ N * q := by
    nlinarith [Nat.mul_le_mul hI (show 5 * τ + 5 ≤ q by omega)]
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
  calc _ ≤ N * q + (N * q + (N * q ^ 2 + 3000 * (N * q * q ^ 2)) + N * (16 * 2 ^ 1)) := by gcongr; omega
    _ ≤ _ := by have : N * q ≤ N * q ^ 1 := by simp
                nb

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
