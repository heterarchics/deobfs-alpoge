module

public import Proofs.poly_circuit_encoding
import Proofs.circuit_complexity_encoding_7
import Proofs.pseudorandom_weight_compression_2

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

@[reducible] def Val.scale_factor (r b D : ℕ) : Val := ⟨b + 2, Fin r, Fin.val, fun _ v =>
  (if v 0 = 0 then 0 else if v 1 = 0 then 1 else -1, (fin_function_fin_equiv_combinatorics (fun k : Fin b => v k.succ.succ) : ℤ) - D)⟩

theorem val_complexity_bound_transfer {V : Val} {T s α r b D : ℕ} {ι I : Type} {Φ : I → (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2} (hV : V.valid_encoding_structure_conditional_midpoint_protocol D 0 r)
    (h1 : card V.full_partition_conditions * 2 ^ V.a ≤ 2 ^ b) (h2 : 2 * D < 2 ^ b) (h : @uniformly_expressible_family V _ _ _ s α Φ) :
    @uniformly_expressible_family (Val.scale_factor r b D) _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  have pullback_finite : (Val.scale_factor r b D).Val_valid_encoding_pair V ((Val.scale_factor (r + 1) b D).φ (0 : Fin (r + 1))) (encode_sign_int_pair b D) :=
    ⟨fun t => ⟨(⟨V.var t, (hV t).2.1⟩ : Fin r), Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => decode_encode_roundtrip_circuit_complexity_encoding h2 ((hV t).2.2 v)⟩
  exact uniformly_expressible_family.main_complexity_lift pullback_finite h1 (Fintype.card_fin _) h

private lemma eval_decomposition_for_val {r b D : ℕ} (h4 : D ≤ 2 ^ b) (f : @circuit_element (Val.scale_factor (r + 1) b D)) :
    ∃ (j : Fin (r + 1)) (sg : (Fin 3 ⊕ Fin (b + 2) → F) → SignType) (nb : (Fin 3 ⊕ Fin (b + 2) → F) → Fin (b + 1) → F),
      expressible_by_small_circuit_val 1 (fun x => (sg x : main_structure_valuation_derivation_bounds_2)) ∧
      (∀ k, expressible_by_small_circuit_val 1 fun x : (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit → F => ite_one_zero (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, fin_function_fin_equiv_combinatorics (nb x) ≤ 2 ^ b) ∧ ∀ x, @circuit_element.ev (Val.scale_factor (r + 1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j : ℕ) ((fin_function_fin_equiv_combinatorics (nb x) : ℤ) - D)) (sg x : ℤ) := by
  let _ := Val.valuation_trivial
  let R := Fin 3 ⊕ Fin (b + 2)
  have hD : fin_function_fin_equiv_combinatorics (inv_fun_decode (b + 1) D) = D := encode_decode_roundtrip_combinatorics (by have := Nat.two_pow_pos b; omega)
  rcases f with s | ⟨j, γ, l⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => inv_fun_decode (b + 1) D, ?_,
      fun k => measurable_ternary_op (ι := R ⊕ Unit) (depends_on_single_coord.block_to_move (.inr ())) (depends_on_single_coord.const 0) (depends_on_single_coord.const 0)
        fun o _ _ => o = inv_fun_decode (b + 1) D k, fun _ => hD.trans_le h4, fun x => ?_⟩
    · refine measurable_congr_circuit_complexity_encoding (expressible_by_small_circuit.val (depends_on_single_coord.block_to_move (.inl 0)) (depends_on_single_coord.block_to_move (.inl 1)) (depends_on_single_coord.block_to_move (.inl 2))
        fun p q o => (s ![p, q, o] : main_structure_valuation_derivation_bounds_2)) fun x => ?_
      exact congrArg (fun v => (s v : main_structure_valuation_derivation_bounds_2)) (funext fun t => by fin_cases t <;> rfl)
    · simp only [circuit_element.ev, Sum.elim_inl, hD, sub_self, Finsupp.single_zero]
      generalize s _ = σ
      cases σ
      exacts [by simp, by simp [AddMonoidAlgebra.single_neg, AddMonoidAlgebra.one_def], rfl]
  · let sg : F → F → F → SignType := fun g p q =>
      if γ g = 1 then (if l 0 p = 0 then 0 else if l 1 q = 0 then 1 else -1) else 1
    let num : (R → F) → Fin b → F := fun x k => l k.succ.succ (x (.inr k.succ.succ))
    refine ⟨j, fun x => sg (x (.inl 0)) (x (.inr 0)) (x (.inr 1)),
      fun x k => if γ (x (.inl 0)) = 1 then pad_to_width (b + 1) (num x) k else inv_fun_decode (b + 1) D k,
      expressible_by_small_circuit.val (depends_on_single_coord.block_to_move _) (depends_on_single_coord.block_to_move _) (depends_on_single_coord.block_to_move _) fun g p q => (sg g p q : main_structure_valuation_derivation_bounds_2),
      fun k => measurable_ternary_op (ι := R ⊕ Unit) (depends_on_single_coord.block_to_move (.inr ())) (depends_on_single_coord.block_to_move (.inl (.inl 0)))
        (pad_preserves_polynomial_bound (a := fun x => num fun t => x (.inl t)) (fun i => (depends_on_single_coord.block_to_move _).map (l i.succ.succ)) k)
        fun o g p => o = if γ g = 1 then p else inv_fun_decode (b + 1) D k, fun x => ?_, fun x => ?_⟩
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [hg, ite_true, ite_false]
      exacts [(pad_preserves_encoding b.le_succ _).trans_le (encode_lt_two_pow _).le, hD.trans_le h4]
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [circuit_element.ev, Sum.elim_inr, sg, hg, ite_true, ite_false]
      · rw [show (fun k => pad_to_width (b + 1) (num x) k) = pad_to_width (b + 1) (num x) from rfl, pad_preserves_encoding b.le_succ]; rfl
      · rw [show (fun k => inv_fun_decode (b + 1) D k) = inv_fun_decode (b + 1) D from rfl, hD, sub_self, Finsupp.single_zero]; rfl

theorem recursive_complexity_reduction {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type} {Φ : I → (bool_vec T → ι → F) → main_structure_valuation_derivation_bounds_2} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0) (h2 : ∀ j, H j < 2 ^ w) (h3 : (s + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (h4 : D ≤ 2 ^ b) (h : @uniformly_expressible_family (Val.scale_factor r b D) _ _ _ s α Φ) :
    ∃ Ψ : I → (bool_vec T → ι → F) → ℤ, @uniformly_expressible_family Val.valuation_trivial _ _ _
      (10 ^ 5 * (s * (b + 1) + r * (T + r + 1) * (w + r + 1) + h₀)) (α + T) (fun i x => (Ψ i x : main_structure_valuation_derivation_bounds_2)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * eval_with_bound H r (single_element_monomial (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.valuation_trivial
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  choose j sg nb c1 c2 matrix_divisibility_implies_subspace_preservation four_element_fin_vector using eval_decomposition_for_val (r := r) h4
  have hw : 0 < w := Nat.pos_of_ne_zero fun e => by have := h2 0; rw [e, h0] at this; omega
  have hm : 2 ^ T * (s * 2 ^ b) < 2 ^ w := by
    refine lt_of_le_of_lt ?_ h3
    rw [pow_add]; nlinarith [Nat.zero_le (2 ^ b * 2 ^ T)]
  obtain ⟨Ψ, large_exponent_constant, degree_formula_local_embedding_approximation⟩ := polynomial_eval_degree.main_theorem_pseudorandom_weight_compression (r := r) (V := Val.scale_factor (r + 1) b D) h1 h0 hw hm h4 ⟨j, sg, nb, c1, c2, matrix_divisibility_implies_subspace_preservation⟩ four_element_fin_vector h
  refine ⟨Ψ, large_exponent_constant.mono ?_ le_rfl fun _ _ => rfl, degree_formula_local_embedding_approximation⟩
  have a1 : s * (b + 1 + 1) ≤ 3 * (s * (b + 1)) := by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have a2 : (r + 1) * (T + r + 5) * (w + 1) ≤ 3 * ((r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1)) := by
    rw [← mul_assoc, mul_left_comm]
    gcongr <;> omega
  omega

end
end entropy_decomposition_determinant.circuit_complexity_encoding
