module
public import Proofs.circuit_complexity_encoding_10
import Proofs.circuit_complexity_encoding_7
import Proofs.pseudorandom_weight_compression_3

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

@[reducible] def Val.scale_factor (r b D : ℕ) : Val := ⟨b + 2, Fin r, Fin.val, fun _ v =>
  (if v 0 = 0 then 0 else if v 1 = 0 then 1 else -1, (fin_function_fin_equiv_combinatorics (fun k : Fin b => v k.succ.succ) : ℤ) - D)⟩

theorem valuation_step_bound {V : Val} {T s α r b D : ℕ} {ι I : Type} {Φ : I → (bool_vec T → ι → F) → valuation_and_derivative_properties} (hV : V.valid_encoding_structure_conditional_midpoint_protocol D 0 r)
    (h1 : card V.taylor_coefficient_matrix * 2 ^ V.a ≤ 2 ^ b) (h2 : 2 * D < 2 ^ b) (h : @uniformly_expressible_family V _ _ _ s α Φ) :
    @uniformly_expressible_family (Val.scale_factor r b D) _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ :=
  uniformly_expressible_family.main_complexity_bound_uniformly_expressible (W := Val.scale_factor r b D) (V := V) (K := Fin (b + 2))
    (dec := @Val.φ (Val.scale_factor (r + 1) b D) (0 : Fin (r + 1))) (enc := encode_sign_int_pair b D)
    ⟨fun t => ⟨⟨V.var t, (hV t).2.1⟩, Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => sign_encoding_inverse h2 ((hV t).2.2 v)⟩ h1 (by simp) h

private lemma valuation_step_decomposition {r b D : ℕ} (h4 : D ≤ 2 ^ b) (f : @circuit_element (Val.scale_factor (r + 1) b D)) :
    ∃ (j : Fin (r + 1)) (sg : (Fin 3 ⊕ Fin (b + 2) → F) → SignType) (nb : (Fin 3 ⊕ Fin (b + 2) → F) → Fin (b + 1) → F),
      expressible_by_small_circuit_val 1 (fun x => (sg x : valuation_and_derivative_properties)) ∧
      (∀ k, expressible_by_small_circuit_val 1 fun x : (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit → F => of_submodule (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, fin_function_fin_equiv_combinatorics (nb x) ≤ 2 ^ b) ∧ ∀ x, @circuit_element.ev (Val.scale_factor (r + 1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j : ℕ) ((fin_function_fin_equiv_combinatorics (nb x) : ℤ) - D)) (sg x : ℤ) := by
  have boolean_component_weight : fin_function_fin_equiv_combinatorics (inv_fun_decode (b + 1) D) = D := binary_inverse_left (by have := Nat.one_le_two_pow (n := b); rw [pow_succ]; omega)
  have hc : ∀ c : SignType, (c : valuation_and_derivative_properties) = AddMonoidAlgebra.single 0 (c : ℤ) := by
    intro c; cases c <;> simp [AddMonoidAlgebra.one_def]
  rcases f with s | ⟨t, gt, lits⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => inv_fun_decode (b + 1) D, ?_, fun k => ?_,
      fun _ => (le_of_eq boolean_component_weight).trans h4, fun x => ?_⟩
    · exact measurable_congr_circuit_complexity_encoding (V₀ := Val.sub_base_case) (expressible_by_small_circuit.val (V₀ := Val.sub_base_case) (ι := Fin 3 ⊕ Fin (b + 2)) (depends_on_single_coord.block_to_move (.inl 0))
        (depends_on_single_coord.block_to_move (.inl 1)) (depends_on_single_coord.block_to_move (.inl 2)) fun a b c => ((s ![a, b, c] : SignType) : valuation_and_derivative_properties)) fun x =>
          congrArg (fun v => ((s v : SignType) : valuation_and_derivative_properties)) (funext fun i => by fin_cases i <;> rfl)
    · exact measurable_ternary_op (V₀ := Val.sub_base_case) (ι := (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit) (depends_on_single_coord.block_to_move (.inr ()))
        (depends_on_single_coord.block_to_move (.inr ())) (depends_on_single_coord.block_to_move (.inr ())) fun a _ _ => a = inv_fun_decode (b + 1) D k
    · show ((s _ : SignType) : valuation_and_derivative_properties) = _
      rw [boolean_component_weight, sub_self, Finsupp.single_zero, hc]
  · let compat_lift_cond : F → F → F → SignType := fun a c d =>
      if gt a = 1 then (if lits 0 c = 0 then 0 else if lits 1 d = 0 then 1 else -1) else 1
    let bits : (Fin 3 ⊕ Fin (b + 2) → F) → Fin b → F := fun y i => lits i.succ.succ (y (.inr i.succ.succ))
    refine ⟨t, fun y => compat_lift_cond (y (.inl 0)) (y (.inr 0)) (y (.inr 1)),
      fun y k => if gt (y (.inl 0)) = 1 then box_expand (b + 1) (bits y) k else inv_fun_decode (b + 1) D k, ?_, fun k => ?_,
      fun y => ?_, fun y => ?_⟩
    · exact expressible_by_small_circuit.val (V₀ := Val.sub_base_case) (ι := Fin 3 ⊕ Fin (b + 2)) (depends_on_single_coord.block_to_move (.inl 0)) (depends_on_single_coord.block_to_move (.inr 0))
        (depends_on_single_coord.block_to_move (.inr 1)) fun a c d => ((compat_lift_cond a c d : SignType) : valuation_and_derivative_properties)
    · exact measurable_ternary_op (V₀ := Val.sub_base_case) (ι := (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit) (depends_on_single_coord.block_to_move (.inr ()))
        (depends_on_single_coord.block_to_move (.inl (.inl 0)))
        (@pad_preserves_bounded Val.sub_base_case _ _ _ _ (fun x i => bits (fun t => x (.inl t)) i)
          (fun i => (depends_on_single_coord.block_to_move (Sum.inl (Sum.inr i.succ.succ))).map (lits i.succ.succ)) k)
        fun a g c => a = if gt g = 1 then c else inv_fun_decode (b + 1) D k
    · by_cases hg : gt (y (.inl 0)) = 1
      · simp only [hg, ite_true]
        rw [@encode_pad_preserves Val.sub_base_case _ _ (by omega)]
        exact (encoding_bounded_by_power _).le
      · simp only [hg, ite_false]
        exact (le_of_eq boolean_component_weight).trans h4
    · by_cases hg : gt (y (.inl 0)) = 1
      · simp only [hg, ite_true]
        rw [@encode_pad_preserves Val.sub_base_case _ _ (by omega)]
        simp only [circuit_element.ev, Sum.elim_inr, hg, ite_true, mono, compat_lift_cond]
        rfl
      · simp only [hg, ite_false]
        rw [boolean_component_weight, sub_self, Finsupp.single_zero]
        simp only [circuit_element.ev, Sum.elim_inr, hg, ite_false, compat_lift_cond]
        simp [AddMonoidAlgebra.one_def]

theorem valuation_iteration_lift {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type} {Φ : I → (bool_vec T → ι → F) → valuation_and_derivative_properties} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0) (h2 : ∀ j, H j < 2 ^ w) (h3 : (s + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (h4 : D ≤ 2 ^ b) (h : @uniformly_expressible_family (Val.scale_factor r b D) _ _ _ s α Φ) :
    ∃ Ψ : I → (bool_vec T → ι → F) → ℤ, @uniformly_expressible_family Val.sub_base_case _ _ _
      (10 ^ 5 * (s * (b + 1) + r * (T + r + 1) * (w + r + 1) + h₀)) (α + T) (fun i x => (Ψ i x : valuation_and_derivative_properties)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * phi_from_scaled H r (single_element_monomial (Finsupp.single 0 (H 0)) * Φ i x) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  choose j sg nb hsg hnb hle homogeneous_form_eval_diophantine_approximation_main_2 using fun f => valuation_step_decomposition (r := r) h4 f
  let K : polynomial_eval_degree.key_structure_pseudorandom_weight_compression (@circuit_element (Val.scale_factor (r + 1) b D)) (@height_bound_number_field (Val.scale_factor (r + 1) b D)) (r + 1) (b + 1) (2 ^ b) :=
    ⟨j, sg, nb, hsg, hnb, hle⟩
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have := h2 0; simp at this; omega
    · exact hw
  have hm : 2 ^ T * (s * 2 ^ b) < 2 ^ w := by
    have : 2 ^ T * (s * 2 ^ b) = s * 2 ^ (b + T) := by rw [pow_add]; ring
    rw [this]; nlinarith [Nat.one_le_two_pow (n := b + T)]
  obtain ⟨Ψ, hΨ, e⟩ := polynomial_eval_degree.evaluation_scaling_theorem (V := Val.scale_factor (r + 1) b D) (w := w) h1 h0 hw hm h4 K homogeneous_form_eval_diophantine_approximation_main_2 h
  refine ⟨Ψ, uniformly_expressible_family.mono (V := Val.sub_base_case) hΨ ?_ le_rfl fun _ _ => rfl, e⟩
  have e1 : s * (b + 1 + 1) ≤ 3 * (s * (b + 1)) := by nlinarith
  have e2 : (r + 1) * (T + r + 5) * (w + 1) ≤ 3 * ((r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1)) := by
    have : T + r + 5 ≤ 3 * (T + (r + 1) + 1) := by omega
    calc (r + 1) * (T + r + 5) * (w + 1) ≤ (r + 1) * (3 * (T + (r + 1) + 1)) * (w + (r + 1) + 1) := by gcongr; omega
      _ = _ := by ring
  omega

end
end entropy_decomposition_determinant.circuit_complexity_encoding
