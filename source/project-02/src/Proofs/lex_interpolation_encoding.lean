module

public import Proofs.low_complexity_checking
public import Auxiliary.gray_code_binary_list

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι K : Type} [Fintype K] {n : ℕ}

def a1_2 (u : Fin n ⊕ K → F) : ℕ := fin_function_fin_equiv_combinatorics fun i => u (.inl i)
def conditional_select (s : Prop) (u v : Fin n ⊕ K → F) := if s ↔ a1_2 u < a1_2 v then u else v
def to_lex_ordering (u : Fin n ⊕ K → F) := toLex (a1_2 u, Fintype.equivFin _ u)
lemma lex_injective {u v : Fin n ⊕ K → F} : to_lex_ordering u = to_lex_ordering v ↔ u = v :=
  ⟨fun h => by simpa [to_lex_ordering] using congrArg (fun a => (ofLex a).2) h, congrArg _⟩
lemma lex_shift_property {u} (l : bool_vec u × Fin u) (it : bool_vec u → Fin n ⊕ K → F)
    (h : ∀ p, a1_2 (it p) = a1_2 (it (p + l.1)) → it p = it (p + l.1)) :
    comparator_step l (fun p => to_lex_ordering (it p)) = fun p => to_lex_ordering (conditional_select (p l.2 = 0) (it p) (it (p + l.1))) := by
  ext1 p
  have := h p
  simp only [comparator_step, conditional_select]
  rcases lt_trichotomy (a1_2 (it p)) (a1_2 (it (p + l.1))) with k | k | k
  · have : to_lex_ordering (it p) ≤ to_lex_ordering (it (p + l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    by_cases e : p l.2 = 0 <;> simp [*]
  · simp [← this k]
  · have : to_lex_ordering (it (p + l.1)) ≤ to_lex_ordering (it p) := Prod.Lex.toLex_le_toLex.2 (.inl k)
    have k' : ¬ a1_2 (it p) < a1_2 (it (p + l.1)) := k.not_gt
    by_cases e : p l.2 = 0 <;> simp [-not_lt, *]

lemma eq_one_iff_prop {a : F} {p : Prop} : a = is_unit_of_is_unit_submodule p ↔ (a = 1 ↔ p) :=
  ⟨fun h => by by_cases p <;> simp [*], fun h => by rw [← h, indicator_eq_one]⟩

lemma injective_or_zero_polynomial_construction {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : depends_on_single_coord b) (hu : ∀ k, depends_on_single_coord (u · k))
    (frame_derivative_formula : ∀ k, depends_on_single_coord (v · k)) (ho : ∀ k, depends_on_single_coord (o · k)) : expressible_by_small_circuit (13 * (n + card K + 1)) fun x =>
      is_unit_of_is_unit_submodule ((a1_2 (u x) = a1_2 (v x) → u x = v x) ∧ o x = conditional_select (b x = 0) (u x) (v x)) := by
  have w : ∀ t, depends_on_single_coord fun x : ι ⊕ Fin 4 → F => x (.inr t) := fun t => depends_on_single_coord.block_to_move _
  have c := fun (c : F) t => decomposition_data_ball_containment_transcendence.h_sum_indicator_eq.lexicographic_order_comparison n (fun i => (hu (.inl i)).reindex_chain Sum.inl)
    (fun i => (frame_derivative_formula (.inl i)).reindex_chain Sum.inl) (depends_on_single_coord.const c) (w t)
  refine degree_monotone_circuit_complexity_encoding (measurable_exists_elim (measurable_and (measurable_and (c 0 0) (measurable_and (c 1 1) (measurable_and
    (measurable_ternary_op (w 0) (w 1) (w 2) fun a b c => c = 1 ↔ a ≠ 1 ∧ b = 1)
    (measurable_ternary_op (w 0) (hb.reindex_chain Sum.inl) (w 3) fun a b c => c = 1 ↔ (b = 0 ↔ a = 1)))))
    (measurable_forall fun k => measurable_and
      (measurable_ternary_op (w 2) ((hu k).reindex_chain Sum.inl) ((frame_derivative_formula k).reindex_chain Sum.inl) fun a b c => a = 1 → b = c) (measurable_and
      (measurable_ternary_op (w 3) ((ho k).reindex_chain Sum.inl) ((hu k).reindex_chain Sum.inl) fun a b c => a = 1 → b = c)
      (measurable_ternary_op (w 3) ((ho k).reindex_chain Sum.inl) ((frame_derivative_formula k).reindex_chain Sum.inl) fun a b c => a ≠ 1 → b = c))))
    (fun x => ![is_unit_of_is_unit_submodule (a1_2 (u x) < a1_2 (v x)), is_unit_of_is_unit_submodule (a1_2 (u x) ≤ a1_2 (v x)), is_unit_of_is_unit_submodule (a1_2 (u x) = a1_2 (v x)),
      is_unit_of_is_unit_submodule (b x = 0 ↔ a1_2 (u x) < a1_2 (v x))]) fun x a => ?_) (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr, funext_iff (g := ![_, _, _, _]), Fin.forall_fin_succ, conditional_select]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, eq_one_iff_prop, IsEmpty.forall_iff, and_true,
    zero_ne_one, and_false, or_false]
  change ((_ ↔ a1_2 (u x) < a1_2 (v x)) ∧ (_ ↔ a1_2 (u x) < a1_2 (v x) ∨ a1_2 (u x) = a1_2 (v x)) ∧ _ ∧
    (_ ↔ (b x = 0 ↔ _))) ∧ (∀ j, (_ → u x j = v x j) ∧ (_ → o x j = u x j) ∧ (_ → o x j = v x j)) ↔
    ((a 0 = 1 ↔ _) ∧ (a 1 = 1 ↔ _) ∧ (a 2 = 1 ↔ _) ∧ (a 3 = 1 ↔ _)) ∧ _
  generalize a1_2 (u x) = A, a1_2 (v x) = B
  refine (and_congr_left' (by grind)).trans (and_congr_right fun h => ?_)
  simp only [h.2.2.1, h.2.2.2, ne_eq, funext_iff, ite_apply]
  grind

lemma interpolation_with_list_constraint {T σ : ℕ} (ly : List (bool_vec (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → bool_vec σ → Fin n ⊕ K → F), (∀ q k, depends_on_single_coord (it · q k)) → ∃ Θ : (bool_vec T → ι → F) → nnreal_weighted_index,
    expressible_by_small_shifted_circuit (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = is_unit_of_is_unit_submodule (spec_structure_permutation_extension (fun a => (ofLex a).1) ly fun p =>
        to_lex_ordering (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  induction ly with
  | nil => exact fun _ _ _ => ⟨_, main_complexity_class_axioms_result.loc constant_one_is_low_complexity, fun x _ => by simp [spec_structure_permutation_extension]⟩
  | cons l val_le_sup ih =>
    intro ι ad it hi
    obtain ⟨Θ, h1, h2⟩ := ih (ι := ι ⊕ Option (bool_vec σ × (Fin n ⊕ K))) (fun i => .inl (ad i))
      (fun x q k => x (.inr (some (q, k)))) fun _ _ => depends_on_single_coord.block_to_move _
    let a : bool_vec T := fun i => l.1 (i.castAdd σ)
    let a' : bool_vec σ := fun i => l.1 (i.natAdd T)
    have z : depends_on_single_coord fun x : bool_vec T × (ι ⊕ Option (bool_vec σ × (Fin n ⊕ K))) → F => x (0, .inr none) := depends_on_single_coord.block_to_move _
    refine ⟨_, complexity_monotone_extension (sum_over_auxiliary_low_complexity (product_complexity_additive (product_shift_low_complexity (measurable_and (measurable_ternary_op z z z fun a _ _ => a = 0)
      (measurable_forall fun q : bool_vec σ => injective_or_zero_polynomial_construction (b := fun x => Fin.append (fun i => x (0, .inl (ad i))) q l.2) ?_
      (fun k => (hi q k).reindex_chain fun i => (0, .inl i)) (fun k => (hi (q + a') k).reindex_chain fun i => (a, .inl i))
      fun k => depends_on_single_coord.block_to_move (0, .inr (some (q, k)))))) h1)) ?_ fun _ => rfl, fun x hx => ?_⟩
    · induction l.2 using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [depends_on_single_coord.block_to_move _, z.map fun _ => _]
    · have : 0 < 2 ^ σ := by positivity
      simp; nlinarith
    have h3 := fun b : bool_vec T → Option (bool_vec σ × (Fin n ⊕ K)) → F =>
      h2 (fun g => Sum.elim (x g) (b g)) hx
    simp only [h3, prod_ite_eq_ite_all, prop_to_field_indicator_mul, add_zero, Sum.elim_inl, Sum.elim_inr, hx, spec_structure_permutation_extension, lex_injective]
    have ap : ∀ p : bool_vec (T + σ), Fin.append (fun i => p (i.castAdd σ)) (fun i => p (i.natAdd T)) = p :=
      fun p => Fin.append_castAdd_natAdd
    refine decomposition_data_ball_containment_transcendence.h_sum_indicator_eq.sum_ite_eq_left (fun g o => o.elim 0 fun o =>
      conditional_select (Fin.append g o.1 l.2 = 0) (it (x g) o.1) (it (x (g + a)) (o.1 + a')) o.2) fun b =>
      ⟨fun ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ => ?_, fun ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ => ?_⟩
    · have unit_shift_lemma := fun p : bool_vec (T + σ) => (ceiling_quotient_formula fun i => p (i.castAdd σ)).2 fun i => p (i.natAdd T)
      refine ⟨funext₂ fun g o => ?_, fun p => (unit_shift_lemma p).1, ?_⟩
      · rcases o with _ | ⟨q, k⟩
        exacts [(ceiling_quotient_formula g).1, congrFun ((ceiling_quotient_formula g).2 q).2 k]
      · rw [lex_shift_property l _ fun p => (unit_shift_lemma p).1]
        convert degree_formula_local_embedding_approximation using 3 with p
        rw [(unit_shift_lemma p).2, ap]; rfl
    · subst ceiling_quotient_formula
      refine ⟨fun g => ⟨rfl, fun q => ⟨?_, rfl⟩⟩, ?_⟩
      · have := degree_formula_local_embedding_approximation (Fin.append g q)
        simp only [Pi.add_apply, Fin.append_left, Fin.append_right] at this
        exact this
      · rw [lex_shift_property l _ degree_formula_local_embedding_approximation] at unit_shift_lemma
        convert unit_shift_lemma using 3 with p
        simp only [Option.elim, ap]; rfl

theorem tagged_sum_checking_main : tagged_sum_checking_prop := fun ι J coproduct_type Kv _ _ _ σ T ad tag val left_kernel_of_one_minus_eps ht frame_derivative_formula => by
  rcases isEmpty_or_nonempty J with _ | _
  · exact ⟨_, main_complexity_class_axioms_result.loc constant_one_is_low_complexity, fun x _ => by simp⟩
  have hp : 0 < card J := Fintype.card_pos
  obtain ⟨τ, h1, h2, h3⟩ : ∃ τ ≤ σ, card J ≤ 2 ^ τ ∧ 2 ^ τ ≤ 2 * card J := by
    refine ⟨Nat.clog 2 (card J), Nat.clog_le_of_le_pow left_kernel_of_one_minus_eps, Nat.le_pow_clog one_lt_two _, ?_⟩
    rcases (by omega : card J = 1 ∨ 1 < card J) with h | h
    · simp [h]
    · have := Nat.pow_pred_clog_lt_self one_lt_two h
      have k := Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two h)
      rw [← k, pow_succ]; omega
  obtain ⟨e⟩ : Nonempty (J ↪ bool_vec τ) := Function.Embedding.nonempty_of_card_le (by simpa using h2)
  obtain ⟨d, hd⟩ : ∃ d : bool_vec τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, hl, hs⟩ := gray_code_binary_enumeration.symmetry_with_encoding_exists (T + τ)
  let q := (Fintype.equivFin coproduct_type).symm
  obtain ⟨Θ, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := interpolation_with_list_constraint ly ad (fun x p => Sum.elim (fun i => tag x (d p) (q i)) (val x (d p)))
    (by rintro p (k | k); exacts [ht _ _, frame_derivative_formula _ _])
  refine ⟨Θ, main_complexity_class_axioms_result.mono ceiling_quotient_formula ?_, fun x hx => (degree_formula_local_embedding_approximation x hx).trans (prop_to_field_indicator_iff ?_)⟩
  · rw [mul_comm]
    refine Nat.mul_le_mul ?_ (hl.trans (Nat.pow_le_pow_left (by omega) 2))
    nlinarith [Nat.mul_le_mul_right (card coproduct_type + card Kv + 1) h3,
      Nat.mul_pos hp (by omega : 0 < card coproduct_type + card Kv + 1)]
  rw [hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  simp only [lex_injective]
  simp only [to_lex_ordering, ofLex_toLex, a1_2, Sum.elim_inl, Comp.encode_injective_combinatorics.eq_iff, hd.forall]
  have : ∀ u v : coproduct_type → F, (fun i => u (q i)) = (fun i => v (q i)) ↔ u = v := fun u v => by
    simp only [funext_iff, q.surjective.forall]
  simp only [this]
  refine ⟨fun H g j g' j' h => ?_, fun H p p' h => by rw [h, H _ _ _ _ h]⟩
  have := H (Fin.append g j) (Fin.append g' j')
  simp only [Fin.append_left, Fin.append_right] at this
  exact funext fun k => congrFun (this h) (.inr k)

theorem tag_value_consistency_secondary : tag_value_consistency_prop := fun ι J coproduct_type Kv _ _ _ σ tag val left_kernel_of_one_minus_eps ht frame_derivative_formula => by
  obtain ⟨Θ, h1, h2⟩ := tagged_sum_checking_main ι J coproduct_type Kv σ 0 nofun tag val left_kernel_of_one_minus_eps ht frame_derivative_formula
  refine measurable_congr_circuit_complexity_encoding (degree_monotone_circuit_complexity_encoding (measurable_precompose (lift_product_index h1) Prod.snd) (by simp)) fun x => ?_
  rw [h2 _ nofun]; simp

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
