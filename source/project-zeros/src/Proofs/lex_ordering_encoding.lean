module

public import Proofs.complexity_class_axioms
public import Auxiliary.gray_code_binary_enumeration

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι K : Type} [Fintype K] {n : ℕ}

def a1_2 (u : Fin n ⊕ K → F) : ℕ := fin_function_fin_equiv_combinatorics fun i => u (.inl i)
def conditional_select (s : Prop) (u v : Fin n ⊕ K → F) := if s ↔ a1_2 u < a1_2 v then u else v
def to_lex_ordering (u : Fin n ⊕ K → F) := toLex (a1_2 u, Fintype.equivFin _ u)
lemma encode_injective_circuit_complexity_encoding_3 {u v : Fin n ⊕ K → F} : to_lex_ordering u = to_lex_ordering v ↔ u = v := by
  simp +contextual [to_lex_ordering]

private lemma encode_ofLex_fst_eq (u : Fin n ⊕ K → F) : (ofLex (to_lex_ordering u)).1 = a1_2 u := rfl

private lemma forall_fin_append_iff {T σ : ℕ} (c : bool_vec (T + σ) → Prop) :
    (∀ p, c p) ↔ ∀ g q, c (Fin.append g q) :=
  ⟨fun h _ _ => h _, fun h p => Fin.append_castAdd_natAdd (f := p) ▸ h _ _⟩

lemma encode_periodic_shift_eq {u} (l : bool_vec u × Fin u) (it : bool_vec u → Fin n ⊕ K → F)
    (h : ∀ p, a1_2 (it p) = a1_2 (it (p + l.1)) → it p = it (p + l.1)) :
    comparator_step l (fun p => to_lex_ordering (it p)) = fun p => to_lex_ordering (conditional_select (p l.2 = 0) (it p) (it (p + l.1))) := by
  funext p
  simp only [comparator_step, conditional_select]
  rcases lt_trichotomy (a1_2 (it p)) (a1_2 (it (p + l.1))) with e | e | e
  · have : to_lex_ordering (it p) ≤ to_lex_ordering (it (p + l.1)) := Prod.Lex.toLex_le_toLex.2 (.inl e)
    by_cases q : p l.2 = 0 <;> simp [q, e, min_eq_left this, max_eq_right this]
  · rw [h p e]; simp
  · have : to_lex_ordering (it (p + l.1)) ≤ to_lex_ordering (it p) := Prod.Lex.toLex_le_toLex.2 (.inl e)
    by_cases q : p l.2 = 0 <;> simp [q, e.not_gt, min_eq_right this, max_eq_left this]

lemma eq_ite_iff_eq_one_iff {a : F} {p : Prop} : a = of_submodule p ↔ (a = 1 ↔ p) := by
  unfold of_submodule; split_ifs with h <;> simp [h] <;> revert a <;> decide

lemma encode_inj_and_conditional_witness {b : (ι → F) → F} {u v o : (ι → F) → Fin n ⊕ K → F} (hb : depends_on_single_coord b) (hu : ∀ k, depends_on_single_coord (u · k))
    (boolean_component_weight : ∀ k, depends_on_single_coord (v · k)) (ho : ∀ k, depends_on_single_coord (o · k)) : expressible_by_small_circuit (13 * (n + card K + 1)) fun x =>
      of_submodule ((a1_2 (u x) = a1_2 (v x) → u x = v x) ∧ o x = conditional_select (b x = 0) (u x) (v x)) := by
  have L : ∀ {f : (ι → F) → Fin n ⊕ K → F}, (∀ k, depends_on_single_coord (f · k)) → ∀ k,
      depends_on_single_coord fun y : ι ⊕ Fin 4 → F => f (fun i => y (.inl i)) k := fun h k => (h k).reindex_2 _
  have W (j : Fin 4) : depends_on_single_coord fun y : ι ⊕ Fin 4 → F => y (.inr j) := depends_on_single_coord.block_to_move _
  have c (i : Fin 4) (t : F) :=
    h_sum_indicator_eq.vector_comparison_complexity n (fun k => L hu (.inl k)) (fun k => L boolean_component_weight (.inl k)) ((W 0).map fun _ => t) (W i)
  have height_zero_one_bound_2 : (0 : F) ≠ 1 := by decide
  refine degree_monotone_circuit_complexity_encoding (sum_elimination_measure (conjunction_measure_additive (conjunction_measure_additive (conjunction_measure_additive (conjunction_measure_additive
    (c 0 0) (c 1 1))
    (measurable_ternary_op (W 2) (W 0) (W 1) fun r s t => (r = 1 ↔ s ≠ 1 ∧ t = 1)))
    (measurable_ternary_op (W 3) (hb.reindex_2 Sum.inl) (W 0) fun r s t => (r = 1 ↔ (s = 0 ↔ t = 1))))
    (universal_quantifier_measure_bound fun k => conjunction_measure_additive (conjunction_measure_additive (measurable_ternary_op (W 2) (L hu k) (L boolean_component_weight k) fun r s t => r = 1 → s = t)
      (measurable_ternary_op (W 3) (L ho k) (L hu k) fun r s t => r = 1 → s = t))
      (measurable_ternary_op (W 3) (L ho k) (L boolean_component_weight k) fun r s t => r ≠ 1 → s = t)))
    (fun x => ![of_submodule (a1_2 (u x) < a1_2 (v x)), of_submodule (a1_2 (u x) ≤ a1_2 (v x)), of_submodule (a1_2 (u x) = a1_2 (v x)),
      of_submodule (b x = 0 ↔ a1_2 (u x) < a1_2 (v x))]) fun x w => ?_)
    (by simp; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  eta_reduce
  refine (and_congr_left' ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ => ?_, ?_⟩).trans (and_congr_right fun h => ?_)
  · rintro rfl; simp [of_submodule, a1_2, height_zero_one_bound_2]; grind
  · subst h
    by_cases hc : (b x = 0 ↔ a1_2 (u x) < a1_2 (v x)) <;> simp [of_submodule, height_zero_one_bound_2, conditional_select, hc, funext_iff] <;> grind
  · funext j; fin_cases j <;> simp [eq_ite_iff_eq_one_iff, a1_2] <;> grind

lemma exists_theta_degree_bound_circuit_complexity_encoding {T σ : ℕ} (ly : List (bool_vec (T + σ) × Fin (T + σ))) : ∀ {ι : Type} (ad : Fin T → ι)
    (it : (ι → F) → bool_vec σ → Fin n ⊕ K → F), (∀ q k, depends_on_single_coord (it · q k)) → ∃ Θ : (bool_vec T → ι → F) → valuation_and_derivative_properties,
    expressible_by_small_shifted_circuit (ly.length * (2 ^ σ * (14 * (n + card K + 1)) + 1)) Θ ∧ ∀ x, (∀ g i, x g (ad i) = g i) →
      Θ x = of_submodule (decomposition_data_permutation_extension (fun a => (ofLex a).1) ly fun p =>
        to_lex_ordering (it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))) := by
  rcases isEmpty_or_nonempty (Fin n ⊕ K) with hK | hK
  · have hP (ly : List (bool_vec (T + σ) × Fin (T + σ))) (f : bool_vec (T + σ) → Fin n ⊕ K → F) :
        decomposition_data_permutation_extension (fun a => (ofLex a).1) ly fun p => to_lex_ordering (f p) := by
      induction ly generalizing f with
      | nil => trivial
      | cons l val_le_sup ih => exact ⟨fun p _ => congrArg to_lex_ordering (Subsingleton.elim _ _), by
          convert ih f using 1; funext p; simp [comparator_step, Subsingleton.elim (f (p + l.1)) (f p)]⟩
    exact fun {_} _ _ _ => ⟨_, complexity_class_axioms_instance.loc constant_one_complexity, fun x _ => by simp [hP, positive_eq_one]⟩
  induction ly with
  | nil => exact fun {_} _ _ _ => ⟨_, complexity_class_axioms_instance.loc constant_one_complexity, fun x _ => by simp [decomposition_data_permutation_extension, positive_eq_one]⟩
  | cons l val_le_sup ih =>
    intro ι ad it is_match_at
    obtain ⟨Θ, hΘ, e⟩ := ih (ι := ι ⊕ bool_vec σ × (Fin n ⊕ K)) (Sum.inl ∘ ad)
      (fun y q k => y (.inr (q, k))) fun _ _ => depends_on_single_coord.block_to_move _
    obtain ⟨l1, choice_q_H_pi_bound⟩ := l
    have : Nonempty (bool_vec T × (ι ⊕ bool_vec σ × (Fin n ⊕ K))) := ⟨(0, .inr (0, hK.some))⟩
    have hb (q : bool_vec σ) : depends_on_single_coord fun y : bool_vec T × (ι ⊕ bool_vec σ × (Fin n ⊕ K)) → F =>
        Fin.append (fun i => y (0, .inl (ad i))) q choice_q_H_pi_bound := by
      induction choice_q_H_pi_bound using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      exacts [depends_on_single_coord.block_to_move _, depends_on_single_coord.const _]
    set a : bool_vec T := fun i => l1 (i.castAdd σ)
    set a' : bool_vec σ := fun i => l1 (i.natAdd T)
    refine ⟨_, complexity_class_axioms_instance.mono (approx_sum_type_extend (approx_mul_circuit_complexity_encoding_3 (approx_product_shift (product_measure_bound fun q => encode_inj_and_conditional_witness (hb q)
      (fun k => (is_match_at q k).reindex_2 fun i => (0, .inl i))
      (fun k => (is_match_at (q + a') k).reindex_2 fun i => (a, .inl i))
      fun k => depends_on_single_coord.block_to_move (0, .inr (q, k)))) hΘ)) ?_, fun x hx => ?_⟩
    · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, List.length_cons,
        show card (bool_vec σ) = 2 ^ σ by simp]
      nlinarith [Nat.zero_le (2 ^ σ)]
    simp only [e, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, hx, add_zero, implies_true,
      ← truth_value_conjunction_multiplicative, ← truth_value_universal_product]
    refine h_sum_indicator_eq.indicator_delta_left (fun g r => conditional_select (Fin.append g r.1 choice_q_H_pi_bound = 0) (it (x g) r.1)
      (it (x (g + a)) (r.1 + a')) r.2) fun b => ?_
    have hl (g : bool_vec T) (q : bool_vec σ) : Fin.append g q + l1 = Fin.append (g + a) (q + a') := by
      ext i; induction i using Fin.addCases <;> simp [a, a']
    simp only [decomposition_data_permutation_extension, encode_ofLex_fst_eq, encode_injective_circuit_complexity_encoding_3, forall_fin_append_iff, hl, Fin.append_left, Fin.append_right,
      funext_iff, Prod.forall, forall_and]
    refine ⟨fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h3, h1, ?_⟩, fun ⟨h3, h1, h2⟩ => ⟨⟨h1, h3⟩, ?_⟩⟩ <;>
      simp only [h3, Fin.append_castAdd_natAdd, encode_periodic_shift_eq (l1, choice_q_H_pi_bound)
        (fun p => it (x fun i => p (i.castAdd σ)) fun i => p (i.natAdd T))
        fun p h => funext (h1 _ _ h)] at h2 ⊢ <;> exact h2

theorem tag_value_interpolation_main : tag_value_interpolation_prop := by
  intro ι J coproduct_type Kv _ _ _ σ T ad tag val left_kernel_of_one_minus_eps ht boolean_component_weight
  rcases isEmpty_or_nonempty J with j_squared_eq_neg_one | j_squared_eq_neg_one
  · exact ⟨_, complexity_class_axioms_instance.loc constant_one_complexity, fun x _ => by simp [positive_eq_one]⟩
  set τ := Nat.clog 2 (card J)
  have h2 : 2 ^ τ ≤ 2 * card J := by
    rcases Nat.lt_or_ge 1 (card J) with h | h
    · have h3 : 2 ^ τ.pred < card J := Nat.pow_pred_clog_lt_self one_lt_two h
      have h4 : 0 < τ := Nat.clog_pos one_lt_two h
      rw [← Nat.succ_pred_eq_of_pos h4, Nat.succ_eq_add_one, pow_succ]
      omega
    · simp [τ, show card J = 1 by have := Fintype.card_pos (α := J); omega]
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := bool_vec τ)
    (by simpa using Nat.le_pow_clog one_lt_two (card J))
  obtain ⟨d, hd⟩ : ∃ d : bool_vec τ → J, d.Surjective := ⟨_, Function.invFun_surjective e.injective⟩
  obtain ⟨ly, hensel_lift_result, hs⟩ := gray_code_binary_enumeration.exists_permutation_with_encoding (T + τ)
  obtain ⟨Θ, hΘ, h_grid_option⟩ := exists_theta_degree_bound_circuit_complexity_encoding (n := card coproduct_type) (K := Kv) ly ad
    (fun y q => Sum.elim (tag y (d q) ∘ (Fintype.equivFin coproduct_type).symm) (val y (d q))) fun q k => by
    cases k <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    exacts [ht _ _, boolean_component_weight _ _]
  refine ⟨Θ, complexity_class_axioms_instance.mono hΘ ?_, fun x hx => ?_⟩
  · have hL : ly.length ≤ (σ + T + 1) ^ 2 :=
      hensel_lift_result.trans (Nat.pow_le_pow_left (by have := Nat.clog_le_of_le_pow left_kernel_of_one_minus_eps; omega) 2)
    nlinarith [Nat.mul_le_mul hL (Nat.add_le_add_right (Nat.mul_le_mul_right
      (14 * (card coproduct_type + card Kv + 1)) h2) 1), Nat.mul_le_mul_left ((σ + T + 1) ^ 2)
      (Nat.mul_pos Fintype.card_pos (by omega) : 1 ≤ card J * (card coproduct_type + card Kv + 1))]
  rw [h_grid_option x hx, hs _ _ _ Prod.Lex.monotone_fst_ofLex]
  refine prop_to_field_indicator_iff ?_
  simp only [encode_ofLex_fst_eq, encode_injective_circuit_complexity_encoding_3, a1_2, Sum.elim_inl, encoding_injective_combinatorics.eq_iff, forall_fin_append_iff,
    (Fintype.equivFin coproduct_type).symm.surjective.injective_comp_right.eq_iff, Fin.append_left,
    Fin.append_right, funext_iff, Sum.forall, Sum.elim_inr, hd.forall]
  exact forall₄_congr fun g q g' q' => by grind

theorem tag_value_consistency_main : tag_value_consistency_prop := by
  intro ι J coproduct_type Kv _ _ _ σ tag val left_kernel_of_one_minus_eps ht boolean_component_weight
  obtain ⟨Θ, hΘ, e⟩ := tag_value_interpolation_main ι J coproduct_type Kv σ 0 Fin.elim0 tag val left_kernel_of_one_minus_eps ht boolean_component_weight
  refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding (reindex_preserves_measure (approx_reindex_product hΘ) Prod.snd) fun x => ?_) (by simp)
  dsimp only
  rw [e _ fun _ i => i.elim0]
  simp

end
end entropy_decomposition_determinant.circuit_complexity_encoding
