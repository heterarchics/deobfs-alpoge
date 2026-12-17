module

public import Proofs.bounded_approximation_entropy

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] {E : Type} [Fintype E]
  [DecidableEq E] {en : E → Bool → V} {A B : E → Type} [∀ e, Fintype (A e)]
  [∀ e, DecidableEq (A e)] [∀ e, Fintype (B e)]
  [∀ e, DecidableEq (B e)] {S : (∀ v, X v) → ℚ}

def encoding_agreement (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Prop :=
  ∀ e b, en e b = v → y e = y' e

instance (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Decidable (encoding_agreement en v y y') := by
  unfold encoding_agreement; infer_instance

theorem tensor_decomposition_formula (T : ∀ v, X v → (∀ e, A e) → ℚ) (x : ∀ v, X v) :
    factor_sum_product T (edge_indicator en A) x =
      ∑ y : ∀ e, A e, ∏ v, ∑ w, if encoding_agreement en v w y then T v (x v) w else 0 := by
  simp only [factor_sum_product, edge_indicator, Fintype.prod_sum, Fintype.prod_ite_zero]
  rw [sum_comm]
  refine Fintype.sum_congr _ _ fun z => ?_
  rw [Fintype.sum_eq_single fun e => z (en e false) e, mul_ite, mul_one, mul_zero]
  · refine if_congr ⟨fun h v e b hb => ?_, fun h e => (h _ e true rfl).symm⟩ rfl rfl
    subst hb; cases b
    exacts [rfl, (h e).symm]
  · exact fun y hy => if_neg fun h => hy (funext fun e => (h _ e false rfl).symm)

theorem integer_factorizable.existence_of_K_n (h : integer_factorizable S (edge_indicator en A)) : ∃ a : ∀ v, X v → (∀ e, A e) → ℤ,
    (∀ v x y y', encoding_agreement en v y y' → a v x y = a v x y') ∧
      ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨fun v x y => ∑ w, if encoding_agreement en v w y then T v x w else 0,
    fun v x y y' h => sum_congr rfl fun w _ => if_congr ?_ rfl rfl, fun x => ?_⟩
  · exact forall₃_congr fun e b hb => by rw [h e b hb]
  · simp [hT, tensor_decomposition_formula]

theorem integer_factorizable.integer_realization_backward [∀ e, Nonempty (A e)] (a : ∀ v, X v → (∀ e, A e) → ℤ)
    (ha : ∀ v x y y', encoding_agreement en v y y' → a v x y = a v x y')
    (h : ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ)) :
    integer_factorizable S (edge_indicator en A) := by
  let y₀ : ∀ e, A e := fun _ => Classical.arbitrary _
  refine ⟨fun v x w => if ∀ e, (∀ b, en e b ≠ v) → w e = y₀ e then a v x w else 0, fun x => ?_⟩
  simp only [h, tensor_decomposition_formula]
  refine sum_congr rfl fun y _ => prod_congr rfl fun v _ => ?_
  have hw : encoding_agreement en v (fun e => if ∃ b, en e b = v then y e else y₀ e) y :=
    fun e b hb => if_pos ⟨b, hb⟩
  have h0 : ∀ e, (∀ b, en e b ≠ v) → (if ∃ b, en e b = v then y e else y₀ e) = y₀ e :=
    fun e he => if_neg fun ⟨b, hb⟩ => he b hb
  rw [Fintype.sum_eq_single (fun e => if ∃ b, en e b = v then y e else y₀ e), if_pos hw]
  · dsimp only
    rw [if_pos h0, ha v _ _ _ hw]
  intro w kernel_nonzero
  by_cases hs : encoding_agreement en v w y
  · rw [if_pos hs, if_neg, Int.cast_zero]
    refine fun h0 => kernel_nonzero (funext fun e => ?_)
    split_ifs with he
    · obtain ⟨b, hb⟩ := he; exact hs e b hb
    · exact h0 e fun b hb => he ⟨b, hb⟩
  · rw [if_neg hs]

theorem integer_factorizable.local_integer_realization [∀ e, Nonempty (A e)] {F : Type} [Fintype F] (loc : F → V)
    (a : ∀ f, X (loc f) → (∀ e, A e) → ℤ)
    (ha : ∀ f x y y', encoding_agreement en (loc f) y y' → a f x y = a f x y')
    (h : ∀ x, S x = ∑ y, ∏ f, (a f (x (loc f)) y : ℚ)) : integer_factorizable S (edge_indicator en A) := by
  refine integer_factorizable.integer_realization_backward (fun v x y => ∏ f, if hf : loc f = v then a f (hf ▸ x) y else 1)
    (fun v x y y' hs => prod_congr rfl fun f _ => ?_) fun x => ?_
  · split_ifs with hf
    · subst hf; exact ha _ _ _ _ hs
    · rfl
  · rw [h]
    refine sum_congr rfl fun y _ => ?_
    simp only [← Int.cast_prod]
    rw [prod_comm]
    exact congrArg _ (prod_congr rfl fun f _ =>
      ((Fintype.prod_eq_single (loc f) fun v boolean_component_weight => dif_neg (Ne.symm boolean_component_weight)).trans (dif_pos rfl)).symm)

theorem encoding_span_via_cardinality {E' : Type} [Fintype E'] [DecidableEq E'] {A : E' → Type}
    [∀ e, Fintype (A e)] [∀ e, DecidableEq (A e)] (r : E' → E)
    (h : ∀ e, ∏ e' with r e' = e, Fintype.card (A e') ≤ Fintype.card (B e)) :
    integer_factorizable (edge_indicator (fun e' => en (r e')) A) (edge_indicator en B) := by
  have hφ : ∀ e, Nonempty ((∀ e' : {e' // r e' = e}, A e') ↪ B e) := fun e =>
    Function.Embedding.nonempty_of_card_le <| by
      rw [Fintype.card_pi]
      exact (prod_subtype (univ.filter fun e' => r e' = e) (by simp)
        fun e' => Fintype.card (A e')).symm.trans_le (h e)
  let φ := fun e => (hφ e).some
  refine integer_factorizable.sub' (fun _ z e => φ e fun e' => z e'.1) fun z => ?_
  simp only [edge_indicator]
  refine if_congr ⟨fun hz e => congrArg (φ e) (funext fun e' => ?_), fun hz e' => ?_⟩ rfl rfl
  · have := hz e'.1
    rwa [e'.2] at this
  · exact congrFun ((φ (r e')).injective (hz (r e'))) ⟨e', rfl⟩

theorem encoding_span_by_card_comparison (h : ∀ e, Fintype.card (A e) ≤ Fintype.card (B e)) :
    integer_factorizable (edge_indicator en A) (edge_indicator en B) :=
  encoding_span_via_cardinality id fun e => by simpa [filter_eq'] using h e

abbrev factorizable_with_finite_types (en : E → Bool → V) (S : (∀ v, X v) → ℚ) (n : E → ℕ) : Prop :=
  integer_factorizable S (edge_indicator en fun e => Fin (n e))

variable [∀ v, Fintype (X v)] {n n' : E → ℕ}

theorem factorizable_with_finite_types.integrable_zero_2 [Nonempty V] : factorizable_with_finite_types en (0 : (∀ v, X v) → ℚ) n := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨0, fun x => by simp [factor_sum_product, prod_eq_zero (mem_univ v)]⟩

theorem factorizable_with_finite_types.one_2 : factorizable_with_finite_types en (1 : (∀ v, X v) → ℚ) fun _ => 1 :=
  integer_factorizable.sub' (fun _ _ _ => 0) fun _ => by simp [edge_indicator]

theorem factorizable_with_finite_types.mono (h : factorizable_with_finite_types en S n) (hn : ∀ e, n e ≤ n' e) : factorizable_with_finite_types en S n' :=
  integer_factorizable.trans h (encoding_span_by_card_comparison fun e => by simpa using hn e)

protected theorem factorizable_with_finite_types.proj_second_component {Y : V → Type} [∀ v, Fintype (Y v)] {T : (∀ v, Y v) → ℚ}
    (h : factorizable_with_finite_types en S n) (h' : factorizable_with_finite_types en T n') : factorizable_with_finite_types en (proj_second_component S T) fun e => n e * n' e :=
  ((integer_factorizable.proj_second_component h h').trans (integer_factorizable.sub' (fun _ z e => (z.1 e, z.2 e)) fun z => by
    simp only [entropy_decomposition_determinant.proj_second_component, edge_indicator, Prod.ext_iff, forall_and, ite_zero_mul_ite_zero, mul_one])).trans
    (encoding_span_by_card_comparison (A := fun e => Fin (n e) × Fin (n' e)) fun e => by simp)

protected theorem factorizable_with_finite_types.indexed_mul {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {n : ι → E → ℕ}
    (h : ∀ i, factorizable_with_finite_types en (S i) (n i)) : factorizable_with_finite_types en (indexed_mul S) fun e => ∏ i, n i e :=
  ((integer_factorizable.indexed_mul h).trans (integer_factorizable.sub' (fun _ z e i => z i e) fun z => by
    simp only [indexed_mul, edge_indicator, Fintype.prod_boole, funext_iff]
    exact if_congr forall_comm rfl rfl)).trans
    (encoding_span_by_card_comparison (A := fun e => ∀ i, Fin (n i e)) fun e => by simp)

end entropy_decomposition_determinant
