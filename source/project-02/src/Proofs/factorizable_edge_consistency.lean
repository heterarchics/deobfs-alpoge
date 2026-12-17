module

public import Proofs.bounded_approximation_4

@[expose] public section

open Finset

namespace entropy_decomposition_determinant

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] {E : Type} [Fintype E] [DecidableEq E]
  {en : E → Bool → V} {A B : E → Type} [∀ e, Fintype (A e)] [∀ e, DecidableEq (A e)] [∀ e, Fintype (B e)]
  [∀ e, DecidableEq (B e)] {S : (∀ v, X v) → ℚ}

def edge_consistent (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Prop := ∀ e b, en e b = v → y e = y' e

instance (en : E → Bool → V) (v : V) (y y' : ∀ e, A e) : Decidable (edge_consistent en v y y') := by
  unfold edge_consistent; infer_instance

theorem factorization_sum_formula (T : ∀ v, X v → (∀ e, A e) → ℚ) (x : ∀ v, X v) :
    tensor_contraction T (edge_indicator en A) x = ∑ y : ∀ e, A e, ∏ v, ∑ w, if edge_consistent en v w y then T v (x v) w else 0 := by
  simp only [tensor_contraction, prod_univ_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [prod_ite_zero, mem_univ, true_imp_iff]
  rw [Fintype.sum_eq_single fun e => z (en e false) e]
  · have : (∀ v, edge_consistent en v (z v) fun e => z (en e false) e) ↔ ∀ e, z (en e false) e = z (en e true) e := by
      refine ⟨fun h e => (h _ e true rfl).symm, ?_⟩
      rintro h _ e (_ | _) rfl
      exacts [rfl, (h e).symm]
    simp [edge_indicator, this]
  · intro y hy
    exact ite_eq_right fun h => hy (funext fun e => (h _ e false rfl).symm)

theorem integer_representable.finite_bounded_matrix_family (h : integer_representable S (edge_indicator en A)) : ∃ a : ∀ v, X v → (∀ e, A e) → ℤ,
    (∀ v x y y', edge_consistent en v y y' → a v x y = a v x y') ∧ ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ) := by
  obtain ⟨T, hT⟩ := h
  refine ⟨fun v x y => ∑ w, if edge_consistent en v w y then T v x w else 0, fun v x y y' h => ?_, fun x => ?_⟩
  · refine sum_congr rfl fun w _ => if_congr ?_ rfl rfl
    exact forall₃_congr fun e b he => by rw [h e b he]
  · simp only [hT, factorization_sum_formula, Int.cast_sum, Int.cast_ite, Int.cast_zero]

theorem integer_representable.bounded_ratio_of_integer_matrix [∀ e, Nonempty (A e)] (a : ∀ v, X v → (∀ e, A e) → ℤ)
    (ha : ∀ v x y y', edge_consistent en v y y' → a v x y = a v x y') (h : ∀ x, S x = ∑ y, ∏ v, (a v (x v) y : ℚ)) :
    integer_representable S (edge_indicator en A) := by
  obtain ⟨y₀⟩ : Nonempty (∀ e, A e) := inferInstance
  refine ⟨fun v x w => if ∀ e, (∀ b, en e b ≠ v) → w e = y₀ e then a v x w else 0, fun x => ?_⟩
  rw [h, factorization_sum_formula]
  refine sum_congr rfl fun y _ => prod_congr rfl fun v _ => ?_
  beta_reduce
  have hs : edge_consistent en v (fun e => if ∀ b, en e b ≠ v then y₀ e else y e) y :=
    fun e b he => ite_eq_right fun h => h b he
  rw [Fintype.sum_eq_single fun e => if ∀ b, en e b ≠ v then y₀ e else y e]
  · rw [ite_eq_left hs, ite_eq_left fun e he => ite_eq_left he, ha v _ _ _ hs]
  · intro w hw
    split_ifs with h1 h2
    · refine absurd (funext fun e => ?_) hw
      split_ifs with he
      · exact h2 e he
      · push Not at he
        exact he.elim (h1 e)
    · simp
    · rfl

theorem integer_representable.factorizable_via_local_coefficients [∀ e, Nonempty (A e)] {F : Type} [Fintype F] (loc : F → V)
    (a : ∀ f, X (loc f) → (∀ e, A e) → ℤ) (ha : ∀ f x y y', edge_consistent en (loc f) y y' → a f x y = a f x y')
    (h : ∀ x, S x = ∑ y, ∏ f, (a f (x (loc f)) y : ℚ)) : integer_representable S (edge_indicator en A) := by
  refine integer_representable.bounded_ratio_of_integer_matrix (fun v x y => ∏ f, if hf : loc f = v then a f (hf ▸ x) y else 1)
    (fun v x y y' hy => prod_congr rfl fun f _ => ?_) fun x => ?_
  · split_ifs with hf
    · subst hf
      exact ha f _ _ _ hy
    · rfl
  · rw [h]
    refine sum_congr rfl fun y _ => ?_
    simp only [← Int.cast_prod]
    rw [prod_comm]
    refine congrArg _ (prod_congr rfl fun f _ => ?_)
    rw [Fintype.prod_eq_single (loc f)]
    · simp
    · exact fun v frame_derivative_formula => dite_eq_right frame_derivative_formula.symm

theorem factorizable_via_card_bound {E' : Type} [Fintype E'] [DecidableEq E'] {A : E' → Type} [∀ e, Fintype (A e)]
    [∀ e, DecidableEq (A e)] (r : E' → E)
    (h : ∀ e, ∏ e' with r e' = e, Fintype.card (A e') ≤ Fintype.card (B e)) :
    integer_representable (edge_indicator (fun e' => en (r e')) A) (edge_indicator en B) := by
  have hι : ∀ e, Nonempty ((∀ e' : {e' // r e' = e}, A e') ↪ B e) := fun e => by
    refine Function.Embedding.nonempty_of_card_le (le_of_eq_of_le ?_ (h e))
    rw [Fintype.card_pi, prod_subtype (F := inferInstance) (p := fun e' => r e' = e) _ (by simp)]
  obtain ⟨ι⟩ : Nonempty (∀ e, (∀ e' : {e' // r e' = e}, A e') ↪ B e) := inferInstance
  refine integer_representable.sub' (fun _ z e => ι e fun e' => z e') fun z => if_congr ?_ rfl rfl
  simp only [EmbeddingLike.apply_eq_iff_eq, funext_iff]
  exact ⟨fun h e e' => by have := h e'; rwa [e'.2] at this, fun h e' => h _ ⟨e', rfl⟩⟩

theorem factorizable_of_pointwise_card_le (h : ∀ e, Fintype.card (A e) ≤ Fintype.card (B e)) : integer_representable (edge_indicator en A) (edge_indicator en B) :=
  factorizable_via_card_bound id fun e => by simpa [filter_eq'] using h e

abbrev factorizable_with_finite_types (en : E → Bool → V) (S : (∀ v, X v) → ℚ) (n : E → ℕ) : Prop :=
  integer_representable S (edge_indicator en fun e => Fin (n e))

variable [∀ v, Fintype (X v)] {n n' : E → ℕ}

theorem factorizable_with_finite_types.zero_2 [Nonempty V] : factorizable_with_finite_types en (0 : (∀ v, X v) → ℚ) n :=
  ⟨fun _ _ _ => 0, fun _ => by simp [tensor_contraction]⟩

theorem factorizable_with_finite_types.multiset_nil : factorizable_with_finite_types en (1 : (∀ v, X v) → ℚ) fun _ => 1 :=
  integer_representable.sub' (fun _ _ _ => 0) fun _ => by simp [edge_indicator]

theorem factorizable_with_finite_types.mono (h : factorizable_with_finite_types en S n) (hn : ∀ e, n e ≤ n' e) : factorizable_with_finite_types en S n' :=
  h.trans (factorizable_of_pointwise_card_le (by simpa using hn))

protected theorem factorizable_with_finite_types.add_params {Y : V → Type} [∀ v, Fintype (Y v)] {T : (∀ v, Y v) → ℚ} (h : factorizable_with_finite_types en S n)
    (h' : factorizable_with_finite_types en T n') : factorizable_with_finite_types en (add_params S T) fun e => n e * n' e := by
  have h1 : integer_representable (add_params (edge_indicator en fun e => Fin (n e)) (edge_indicator en fun e => Fin (n' e)))
      (edge_indicator en fun e => Fin (n e) × Fin (n' e)) :=
    integer_representable.sub' (fun _ z e => (z.1 e, z.2 e)) fun z => by
      simp only [add_params, edge_indicator, Prod.mk.injEq, forall_and, ite_and, ite_mul, one_mul, zero_mul]
  exact ((integer_representable.add_params h h').trans h1).trans (factorizable_of_pointwise_card_le (by simp))

protected theorem factorizable_with_finite_types.indexed_mul {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {S : ∀ i, (∀ v, X i v) → ℚ} {n : ι → E → ℕ} (h : ∀ i, factorizable_with_finite_types en (S i) (n i)) :
    factorizable_with_finite_types en (indexed_mul S) fun e => ∏ i, n i e := by
  have h1 : integer_representable (indexed_mul fun i => edge_indicator en fun e => Fin (n i e)) (edge_indicator en fun e => ∀ i, Fin (n i e)) :=
    integer_representable.sub' (fun _ z e i => z i e) fun z => by
      simp only [indexed_mul, edge_indicator, prod_ite_zero, mem_univ, true_imp_iff, prod_const_one, funext_iff]
      exact if_congr forall_comm rfl rfl
  exact ((integer_representable.indexed_mul h).trans h1).trans (factorizable_of_pointwise_card_le (by simp))

end entropy_decomposition_determinant
