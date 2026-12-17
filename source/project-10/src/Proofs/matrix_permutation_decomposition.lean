module
public import Proofs.field_extension_transfer
public import Proofs.derivative_determinant_replacement

@[expose] public section

namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open bounded_height_framework.V.integral_over_ideal
open Fintype (card)

private theorem card_option_prod_fin_bound (B : Type) [Fintype B] (s : ℕ) :
    card (Option (B × Fin s)) ≤ 1 + (s + 1) * card B := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.zero_le (card B)]

private theorem evaluation_is_T_or_xi (X : transcendence_data_diophantine_approximation_framework_2) {B : Type} (ξ : B → Fin X.s → X.K)
    (π : B → Equiv.Perm (Fin X.s)) (o : Option (B × Fin X.s)) (i : Fin X.s) :
    indexed_partial_replacement X ξ π o i = X.T i ∨ ∃ b j, indexed_partial_replacement X ξ π o i = ξ b j := by
  rcases o with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · change partial_replacement X (ξ b ∘ π b) ((k : ℕ) + 1) i = X.T i ∨
      ∃ b' j, partial_replacement X (ξ b ∘ π b) ((k : ℕ) + 1) i = ξ b' j
    unfold partial_replacement
    split_ifs
    · exact Or.inr ⟨b, π b i, rfl⟩
    · exact Or.inl rfl

private theorem swap_decreases_rank_and_preserves_eval (X : transcendence_data_diophantine_approximation_framework_2) (hs : 0 < X.s) {B : Type}
    (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s)) (b : B) (k : Fin X.s) :
    option_index_plus_one (decrement_option_index (some (b, k))) < option_index_plus_one (some (b, k)) ∧
      ∀ i ≠ option_default_index hs (some (b, k)),
        indexed_partial_replacement X ξ π (decrement_option_index (some (b, k))) i = indexed_partial_replacement X ξ π (some (b, k)) i := by
  have kernel_nonzero : ∀ i : Fin X.s, i ≠ k → ((i : ℕ) < k + 1 ↔ (i : ℕ) < k) := fun i hi => by
    have : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
    omega
  by_cases hk : (k : ℕ) = 0
  · rw [decrement_option_index, ite_eq_left hk]
    refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
    change X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
    exact (ite_eq_right (by rw [kernel_nonzero i hi]; omega)).symm
  · rw [decrement_option_index, ite_eq_right hk]
    refine ⟨by simp only [option_index_plus_one]; omega, fun i hi => ?_⟩
    change (if (i : ℕ) < (k : ℕ) - 1 + 1 then (ξ b ∘ π b) i else X.T i) =
      if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
    simp only [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk), kernel_nonzero i hi]

theorem field_basis_decomposition_holds : field_permutation_to_basis := by
  intro std_index_map X hs B _ ξ hξ
  have hT : wronskian_determinant_diophantine_approximation_framework_2_2 X.D X.T ≠ 0 := fun h => by
    simpa [h] using derivative_times_product_equals_one X
  choose π hπ using fun b => std_index_map X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (indexed_partial_replacement X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · change wronskian_determinant_diophantine_approximation_framework_2_2 X.D (partial_replacement X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [derivative_determinant_of_partial_replacement]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, indexed_partial_replacement X ξ π, none, decrement_option_index, option_index_plus_one,
    option_default_index hs, card_option_prod_fin_bound B X.s, evaluation_is_T_or_xi X ξ π, rfl, derivative_times_product_equals_one X,
    fun o => ⟨hη o, derivation_nonzero_implies_nonzero (hη o), ?_⟩, rfl, ?_, fun b => ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact k.isLt
  · rintro (_ | ⟨b, k⟩) kernel_nonzero
    · exact absurd rfl kernel_nonzero
    · exact swap_decreases_rank_and_preserves_eval X hs ξ π b k
  · refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    change (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    exact ite_eq_left (by omega)

end bounded_height_framework.V.algebraic_independence_bounding.Field
