module
public import Proofs.field_extension_transfer
public import Proofs.derivative_determinant_replacement

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.Field
open bounded_height_framework.V.integral_over_ideal
open Fintype (card)

private theorem card_option_prod_fin_le (B : Type) [Fintype B] (s : ℕ) :
    card (Option (B × Fin s)) ≤ 1 + (s + 1) * card B := by
  rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  nlinarith [Nat.zero_le (card B)]

private theorem output_is_either_T_or_xi (X : transcendence_data_diophantine_approximation_framework_2) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s))
    (o : Option (B × Fin X.s)) (i : Fin X.s) :
    indexed_partial_replacement X ξ π o i = X.T i ∨ ∃ b j, indexed_partial_replacement X ξ π o i = ξ b j := by
  rcases o with _ | ⟨b, k⟩
  · exact Or.inl rfl
  · simp only [indexed_partial_replacement, partial_replacement, Function.comp_apply]
    split_ifs
    · exact Or.inr ⟨b, π b i, rfl⟩
    · exact Or.inl rfl

private theorem decreases_and_preserves_values (X : transcendence_data_diophantine_approximation_framework_2) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s))
    (hs : 0 < X.s) (o : Option (B × Fin X.s)) (kernel_nonzero_3 : o ≠ none) :
    option_index_plus_one (decrement_option_index o) < option_index_plus_one o ∧
      ∀ i ≠ option_default_index hs o, indexed_partial_replacement X ξ π (decrement_option_index o) i = indexed_partial_replacement X ξ π o i := by
  rcases o with _ | ⟨b, k⟩
  · exact absurd rfl kernel_nonzero_3
  · by_cases hk : (k : ℕ) = 0
    · have hp : decrement_option_index (some (b, k)) = none := ite_eq_left hk
      rw [hp]
      refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
      have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
      have hlt : ¬ (i : ℕ) < (k : ℕ) + 1 := by omega
      show X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
      rw [ite_eq_right hlt]
    · have hp : decrement_option_index (some (b, k)) =
          some (b, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) := ite_eq_right hk
      rw [hp]
      refine ⟨?_, fun i hi => ?_⟩
      · show (k : ℕ) - 1 + 1 < (k : ℕ) + 1
        omega
      · have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
        have hiff : ((i : ℕ) < (k : ℕ) - 1 + 1 ↔ (i : ℕ) < (k : ℕ) + 1) := by omega
        show (if (i : ℕ) < (k : ℕ) - 1 + 1 then (ξ b ∘ π b) i else X.T i) =
          if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
        by_cases h : (i : ℕ) < (k : ℕ) + 1
        · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
        · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]

theorem field_prop_matrix_permutation_implies_basis_decomposition : field_permutation_to_basis := by
  intro std_index_map X hs B _ ξ hξ
  have hT : wronskian_determinant_diophantine_approximation_framework_2_2 X.D X.T ≠ 0 := by
    intro h
    have h1 := derivative_times_product_equals_one X
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  choose π hπ using fun b => std_index_map X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, wronskian_determinant_diophantine_approximation_framework_2_2 X.D (indexed_partial_replacement X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · show wronskian_determinant_diophantine_approximation_framework_2_2 X.D (partial_replacement X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [derivative_determinant_of_partial_replacement]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, indexed_partial_replacement X ξ π, none, decrement_option_index, option_index_plus_one, option_default_index hs,
    card_option_prod_fin_le B X.s, output_is_either_T_or_xi X ξ π, rfl, derivative_times_product_equals_one X,
    fun o => ⟨hη o, nonzero_derivatives_imply_nonzero_entries (hη o), ?_⟩, rfl, decreases_and_preserves_values X ξ π hs, fun b => ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_of_lt k.isLt
  · refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    have hi : (i : ℕ) < X.s - 1 + 1 := by
      have := i.isLt
      omega
    show (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    rw [ite_eq_left hi]

end bounded_height_framework.V.algebraic_independence_bounding.Field
