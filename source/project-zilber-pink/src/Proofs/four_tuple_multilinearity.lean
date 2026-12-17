module

public import Proofs.dyadic_decomposition_conjecture
public import Proofs.tensor_contraction_bounds

@[expose] public section

open Finset

namespace entropy_decomposition_determinant.approximation_lower_bounds.tensor_sign_decomposition
open circuit_complexity_encoding

private theorem four_fold_sum_factorization {β : Fin 4 → Type} [∀ e, Fintype (β e)]
    (f : β 0 → β 1 → β 2 → β 3 → ℤ) :
    ∑ y : ∀ e, β e, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  iterate 4
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_unique]
  rfl

theorem sign_type_multilinearity {X : Type} {p q : ℕ}
    (T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ q) → SignType) :
    tensor_sign_decomposition_2 (augmented_label := fun _ => X) implies_next ![p, p, q, q] (dual_base_change T) := by
  refine ⟨fun v x y => T v x (![y 0, y 0, y 1, y 1] v) (![y 2, y 3, y 3, y 2] v),
    fun v x y y' h => ?_, fun x => ?_⟩
  · fin_cases v
    · simp [h 0 ⟨false, rfl⟩, h 2 ⟨false, rfl⟩]
    · simp [h 0 ⟨true, rfl⟩, h 3 ⟨false, rfl⟩]
    · simp [h 1 ⟨false, rfl⟩, h 3 ⟨true, rfl⟩]
    · simp [h 1 ⟨true, rfl⟩, h 2 ⟨true, rfl⟩]
  · simp only [dual_base_change, Fin.prod_univ_four]
    exact (four_fold_sum_factorization (β := fun e => Fin (2 ^ ![p, p, q, q] e)) fun a b c d =>
      (T 0 (x 0) a c : ℤ) * T 1 (x 1) a d * T 2 (x 2) b d * T 3 (x 3) b c).symm

end entropy_decomposition_determinant.approximation_lower_bounds.tensor_sign_decomposition
