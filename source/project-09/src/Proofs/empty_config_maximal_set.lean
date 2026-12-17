import Proofs.dual_extension_height

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.dual_extension_main_theorem

namespace empty_configuration

variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

noncomputable def empty (β : τ → Bool) (x : τ → F) (n : ℕ) : galois_descent_data_galois_descent_heights β x n where
  D := ∅
  R := 0
  small := fun _ h => absurd h (Finset.notMem_empty _)
  zero := fun _ h => absurd h (Finset.notMem_empty _)
  jacobian := by
    have : IsEmpty (∅ : Finset τ) := ⟨fun i => Finset.notMem_empty _ i.2⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  base := fun _ h => absurd h (Finset.notMem_empty _)

end empty_configuration

theorem main_result_25 : empty_configuration := by
  intro τ F _ _ _ β x e U
  classical
  let P : ℕ → Prop := fun j => ∃ S : galois_descent_data_galois_descent_heights β x (iterate_grow e U j), S.D.card = j
  have hP0 : P 0 := ⟨empty_configuration.empty β x _, rfl⟩
  have hbound : ∀ j, P j → j ≤ Fintype.card τ := by
    rintro j ⟨S, hS⟩
    exact hS ▸ Finset.card_le_univ S.D
  obtain ⟨S, hS⟩ : P (Nat.findGreatest P (Fintype.card τ)) := Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨_, S, hS, fun S' hS' => ?_⟩
  have hmem : P (Nat.findGreatest P (Fintype.card τ) + 1) := ⟨S', hS'⟩
  have hle := hbound _ hmem
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hle hmem

end bounded_height_framework.decomposition_data_divisor_weight_renamings.dual_extension_main_theorem
