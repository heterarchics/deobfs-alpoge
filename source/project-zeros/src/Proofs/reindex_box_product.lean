module

public import Proofs.lwe_rounding_error
public import Proofs.sieve_predicate_ops
public import Proofs.equivariance_invariants
public import Proofs.pi_type_equiv_invariance

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.reindex_box_product

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

def swap_pi_equiv (N : ℕ) (τ : Type) (q : ℕ) : (∀ _k : τ × Fin N, ZMod q) ≃ (Box fun _ : Fin N × τ => q) where
  toFun X p := X (p.2, p.1)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

def reindex_boxed_vector {w : main_construction_data_additive_combinatorics_sieve} (N : ℕ) {τ : Type} [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q]
    (y : approximation_data_field_sieve_construction w (Box fun _ : τ => q)) : approximation_data_field_sieve_construction w (∀ _k : τ × Fin N, ZMod q) :=
  matrix_word_data.preimage_2 (swap_pi_equiv N τ q) (matrix_word_data.equiv_is_valid (swap_pi_equiv N τ q)) (lift_box_to_sum N y)

theorem reindex_preserves_scatter_bound {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {N : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q]
    {p : τ → ℕ → ℝ → ℝ≥0} {y : approximation_data_field_sieve_construction w (Box fun _ : Fin N × τ => q)} {lo U δ : ℝ}
    (h : zmod_equidistribution_main.lwe_rounding_error_bound sc (fun k : Fin N × τ => p k.2) y lo U δ) :
    zmod_equidistribution_main.lwe_rounding_error_bound sc (fun k : τ × Fin N => p k.1) (matrix_word_data.preimage_2 (swap_pi_equiv N τ q) (matrix_word_data.equiv_is_valid _) y) lo U δ := by
  intro Q _ hQ log_p_le_bound J
  have hi := h (fun k : Fin N × τ => Q (k.2, k.1)) (fun k => hQ (k.2, k.1)) (fun k => log_p_le_bound (k.2, k.1))
    (fun k => J (k.2, k.1))
  have hcard : (Fintype.card (Fin N × τ) : ℝ) = Fintype.card (τ × Fin N) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
  rw [hcard] at hi
  let f : (∀ k : τ × Fin N, ZMod (Q k)) ≃ (∀ k : Fin N × τ, ZMod (Q (k.2, k.1))) :=
    { toFun := fun a k => a (k.2, k.1)
      invFun := fun b k => b (k.2, k.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hl := equivariance_and_type_transport.le_preserved_under_equiv (act := zmod_shift_add) (act' := zmod_shift_add) f (swap_pi_equiv N τ q) (fun _ _ => rfl) hi
  refine equivariance_and_type_transport.le_witness_independence (fun A hA => ?_) hl
  exact pi_congr_invariance.pi_congr_equiv_invariance (Equiv.prodComm τ (Fin N)) (fun k => (J k).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) A hA

end spectral_character_approximation.sieve_construction_estimates.sieve_iteration_core.reindex_box_product
