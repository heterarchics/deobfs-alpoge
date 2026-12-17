module

public import Proofs.sieve_support_threshold
public import Proofs.grid_index_construction
public import Proofs.frequency_window_major_arc
public import Proofs.solution_transport_bounds
public import Proofs.admissible_function_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.reindexing_and_parameter_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools spectral_character_approximation.main_sieve_estimate.bounded_index_compression

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}

theorem nonempty_reindexing_product_type {h₀ N₂ N₃ N₄ : ℕ} (F : ℕ → ℕ) {D R o ε : ℝ}
    (s : approximation_data_admissible_function_sieve w sc h η
      (fun p : Fin N₄ × (((Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃) =>
        subexponential_matrix.wrapped_shifted_frequency_grid r (fun t : Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1) p.2.1)
      (fun p => 2 ^ F (p.2.1.2 : ℕ)) D R o ε) :
    Nonempty (approximation_data_admissible_function_sieve w sc h η
      (subexponential_matrix.wrapped_shifted_frequency_grid r fun t : Fin (grid_index_bounds.grid_size β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1)
      (subexponential_matrix.power_of_two_from_index r F) D R o ε) := by
  classical
  obtain ⟨eK⟩ : Nonempty (((Φ × Fin N₂) × Fin N₃) × Fin N₄ ≃ Fin (Fintype.card Φ * N₂ * N₃ * N₄)) :=
    ⟨((((((Fintype.equivFin Φ).prodCongr (Equiv.refl (Fin N₂))).trans finProdFinEquiv).prodCongr
      (Equiv.refl (Fin N₃))).trans finProdFinEquiv).prodCongr (Equiv.refl (Fin N₄))).trans finProdFinEquiv⟩
  obtain ⟨s', -⟩ := transport_across_equiv_bounded_index_compression
    ({ toFun := fun a => ((eK.symm a.1.2).2, (((a.1.1, (eK.symm a.1.2).1.1), a.2), (eK.symm a.1.2).1.2))
       invFun := fun p => ((p.2.1.1.1, eK ((p.2.1.1.2, p.2.2), p.1)), p.2.1.2)
       left_inv := fun a => by simp
       right_inv := fun p => by simp } :
      (Fin (grid_index_bounds.grid_size β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1) ≃
        Fin N₄ × (((Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) × Fin N₃)) s
  obtain ⟨s'', -⟩ := approximation_data_admissible_function_sieve.eq_subst_admissible_function_sieve
    (P' := subexponential_matrix.wrapped_shifted_frequency_grid r fun t : Fin (grid_index_bounds.grid_size β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1) (funext fun a => rfl) s'
  exact ⟨s''⟩

theorem sum_reindexing_equality {h₀ N₂ N₃ N₄ : ℕ} (F : ℕ → ℕ) :
    ∑ α : (Fin (grid_index_bounds.grid_size β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄)) × Fin (r + 1),
        grid_function_type.wt (subexponential_matrix.wrapped_shifted_frequency_grid r (fun t : Fin (grid_index_bounds.grid_size β r h₀) × Fin (Fintype.card Φ * N₂ * N₃ * N₄) =>
          grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1) α) η r 0 (subexponential_matrix.log_threshold_exponent η) * (F α.2 : ℝ) =
      (N₃ * N₄ : ℝ) * ∑ α : (Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        grid_function_type.wt (subexponential_matrix.wrapped_shifted_frequency_grid r (fun t : Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1) α) η r 0
          (subexponential_matrix.log_threshold_exponent η) * (F α.2 : ℝ) := by
  classical
  have key : ∀ (Λ' : Type) [Fintype Λ'] (G : Fin (grid_index_bounds.grid_size β r h₀) → Fin (r + 1) → ℝ),
      ∑ a : (Fin (grid_index_bounds.grid_size β r h₀) × Λ') × Fin (r + 1), G a.1.1 a.2 = (Fintype.card Λ' : ℝ) * ∑ t, ∑ l, G t l := by
    intro Λ' _ G
    simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have h1 := key (Fin (Fintype.card Φ * N₂ * N₃ * N₄)) (fun (t : Fin (grid_index_bounds.grid_size β r h₀)) (l : Fin (r + 1)) => grid_function_type.wt (subexponential_matrix.wrapped_shifted_frequency_grid r (fun t' : Fin (grid_index_bounds.grid_size β r h₀) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t') (t, l)) η r 0 (subexponential_matrix.log_threshold_exponent η) * (F l : ℝ))
  have h2 := key (Φ × Fin N₂) (fun (t : Fin (grid_index_bounds.grid_size β r h₀)) (l : Fin (r + 1)) => grid_function_type.wt (subexponential_matrix.wrapped_shifted_frequency_grid r (fun t' : Fin (grid_index_bounds.grid_size β r h₀) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t') (t, l)) η r 0 (subexponential_matrix.log_threshold_exponent η) * (F l : ℝ))
  refine Eq.trans h1 (Eq.trans ?_ (congrArg (fun z => (N₃ * N₄ : ℝ) * z) h2).symm)
  rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin]
  push_cast
  ring

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.reindexing_and_parameter_bounds
