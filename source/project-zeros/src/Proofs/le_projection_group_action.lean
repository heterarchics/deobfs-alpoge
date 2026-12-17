module

public import Proofs.zmod_tuple_bijections
public import Proofs.free_lattice_independence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.sieve_inequality_projections

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem le_projection_bound {Φ Γ Δ : Type} [Fintype Φ] [Fintype Γ] [Fintype Δ] [Nonempty Φ]
    {act : Φ × Γ → Δ → Φ × Γ} {fst_projection_fn : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => fst_projection_fn a d) (hsnd : ∀ p d, (act p d).2 = fst_projection_fn p.2 d)
    {y : approximation_data_field_sieve_construction w (Φ × Γ)} {z : approximation_data_field_sieve_construction w Δ} {δ : ℝ} (h : Le act y z δ) : Le fst_projection_fn (approximation_data_field_sieve_construction.proj y) z δ := by
  have h₁ := matrix_word_data.le_equiv_reindex h (Equiv.prodComm Γ Φ)
  have h₂ := matrix_word_data.le_fst_projection h₀ (fun p d => hsnd (p.2, p.1) d) h₁
  have hn : matrix_word_data.corner_distance_structure (matrix_word_data.push (matrix_word_data.preimage_2 (Equiv.prodComm Γ Φ) (matrix_word_data.equiv_is_valid _) y))
      (approximation_data_field_sieve_construction.proj y) 0 := by
    intro A _
    show dist (matrix_word_data.pushforward_map_predicate_height_bounds _ A) (approximation_data_field_sieve_construction.conditional_operator y A) ≤ 0
    unfold matrix_word_data.pushforward_map_predicate_height_bounds
    split_ifs with hU
    · have hs : uniform_random_variable (shifted_pair hU.choose A) := by
        simpa [shifted_pair] using
          matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (Equiv.prodComm Γ Φ)) _ hU.choose_spec
      rw [approximation_data_field_sieve_construction.proj_y_action_decomp y hU.choose A hs]
      have h_sum_elim_eq : (fun o => (Equiv.prodComm Γ Φ) (shifted_pair A hU.choose o)) = shifted_pair hU.choose A := by
        funext o
        simp [shifted_pair]
      show dist (preserves_truncation A (y.Y fun o => (Equiv.prodComm Γ Φ) (shifted_pair A hU.choose o))) _ ≤ 0
      rw [h_sum_elim_eq, dist_self]
    · have hC : ¬ ∃ C : product_finite_type → Φ, uniform_random_variable (shifted_pair C A) := by
        rintro ⟨C, hC⟩
        exact hU ⟨C, by simpa [shifted_pair] using
          matrix_word_data.composition_preserves_property_predicate_height_bounds (matrix_word_data.equiv_is_valid (Equiv.prodComm Φ Γ)) _ hC⟩
      unfold approximation_data_field_sieve_construction.conditional_operator
      rw [dif_neg hC]
      simp
  have h₃ := matrix_word_data.le_approximate_triangle h₂ hn
  rwa [mul_zero, add_zero] at h₃

end spectral_character_approximation.Filter.sieve_inequality_projections
