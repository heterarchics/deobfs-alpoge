module

public import Proofs.tower_measure_compatibility
public import Proofs.shear_matrix_equidistribution
import Proofs.sigma_decomposition_sum
import Proofs.probabilistic_independence_bounds_4
import Proofs.independent_family_props
import Proofs.convex_finsum_properties

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.sieve_support_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem polynomial_identity_modular (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) (hr : 1 ≤ r) {q' : ℕ} [NeZero q']
    (F : σ → Fin (r + 1) → approximation_data_field_sieve_construction w (ZMod q')) :
    corner_distance_structure (approximation_data_field_sieve_construction.smul (10 * r : ℝ≥0)⁻¹ (preimage_2 (sieve_equidistribution.zmod_product_reindex fun _ : σ × Fin (r + 1) => q')
        (matrix_word_data.equiv_is_valid (sieve_equidistribution.zmod_product_reindex fun _ : σ × Fin (r + 1) => q'))
        (approximation_data_field_sieve_construction.iInf_mem_x fun φ => approximation_data_field_sieve_construction.smul (10 * r : ℝ≥0) (approximation_data_field_sieve_construction.iInf_mem_x fun β : Unit × Fin (r + 1) => F φ β.2))))
      (approximation_data_field_sieve_construction.iInf_mem_x fun α : σ × Fin (r + 1) => F α.1 α.2) 0 := by
  classical
  intro X hX
  have hc : (10 * r : ℝ≥0) ≠ 0 :=
    mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr (by omega))
  have h_bound_100 := (indep_pi_iff (E := fun α o => X o α)).1 hX
  have hN : ∀ α : σ × Fin (r + 1), is_nonpositive_on_special_set ((F α.1 α.2).Y fun o => X o α) ∧
      stabilizer_of_coloring (fun o => X o α) ((F α.1 α.2).Y fun o => X o α) := fun α =>
    ⟨zero_implies_vanishing_under_hypothesis w.A.prod ((F α.1 α.2).mean _ (h_bound_100.1 α)), (F α.1 α.2).fix _ (h_bound_100.1 α)⟩
  obtain ⟨K, hK, term_llixxv, -⟩ := exists_normed_set_containing_family h_bound_100.2 hN
  show dist ((10 * r : ℝ≥0)⁻¹ • span_of_finset_pairwise Finset.univ fun φ : σ => (10 * r : ℝ≥0) •
      span_of_finset_pairwise Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2))
    (span_of_finset_pairwise Finset.univ fun α : σ × Fin (r + 1) => (F α.1 α.2).Y fun o => X o α) ≤ 0
  have e1 : (span_of_finset_pairwise Finset.univ fun φ : σ => (10 * r : ℝ≥0) •
      span_of_finset_pairwise Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2)) =
      (10 * r : ℝ≥0) • span_of_finset_pairwise Finset.univ fun φ : σ =>
        span_of_finset_pairwise Finset.univ fun β : Unit × Fin (r + 1) => (F φ β.2).Y fun o => X o (φ, β.2) :=
    (convex_finset_sum_and_digit_independence.scalar_mul_sum_commutes _ _ _).symm
  have hs := spectral_character_approximation.prime_sum_bounded_measurable.rational_approximation_error_bounds.sigma_decomposition_rational_approximation_error_bounds hK (σ := fun _ : σ => Unit × Fin (r + 1))
    (fun k => (F k.1 k.2.2).Y fun o => X o (k.1, k.2.2)) (fun k => term_llixxv (k.1, k.2.2))
  let e : (Σ _ : σ, Unit × Fin (r + 1)) ≃ σ × Fin (r + 1) :=
    { toFun := fun k => (k.1, k.2.2)
      invFun := fun a => ⟨a.1, ((), a.2)⟩
      left_inv := fun ⟨_, ⟨⟨⟩, _⟩⟩ => rfl
      right_inv := fun _ => rfl }
  have e2 : (span_of_finset_pairwise Finset.univ fun α : σ × Fin (r + 1) => (F α.1 α.2).Y fun o => X o α) =
      span_of_finset_pairwise Finset.univ fun k : (Σ _ : σ, Unit × Fin (r + 1)) => (F k.1 k.2.2).Y fun o => X o (k.1, k.2.2) := by
    rw [← Finset.map_univ_equiv e, convex_finset_sum_and_digit_independence.sum_embedding_map hK e.toEmbedding (fun i _ => term_llixxv _)]
    rfl
  rw [e1, smul_smul, inv_mul_cancel₀ hc, one_smul, e2, hs, dist_self]

end spectral_character_approximation.sieve_construction_estimates.sieve_support_bounds
