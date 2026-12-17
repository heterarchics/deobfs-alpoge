module

public import Proofs.weight_sieve_construction
public import Proofs.sieve_equidistribution_estimate
import Proofs.probabilistic_independence_bounds_4
import Proofs.independent_family_props
import Proofs.convex_finsum_properties
import Proofs.finset_sum_cone_lemmas

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.sieve_support_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data

theorem sieve_multilinear_bound (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {q : ℕ} [NeZero q]
    {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ φ, w.field_sieve_data sc q (a φ)) :
    corner_distance_structure (lift_box_element r (approximation_data_field_sieve_construction.iInf_mem_x fun φ => (J φ).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction))
      (sieve_equidistribution.scaled_zmod_module (Q := fun _ : σ × Fin (r + 1) => q) 0 fun α => J α.1) 0 := by
  classical
  intro X hX
  set V : σ × Fin (r + 1) → product_finite_type → ZMod q := fun α o => X o α
  obtain ⟨hV, h_ae_linear⟩ := indep_pi_iff.1 (show uniform_random_variable fun o α => V α o from hX)
  obtain ⟨𝒦, hK, hmem, -⟩ := exists_normed_set_containing_family h_ae_linear (x := fun α => (J α.1).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (V α))
    (fun α => ⟨zero_implies_vanishing_under_hypothesis w.A.prod ((J α.1).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.mean _ (hV α)), (J α.1).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.fix _ (hV α)⟩)
  have e : (lift_box_element r (approximation_data_field_sieve_construction.iInf_mem_x fun φ => (J φ).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X =
      (sieve_equidistribution.scaled_zmod_module (Q := fun _ : σ × Fin (r + 1) => q) 0 fun α => J α.1).Y X := by
    show (span_of_finset_pairwise Finset.univ fun l : Fin (r + 1) => ((r - (l : ℕ) : ℕ) : ℝ≥0) •
        span_of_finset_pairwise Finset.univ fun φ : σ => (J φ).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (V (φ, l))) =
      span_of_finset_pairwise Finset.univ fun α : σ × Fin (r + 1) =>
        (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0) • (J α.1).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (V α)
    simp only [add_zero]
    have hu : ∀ α : σ × Fin (r + 1), ((r - (α.2 : ℕ) : ℕ) : ℝ≥0) • (J α.1).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (V α) ∈ 𝒦 :=
      fun α => hK.smul _ _ (hmem α)
    rw [hK.finset_sum_embedding (Equiv.prodComm (Fin (r + 1)) σ).toEmbedding hu
      (fun α hα => absurd ⟨(Equiv.prodComm (Fin (r + 1)) σ).symm α,
        (Equiv.prodComm (Fin (r + 1)) σ).apply_symm_apply α⟩ hα),
]
    refine Eq.symm ((hK.finset_sum_fubini (τ := σ)
      (w := fun p : Fin (r + 1) × σ => ((r - (p.1 : ℕ) : ℕ) : ℝ≥0) • (J p.2).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (V (p.2, p.1)))
      (fun p => hu (p.2, p.1))).trans ?_)
    congr 1
    funext l
    exact (entropy_decomposition_determinant.probabilistic_independence_bounds.scalar_mul_sum_commutes ((r - (l : ℕ) : ℕ) : ℝ≥0) Finset.univ
      fun φ : σ => (J φ).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction.Y (V (φ, l))).symm
  rw [e, dist_self]

end spectral_character_approximation.sieve_construction_estimates.sieve_support_bounds
