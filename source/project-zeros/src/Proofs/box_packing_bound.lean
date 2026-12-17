module

public import Proofs.zeta_approximation_sieve
public import Proofs.zmod_sieve_equidistribution
public import Proofs.cone_divergence_independence
public import Proofs.equidistribution_mean_bound
public import Proofs.ball_truncation_lattice
public import Proofs.signed_support_pairing_inverse

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair.box_packing_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem box_packing_covering_bound {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {σ Γ : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ]
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (Q α) (st α))
    (g : Γ → Box Q) (hg : uniform_fiber_cardinality g) {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hR : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ R) :
    approximable_by_ball (preimage_2 g hg (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)) (R / t) (Fintype.card σ * sc.e) := by
  intro X hX
  have indep_transfer : uniform_random_variable fun o => g (X o) := composition_preserves_property_predicate_height_bounds hg X hX
  have proper_analytic_action_4 : ∀ α, uniform_random_variable fun o => g (X o) α := additive_combinatorics_sieve.independent_projection_additive_combinatorics_sieve (X := fun α o => g (X o) α) indep_transfer
  choose u hu hd using fun α => (J α).toapproximation_structure_field_sieve_construction.approx _ (proper_analytic_action_4 α)
  refine ⟨span_of_finset_pairwise Finset.univ u, ?_, ?_⟩
  · have height_product_bound_height_invariance_and_dependence : step_function_threshold_probabilistic_independence_bounds (span_of_finset_pairwise Finset.univ u) (∑ _α : σ, sc.G) :=
      finset_sum_relation (r := fun x a => step_function_threshold_probabilistic_independence_bounds x a) iterated_step.zero_is_bounded_equidistribution_approximation
        (fun x a y b hx hy => hx.box hy) (fun α _ => (hu α).range)
    refine height_product_bound_height_invariance_and_dependence.mono ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, le_div_iff₀ (by exact_mod_cast ht)]
    have hσ : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  · calc dist (span_of_finset_pairwise Finset.univ u) ((preimage_2 g hg (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)).Y X)
        ≤ ∑ α : σ, dist (u α) ((J α).Y fun o => g (X o) α) := dist_weighted_avg_le_sum_dist _ _ _
      _ ≤ ∑ _α : σ, sc.e := Finset.sum_le_sum fun α _ => hd α
      _ = Fintype.card σ * sc.e := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end spectral_character_approximation.canonical_submodule_pair.box_packing_bound
