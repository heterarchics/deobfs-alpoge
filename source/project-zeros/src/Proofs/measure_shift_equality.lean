module

public import Proofs.field_structure_module_gen
public import Proofs.weighted_sum_independence_2
public import Proofs.injective_convolution

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.measure_distance_cardinality_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem measure_equality_under_shift {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation} {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → product_finite_type → vec_mod_q w.D ω} (hG : field_structure_predicates K reindexed_Q a Λ X pos ω W) {inductive_hypothesis_statement_inductive_bound_existence : partition_block} (hBX : inductive_hypothesis_statement_inductive_bound_existence.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    matrix_patch (w.A.res p.1.P) (fun α o => compose_projection_inclusion p (X (pos α)) o + compose_projection_inclusion p (W α) o) t ⊞₂ inductive_hypothesis_statement_inductive_bound_existence.top (w.A.res p.1.P) =
      matrix_patch (w.A.res p.1.P) (fun α => compose_projection_inclusion p (W α)) t ⊞₂ inductive_hypothesis_statement_inductive_bound_existence.top (w.A.res p.1.P) := by
  rw [← injective_map_convolution_restriction.restriction_compatibility_variant hG hBX t _ (Or.inl rfl),
    ← injective_map_convolution_restriction.restriction_compatibility_variant hG hBX t _ (Or.inr rfl), injective_map_convolution_restriction.convolution_shift_identity_injective_map_convolution_restriction hG hBX t ht]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.measure_distance_cardinality_bounds
