module

public import Proofs.field_structure_predicates
public import Proofs.weighted_sum_independence_2
public import Proofs.injective_convolution_shift

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.measure_distance_cardinality_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem measure_equality_under_shift {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation} {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → saturation_set → uniform_ball w.D ω} (hG : field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W) {fast_growth_property : partition_block} (hBX : fast_growth_property.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    convex_combination_probabilistic_independence_bounds_3 (w.A.res p.1.P) (fun α o => compose_projection_inclusion p (X (pos α)) o + compose_projection_inclusion p (W α) o) t ⊞₂ fast_growth_property.top (w.A.res p.1.P) =
      convex_combination_probabilistic_independence_bounds_3 (w.A.res p.1.P) (fun α => compose_projection_inclusion p (W α)) t ⊞₂ fast_growth_property.top (w.A.res p.1.P) := by
  rw [← injective_map_convolution_restriction.restriction_compatibility_variant hG hBX t _ (Or.inl rfl),
    ← injective_map_convolution_restriction.restriction_compatibility_variant hG hBX t _ (Or.inr rfl), injective_map_convolution_restriction.convolution_shift_identity_injective_map_convolution_restriction hG hBX t ht]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.measure_distance_cardinality_bounds
