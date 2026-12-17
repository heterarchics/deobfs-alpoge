module

public import Proofs.field_structure_predicates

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

theorem scalar_action_decomposition {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation} {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → saturation_set → uniform_ball w.D ω} (hG : field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W) {k : equiv_relabeling_as_monodromy_matrix}
    (hk : ∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ) (t : κ → ℝ≥0) :
    k • res_weighted_sum w p X pos t = convex_combination_probabilistic_independence_bounds_3 (w.A.res p.1.P) (fun α => compose_projection_inclusion p (extend_family_by_positions w X pos W (pos α))) t := by
  unfold res_weighted_sum convex_combination_probabilistic_independence_bounds_3
  rw [smul_finite_sum]
  congr 1
  funext α
  have hloc : Loc (compose_projection_inclusion p (X (pos α))) := by
    obtain ⟨I, hI⟩ := hG.h_proper_analytic_7.1
    exact ⟨I, fun a b h => congrArg (fun z => p.1.ι (inv_apply_2 (w.ext_galois_basis 1) z)) (congrFun (hI h) (pos α))⟩
  rw [smul_comm, W_equivariance k hloc]
  beta_reduce
  rw [← hk (pos α)]
  rfl

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.measure_distance_cardinality_bounds
