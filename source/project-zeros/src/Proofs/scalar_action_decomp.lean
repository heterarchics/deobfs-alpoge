module

public import Proofs.field_structure_module_gen

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.measure_distance_cardinality_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scalar_action_decomposition {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation} {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → product_finite_type → vec_mod_q w.D ω} (hG : field_structure_predicates K reindexed_Q a Λ X pos ω W) {k : equiv_relabeling_as_monodromy_matrix}
    (hk : ∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ) (t : κ → ℝ≥0) :
    k • res_weighted_sum w p X pos t = matrix_patch (w.A.res p.1.P) (fun α => compose_projection_inclusion p (extend_family_by_positions w X pos W (pos α))) t := by
  unfold res_weighted_sum matrix_patch
  rw [smul_finite_sum]
  congr 1
  funext α
  have hloc : Loc (compose_projection_inclusion p (X (pos α))) := by
    obtain ⟨I, hI⟩ := hG.h_proper_analytic_15.1
    exact ⟨I, fun a b h => congrArg (fun z => p.1.ι (lift_vec_to_O (w.basis_poly_term 1) z)) (congrFun (hI h) (pos α))⟩
  rw [smul_comm, W_equivariance k hloc]
  beta_reduce
  rw [← hk (pos α)]
  rfl

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.measure_distance_cardinality_bounds
