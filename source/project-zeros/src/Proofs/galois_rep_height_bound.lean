module
public import Proofs.gauss_sum_inequality_2
public import Proofs.sieve_relation_compatibility
public import Proofs.approximation_distance_bound_4
public import Proofs.weighted_gauss_sum_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_height_bound_with_decomposition {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : place_type_measure_minkowski_constructions L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {reindexed_Q : ν → ℕ} [∀ γ, NeZero (reindexed_Q γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation} {X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → product_finite_type → vec_mod_q w.D ω} (hG : field_structure_predicates K reindexed_Q a Λ X pos ω W) {k : equiv_relabeling_as_monodromy_matrix} {inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate : partition_block}
    (hk : ∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ) (local_witness : ∀ α, loc_action k (W α) = W α)
    (hBX : inductive_hypothesis_statement_inductive_bound_existence.Is (fun o α => X (pos α) o)) (h_wronskian_vanish : global_growth_estimate.Is (fun o α => W α o))
    (h_remaining_hyp : global_growth_estimate.is_compatible_with (fun o γ => X γ o))
    (h_galois_stab : inductive_hypothesis_statement_inductive_bound_existence.is_compatible_with (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    k • global_growth_estimate.top (w.A.res p.1.P) = global_growth_estimate.top (w.A.res p.1.P) ∧
    ∃ scaled_height C : (w.A.res p.1.P).M.F, module_generated_by_family w p W C ∧ scaled_height ⊞₂ C = global_growth_estimate.top (w.A.res p.1.P) ∧
      norm_from_origin (global_growth_estimate.top (w.A.res p.1.P)) ^ 2 - ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤
        inner_product_form (global_growth_estimate.top (w.A.res p.1.P)) C ∧
      step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (inductive_hypothesis_statement_inductive_bound_existence.top (w.A.res p.1.P)) (inductive_hypothesis_statement_inductive_bound_existence.tag_negate (w.A.res p.1.P)) scaled_height ∧ step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (inductive_hypothesis_statement_inductive_bound_existence.top (w.A.res p.1.P)) (inductive_hypothesis_statement_inductive_bound_existence.tag_negate (w.A.res p.1.P)) (global_growth_estimate.top (w.A.res p.1.P)) ∧
      dist (k • res_weighted_sum w p X pos t ⊞₂ inductive_hypothesis_statement_inductive_bound_existence.top (w.A.res p.1.P)) (scaled_height ⊞₂ inductive_hypothesis_statement_inductive_bound_existence.top (w.A.res p.1.P)) ≤
        Fintype.card κ * (2 * entropy_growth_bound (sc.τ / 4) sc.T) ∧
      0 ≤ inner_product_form (global_growth_estimate.top (w.A.res p.1.P)) (res_weighted_sum w p X pos t) := by
  have hWr : global_growth_estimate.top (w.A.res p.1.P) = kernel_quotient_path_construction (w.A.res p.1.P) (fun o α => W α o) := by
    unfold partition_block.top kernel_quotient_path_construction
    rw [show Setoid.ker (fun o α => W α o) = global_growth_estimate.block_to_move from h_wronskian_vanish]
  obtain ⟨C, hC, height_product_bound_height_invariance_and_dependence, h_red⟩ := gauss_sum_relation_bounds.gauss_sum_main_inequality hG hk local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab t ht
  obtain ⟨h₁, h₂⟩ := gauss_sum_relation_bounds.main_relation_conclusion hG hk local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab t ht
  refine ⟨?_, _, C, hC, height_product_bound_height_invariance_and_dependence, h_red, h₁, h₂, gauss_sum_relation_bounds.approximation_distance_bound_gauss_sum_relation_bounds hG hk local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab t ht,
    gauss_sum_relation_bounds.nonnegativity_of_weighted_sum_gauss_sum_relation_bounds hG hk local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab t ht⟩
  rw [hWr, W_equivariance k h_wronskian_vanish.depends_on]
  congr 1
  funext o α
  exact congrFun (local_witness α) o

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence
