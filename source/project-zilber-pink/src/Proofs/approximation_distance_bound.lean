module
public import Proofs.field_structure_predicates
public import Proofs.scalar_action_decomposition
public import Proofs.exceptional_set_measure_bound
public import Proofs.indexed_sum_distance_bound
public import Proofs.measure_shift_equality

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.gauss_sum_relation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximation_distance_bound_gauss_sum_relation_bounds {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation} {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → saturation_set → uniform_ball w.D ω} (hG : field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W) {k : equiv_relabeling_as_monodromy_matrix} {fast_growth_property global_growth_estimate : partition_block}
    (hk : ∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ) (local_witness : ∀ α, loc_action k (W α) = W α)
    (hBX : fast_growth_property.Is (fun o α => X (pos α) o)) (h_wronskian_vanish : global_growth_estimate.Is (fun o α => W α o))
    (h_remaining_hyp : global_growth_estimate.is_compatible_with (fun o γ => X γ o))
    (h_galois_stab : fast_growth_property.is_compatible_with (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    dist (k • res_weighted_sum w p X pos t ⊞₂ fast_growth_property.top (w.A.res p.1.P)) 
      (convex_combination_probabilistic_independence_bounds_3 (w.A.res p.1.P) (fun α => compose_projection_inclusion p (W α)) t ⊞₂ fast_growth_property.top (w.A.res p.1.P)) ≤
        Fintype.card κ * (2 * mutual_info_fano_fintype (sc.τ / 4) sc.T) := by
  rw [measure_distance_cardinality_bounds.scalar_action_decomposition hG hk t]
  have height_product_bound_height_invariance_and_dependence := measure_distance_cardinality_bounds.measure_equality_under_shift hG hBX t ht
  have hf : 0 ≤ 2 * mutual_info_fano_fintype (sc.τ / 4) sc.T := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  calc _ = dist (convex_combination_probabilistic_independence_bounds_3 (w.A.res p.1.P) (fun α => compose_projection_inclusion p (extend_family_by_positions w X pos W (pos α))) t ⊞₂ fast_growth_property.top (w.A.res p.1.P))
          (convex_combination_probabilistic_independence_bounds_3 (w.A.res p.1.P) (fun α o => compose_projection_inclusion p (X (pos α)) o + compose_projection_inclusion p (W α) o) t ⊞₂ fast_growth_property.top (w.A.res p.1.P)) := by rw [height_product_bound_height_invariance_and_dependence]
    _ ≤ dist (convex_combination_probabilistic_independence_bounds_3 (w.A.res p.1.P) (fun α => compose_projection_inclusion p (extend_family_by_positions w X pos W (pos α))) t)
          (convex_combination_probabilistic_independence_bounds_3 (w.A.res p.1.P) (fun α o => compose_projection_inclusion p (X (pos α)) o + compose_projection_inclusion p (W α) o) t) + dist (fast_growth_property.top (w.A.res p.1.P)) (fast_growth_property.top (w.A.res p.1.P)) := shift_preserves_distance_orthogonal_shift_algebra _ _ _ _
    _ ≤ ∑ α, (t α : ℝ) * (2 * mutual_info_fano_fintype (sc.τ / 4) sc.T) := by
        rw [dist_self, add_zero]
        exact measure_distance_cardinality_bounds.multi_index_distance_bound_measure_distance_cardinality_bounds hG t
    _ ≤ ∑ _α : κ, (1 : ℝ) * (2 * mutual_info_fano_fintype (sc.τ / 4) sc.T) :=
        Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_right (by exact_mod_cast ht α) hf
    _ = Fintype.card κ * (2 * mutual_info_fano_fintype (sc.τ / 4) sc.T) := by simp

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.gauss_sum_relation_bounds
