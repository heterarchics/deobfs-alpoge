module
public import Proofs.field_structure_predicates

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

theorem nonnegativity_of_weighted_sum_gauss_sum_relation_bounds {w : main_construction_data_additive_combinatorics_sieve L} {c cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {r_val : ℝ} {σ : L ≃ₐ[ℚ] L} {p : transcendental_witness L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {algebraic_closure_Q_in_C : ν → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {delta_mul_preserves_relation : ℝ}
    {Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation} {X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → saturation_set → uniform_ball w.D ω} (hG : field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W) {k : equiv_relabeling_as_monodromy_matrix} {fast_growth_property global_growth_estimate : partition_block}
    (hk : ∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ) (local_witness : ∀ α, loc_action k (W α) = W α)
    (hBX : fast_growth_property.Is (fun o α => X (pos α) o)) (h_wronskian_vanish : global_growth_estimate.Is (fun o α => W α o))
    (h_remaining_hyp : global_growth_estimate.is_compatible_with (fun o γ => X γ o))
    (h_galois_stab : fast_growth_property.is_compatible_with (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    0 ≤ fin_sum_inclusion (global_growth_estimate.top (w.A.res p.1.P)) (res_weighted_sum w p X pos t) := by
  have h_ratio_le : Indep (fun o γ => X γ o) (fun o α => W α o) := (indep_pair_iff_probabilistic_independence_bounds_3.1 hG.proper_analytic_action_13).2.2
  have log_height_bound_2 : ∀ α, fin_sum_inclusion (global_growth_estimate.top (w.A.res p.1.P)) (t α • gamma_condition (w.A.res p.1.P) (compose_projection_inclusion p (X (pos α)))) = 0 := by
    intro α
    have hI : Indep (fun o α => W α o) (compose_projection_inclusion p (X (pos α))) := by
      refine h_ratio_le.symm.mono (fun _ _ h => h) ?_
      intro o o' h
      have h1 : X (pos α) o = X (pos α) o' := congrFun h (pos α)
      simp only [compose_projection_inclusion, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h1]
    rw [h_wronskian_vanish.top, inner_smul_right_normed_cone_structure, (indep_pair_map_add_and_orthogonal hI).2, mul_zero]
  have hsum := pairing_finset_sum (global_growth_estimate.top (w.A.res p.1.P)) Finset.univ
    (fun α => t α • gamma_condition (w.A.res p.1.P) (compose_projection_inclusion p (X (pos α))))
  simp only [log_height_bound_2, Finset.sum_const_zero] at hsum
  simpa [res_weighted_sum, convex_combination_probabilistic_independence_bounds_3] using hsum

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.gauss_sum_relation_bounds
