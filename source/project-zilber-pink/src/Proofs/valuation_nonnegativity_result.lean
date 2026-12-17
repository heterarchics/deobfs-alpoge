module
public import Proofs.field_structure_predicates
public import Proofs.residual_pairing_preservation
import Proofs.kernel_equivariance_local
import Proofs.equidistribution_independence
import Proofs.lipschitz_projection
import Proofs.independence_factorization
import Proofs.uniform_random_variable_equiv
import Proofs.independent_family_props
import Proofs.coordinate_dependence_reindex

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.shifted_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem valuation_of_finset_sum_large_sieve_valuation_limits (w : main_construction_data_additive_combinatorics_sieve L) {Δ : Type} {Z : saturation_set → Δ} {ι : Type} (s : Finset ι) {u : ι → w.W.M.F}
    (hu : ∀ i ∈ s, probabilistic_independence_bounds.stabilizer_of_coloring Z (u i)) : probabilistic_independence_bounds.stabilizer_of_coloring Z (span_of_finset_pairwise s u) := by
  unfold span_of_finset_pairwise
  have key : ∀ l : List ι, (∀ i ∈ l, probabilistic_independence_bounds.stabilizer_of_coloring Z (u i)) →
      probabilistic_independence_bounds.stabilizer_of_coloring Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _ g _; exact smul_zero_eq_zero_indexed_family_kernel_3 g
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact sieve_projection_bounds.predicate_closed_under_addition_sieve_projection_bounds (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem main_nonnegativity_result (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation)
      (X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → saturation_set → uniform_ball w.D ω),
      field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W →
    ∀ (k : equiv_relabeling_as_monodromy_matrix) (fast_growth_property global_growth_estimate : partition_block), (∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ) → (∀ α, loc_action k (W α) = W α) →
      fast_growth_property.Is (fun o α => X (pos α) o) → global_growth_estimate.Is (fun o α => W α o) → global_growth_estimate.is_compatible_with (fun o γ => X γ o) →
      fast_growth_property.is_compatible_with (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      ∀ C, module_generated_by_family w p W C → 0 ≤ fin_sum_inclusion (w.field_map p (Λ.scaled_y0 X)) C := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ X pos ω _ W hG k fast_growth_property global_growth_estimate _ _ _ h_wronskian_vanish _ _ C hC
  classical
  haveI : w.W.IsDense := Ext.is_dense_field_ext w.tomasking_structure.toExt
  obtain ⟨n, Γ, f, s, rfl⟩ := hC
  set transfer_data_e7_padic_matrix_and_dense_action : saturation_set → ∀ γ, uniform_ball w.D (algebraic_closure_Q_in_C γ) := fun o γ => X γ o with fderiv_input
  set p_adic_condition : saturation_set → κ → uniform_ball w.D ω := fun o α => W α o with h_tendsto_4
  have h_ae_linear : Indep transfer_data_e7_padic_matrix_and_dense_action p_adic_condition := proper_analytic_action_data.indep_2 (E := transfer_data_e7_padic_matrix_and_dense_action) (E' := p_adic_condition) hG.proper_analytic_action_13
  have hU : ∀ γ, proper_analytic_action_data (X γ) := fun γ => ((indep_pi_iff (E := X)).mp hG.h_proper_analytic_7).1 γ
  set y := Λ.scaled_y0 X with hy
  have primitive_recursive_primitive_recursive_approximation_3 : probabilistic_independence_bounds.stabilizer_of_coloring transfer_data_e7_padic_matrix_and_dense_action y := by
    rw [hy]; unfold additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.compatible_family_truncated_gauge_approximation.scaled_y0
    exact valuation_of_finset_sum_large_sieve_valuation_limits w _ fun γ _ => (Λ.fix γ (X γ) (hU γ)).mono (fun o o' h => congrFun h γ)
  have h_covering_prop : Loc p_adic_condition := partition_block.Is.unit_avoidance_subset h_wronskian_vanish
  have log_height_bound_2 : ∀ i, 0 ≤ fin_sum_inclusion (w.field_map p y) (gamma_condition (w.A.res p.1.P) fun o => f i (p_adic_condition o)) := by
    intro i
    have hI : Indep transfer_data_e7_padic_matrix_and_dense_action (fun o => f i (p_adic_condition o)) :=
      h_ae_linear.mono (fun _ _ h => h) (fun o o' h => congrArg (f i) h)
    have h0 : fin_sum_inclusion y (gamma_condition w.W fun o => f i (p_adic_condition o)) = 0 := (indep_conditional_expectation_orthogonality (W := w.W) hI primitive_recursive_primitive_recursive_approximation_3).2
    have hle : fin_sum_inclusion y (gamma_condition w.W fun o => f i (p_adic_condition o)) ≤
        fin_sum_inclusion (w.tomasking_structure.field_map p y) (w.tomasking_structure.field_map p (gamma_condition w.W fun o => f i (p_adic_condition o))) :=
      (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ (fun S => (w.tomasking_structure.res p).preserves_lattice_configuration_box_element S) (w.tomasking_structure.res p).red_top_is_top_ring_hom_reduction_properties _ _).1
    have hloc : Loc fun o => f i (p_adic_condition o) := h_covering_prop.comp (f i)
    rw [additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.projection_commutes_with_local_section w.tomasking_structure p hloc, h0] at hle
    exact hle
  refine le_trans ?_ (probabilistic_independence_bounds.pairing_finset_sum (w.field_map p y) Finset.univ _)
  refine Finset.sum_nonneg fun i _ => ?_
  rw [normed_smul_metric_space.inner_smul_right_normed_cone_structure]
  exact mul_nonneg (s i).2 (log_height_bound_2 i)

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.shifted_evaluation_bounds
