module
public import Proofs.field_structure_module_gen
public import Proofs.residual_pairing_preservation
import Proofs.kernel_equivariance_local
import Proofs.equidistribution_independence
import Proofs.conditional_expectation
import Proofs.independence_factorization
import Proofs.uniform_random_var_equiv
import Proofs.independent_family_props
import Proofs.coordinate_dependence_reindex

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.shifted_evaluation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem valuation_of_finset_sum_large_sieve_valuation_limits (w : main_construction_data_additive_combinatorics_sieve L) {Δ : Type} {Z : product_finite_type → Δ} {ι : Type} (s : Finset ι) {u : ι → w.W.M.F}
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
      exact sieve_projection_bounds.indep_add_mem (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem main_nonnegativity_result (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : place_type_measure_minkowski_constructions L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (reindexed_Q : ν → ℕ) [∀ γ, NeZero (reindexed_Q γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.approximation_data_field_sieve_construction sc ν reindexed_Q a delta_mul_preserves_relation)
      (X : ∀ γ, product_finite_type → vec_mod_q w.D (reindexed_Q γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → product_finite_type → vec_mod_q w.D ω),
      field_structure_predicates K reindexed_Q a Λ X pos ω W →
    ∀ (k : equiv_relabeling_as_monodromy_matrix) (inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate : partition_block), (∀ γ, loc_action k (X γ) = extend_family_by_positions w X pos W γ) → (∀ α, loc_action k (W α) = W α) →
      inductive_hypothesis_statement_inductive_bound_existence.Is (fun o α => X (pos α) o) → global_growth_estimate.Is (fun o α => W α o) → global_growth_estimate.is_compatible_with (fun o γ => X γ o) →
      inductive_hypothesis_statement_inductive_bound_existence.is_compatible_with (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      ∀ C, module_generated_by_family w p W C → 0 ≤ inner_product_form (w.field_map p (Λ.def_height_bounds_and_constructions_3 X)) C := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g r_val σ p κ _ _ K ν _ _ reindexed_Q _ a delta_mul_preserves_relation Λ X pos ω _ W hG k inductive_hypothesis_statement_inductive_bound_existence global_growth_estimate _ _ _ h_wronskian_vanish _ _ C hC
  classical
  haveI : w.W.IsDense := Ext.is_dense_field_ext w.tomasking_structure.toExt
  obtain ⟨n, Γ, f, s, rfl⟩ := hC
  set e7_ex_transfer_map : product_finite_type → ∀ γ, vec_mod_q w.D (reindexed_Q γ) := fun o γ => X γ o with fderiv_input
  set valuation_and_derivative_properties : product_finite_type → κ → vec_mod_q w.D ω := fun o α => W α o with h_tendsto_3
  have h_ae_linear : Indep e7_ex_transfer_map valuation_and_derivative_properties := uniform_random_variable.indep_2 (E := e7_ex_transfer_map) (E' := valuation_and_derivative_properties) hG.proper_analytic_action_22
  have hU : ∀ γ, uniform_random_variable (X γ) := fun γ => ((indep_pi_iff (E := X)).mp hG.h_proper_analytic_15).1 γ
  set y := Λ.def_height_bounds_and_constructions_3 X with hy
  have primitive_recursive_primitive_recursive_approximation_3 : probabilistic_independence_bounds.stabilizer_of_coloring e7_ex_transfer_map y := by
    rw [hy]; unfold additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_data_field_sieve_construction.def_height_bounds_and_constructions_3
    exact valuation_of_finset_sum_large_sieve_valuation_limits w _ fun γ _ => (Λ.fix γ (X γ) (hU γ)).mono (fun o o' h => congrFun h γ)
  have h_covering_prop : Loc valuation_and_derivative_properties := partition_block.Is.depends_on h_wronskian_vanish
  have log_height_bound : ∀ i, 0 ≤ inner_product_form (w.field_map p y) (kernel_quotient_path_construction (w.A.res p.1.P) fun o => f i (valuation_and_derivative_properties o)) := by
    intro i
    have hI : Indep e7_ex_transfer_map (fun o => f i (valuation_and_derivative_properties o)) :=
      h_ae_linear.mono (fun _ _ h => h) (fun o o' h => congrArg (f i) h)
    have h0 : inner_product_form y (kernel_quotient_path_construction w.W fun o => f i (valuation_and_derivative_properties o)) = 0 := (indep_conditional_expectation_orthogonality (W := w.W) hI primitive_recursive_primitive_recursive_approximation_3).2
    have hle : inner_product_form y (kernel_quotient_path_construction w.W fun o => f i (valuation_and_derivative_properties o)) ≤
        inner_product_form (w.tomasking_structure.field_map p y) (w.tomasking_structure.field_map p (kernel_quotient_path_construction w.W fun o => f i (valuation_and_derivative_properties o))) :=
      (step_function_structure_entropy_decomposition_determinant.map_distance_and_norm_preserved _ (fun S => (w.tomasking_structure.res p).preserves_lattice_configuration_box_element S) (w.tomasking_structure.res p).red_preserves_top_additive_combinatorics_sieve _ _).1
    have hloc : Loc fun o => f i (valuation_and_derivative_properties o) := h_covering_prop.comp (f i)
    rw [additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.projection_commutes_with_local_section w.tomasking_structure p hloc, h0] at hle
    exact hle
  refine le_trans ?_ (probabilistic_independence_bounds.pairing_finset_sum (w.field_map p y) Finset.univ _)
  refine Finset.sum_nonneg fun i _ => ?_
  rw [normed_smul_metric_space.inner_smul_right_normed_cone_structure]
  exact mul_nonneg (s i).2 (log_height_bound i)

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_structure_main_convergence.shifted_evaluation_bounds
