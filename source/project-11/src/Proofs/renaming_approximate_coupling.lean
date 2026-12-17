import Proofs.gaussian_measure_approximation_2
import Proofs.local_approximation
import Proofs.shifted_exp_prime_count

open MeasureTheory
noncomputable section
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

def renaming_preserves_approximate_coupling : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_field_index) (I : Finset pair_index_type_entropy_decomposition_determinant)
  (π : ℝ), (∀ α, DependsOn (Z α) (I : Set pair_index_type_entropy_decomposition_determinant)) → (∀ α, DependsOn (Z' α) (I : Set pair_index_type_entropy_decomposition_determinant)) →
  total_variation_distance (gaussian_measure_on_integer_field Z) (gaussian_measure_on_integer_field Z') ≤ π →
  ∃ g : exists_renaming_subgroup, Renaming g.1 I ∧ disagreement_probability_le (apply_function_to_family g Z) Z' π

def local_renaming_approximate_coupling : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_field_index) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → total_variation_distance (gaussian_measure_on_integer_field Z) (gaussian_measure_on_integer_field Z') ≤ π →
  ∃ g : exists_renaming_subgroup, disagreement_probability_le (apply_function_to_family g Z) Z' π

def single_variable_renaming_disagreement_bound : Prop := ∀ (X : integer_field_index) (x π : ℝ), locally_approximable_within_error X x π → 0 ≤ x →
  ∃ g : exists_renaming_subgroup, probability_x (fun ω => loc_rename g (probabilistic_independence_bounds.shifted_exp_index x 0) ω ≠ X ω) ≤ π

def additive_coupling_composition : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → integer_field_index)
  (z : σ → ℝ) (π π' : ℝ), gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z z π → gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z' z π' →
  ∃ g : exists_renaming_subgroup, disagreement_probability_le (apply_function_to_family g Z) Z' (π + π')

private theorem measure_bound_implies_coupling {σ : Type} (g : exists_renaming_subgroup) (Z Z' : σ → integer_field_index) (π : ℝ)
    (h : well_typed_assignment.real {ω | loc_rename g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) :
    disagreement_probability_le (apply_function_to_family g Z) Z' π := by
  unfold disagreement_probability_le probability_x
  refine le_of_eq_of_le (congrArg well_typed_assignment.real (Set.ext fun ω => ?_)) h
  simp only [Set.mem_ofPred_eq, Ne, funext_iff, not_forall]
  rfl

private instance process_is_probability_measure {σ : Type} (Z : σ → integer_field_index) :
    IsProbabilityMeasure (gaussian_measure_on_integer_field Z) := by
  unfold gaussian_measure_on_integer_field
  infer_instance

theorem prove_renaming_preserves_approximate_coupling : renaming_preserves_approximate_coupling := by
  intro σ _ Z Z' I π morphism_evaluation_at_points hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => funext fun α => morphism_evaluation_at_points α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set pair_index_type_entropy_decomposition_determinant) := fun _ _ e => funext fun α => hZ' α e
  have m := loc_implies_measurable_measure_minkowski_constructions_2 ⟨I, d⟩
  have m' := loc_implies_measurable_measure_minkowski_constructions_2 ⟨I, d'⟩
  obtain ⟨g, hg, hoff⟩ := probabilistic_independence_bounds.approximate_renaming d d' (ε := π) fun A => by
    have := total_variation_bounds_set_diff (gaussian_measure_on_integer_field Z) (gaussian_measure_on_integer_field Z') A
    rw [gaussian_measure_on_integer_field, gaussian_measure_on_integer_field, map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, measure_bound_implies_coupling g Z Z' π hoff⟩

theorem prove_local_renaming_approximate_coupling : local_renaming_approximate_coupling := by
  intro σ _ Z Z' π morphism_evaluation_at_points hZ' hπ
  obtain ⟨g, hg⟩ := exists_approximating_function (probabilistic_independence_bounds.Loc.Sub_prod morphism_evaluation_at_points) (probabilistic_independence_bounds.Loc.Sub_prod hZ')
  exact ⟨g, measure_bound_implies_coupling g Z Z' π (hg.trans hπ)⟩

theorem prove_single_variable_renaming_bound : single_variable_renaming_disagreement_bound := by
  intro X x π hX hx
  have relative_measure_of_cell_submodule := growth_sequence_moments.is_local_probabilistic_independence_bounds_2 x
  obtain ⟨g, hg⟩ := exists_approximating_function relative_measure_of_cell_submodule hX.1
  refine ⟨g, hg.trans ?_⟩
  refine (total_variation_triangle _ (eventually_height_and_prime_bounds_3 x) _).trans ?_
  rw [total_variation_symm (eventually_height_and_prime_bounds_3 x)]
  linarith [growth_sequence_moments.normalized_eval_nonpositive_for_nonneg_z hx, hX.2]

theorem prove_additive_coupling_composition : additive_coupling_composition := by
  intro σ _ Z Z' z π π' morphism_evaluation_at_points hZ'
  refine prove_local_renaming_approximate_coupling Z Z' (π + π') morphism_evaluation_at_points.1 hZ'.1 ?_
  refine (total_variation_triangle _ (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α)) _).trans ?_
  rw [total_variation_symm (Measure.pi fun α => eventually_height_and_prime_bounds_3 (z α))]
  exact add_le_add morphism_evaluation_at_points.2 hZ'.2

end multivariate_polynomial_homogeneous
