module
public import Proofs.encoding_sequence_bounds
public import Proofs.independent_rename_partition
public import Proofs.independent_family_props

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.setup_instances_reindexing
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {c c₂ cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA exponential_map_definition : κ → ℕ} {S : κ → CoefficientData g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, product_finite_type → vec_mod_q w.D (q α)}
  {V : ∀ α, product_finite_type → Θ α} {Ps : Finset (place_type_measure_minkowski_constructions L)}

theorem finite_set_cardinality_injective_map {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → Type} [∀ γ, Fintype (C γ)]
    {AuxiliaryDataStructure : ∀ γ, product_finite_type → C γ} (h : uniform_random_variable fun o γ => AuxiliaryDataStructure γ o) {f : κ → ι} (hf : Function.Injective f) :
    uniform_random_variable fun o α => AuxiliaryDataStructure (f α) o := by
  classical
  have h₀ := independent_family_measure.indep_equiv_map h (Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range f) C)
  have h₁ := independent_family_measure.indep_fst h₀
  exact independent_family_measure.indep_equiv_map h₁ (Equiv.piCongrLeft' (fun b : Set.range f => C b.1) (Equiv.ofInjective f hf).symm)

open Classical in
theorem setup_instance_from_universe (U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA exponential_map_definition S q J X V Ps) :
    letI := U.lv.h_lv_instance; uniform_random_variable (fun o γ => U.lv.doubly_stoch_matrix_field γ o) := by
  letI := U.lv.h_lv_instance
  exact independent_family_measure.indep_fst U.lv.proper_action_data_4

open Classical in
theorem setup_instance_with_injective_map (U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA exponential_map_definition S q J X V Ps) {f : κ → extended_index_type_main_existence_theorem κ Ps sc.n}
    (hf : Function.Injective f) : letI := U.lv.h_lv_instance; uniform_random_variable (fun o α => U.lv.doubly_stoch_matrix_field (f α) o) := by
  letI := U.lv.h_lv_instance
  exact finite_set_cardinality_injective_map (AuxiliaryDataStructure := fun γ => U.lv.doubly_stoch_matrix_field γ) (setup_instance_from_universe U) hf

open Classical in
theorem exists_power_r_divisors (U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA exponential_map_definition S q J X V Ps) (ω : ℕ) [NeZero ω] :
    letI := U.lv.h_lv_instance; ∃ W : κ → product_finite_type → vec_mod_q w.D ω, uniform_random_variable (fun o => ((fun γ => U.lv.doubly_stoch_matrix_field γ o), (fun α => W α o))) := by
  letI := U.lv.h_lv_instance
  obtain ⟨E, hE, hI⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename (κ → vec_mod_q w.D ω) (setup_instance_from_universe U).1
  exact ⟨fun α o => E o α, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨setup_instance_from_universe U, hE, hI.symm⟩⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.setup_instances_reindexing
