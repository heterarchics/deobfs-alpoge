module
public import Proofs.encoding_sequence_bounds
public import Proofs.independent_rename_partition
public import Proofs.independent_family_props

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.setup_instances_reindexing
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : main_construction_data_additive_combinatorics_sieve L} {c c₂ cF : ℕ} {sc : sieve_parameter_context} {g : Parameters} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA commuting_subalgebra_def : κ → ℕ} {S : κ → CoefficientData g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (commuting_subalgebra_def α)) (S α) τ').iterative_join)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, saturation_set → uniform_ball w.D (q α)}
  {V : ∀ α, saturation_set → Θ α} {Ps : Finset (transcendental_witness L)}

theorem finite_set_cardinality_injective_map {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → Type} [∀ γ, Fintype (C γ)]
    {AuxiliaryDataStructure : ∀ γ, saturation_set → C γ} (h : proper_analytic_action_data fun o γ => AuxiliaryDataStructure γ o) {f : κ → ι} (hf : Function.Injective f) :
    proper_analytic_action_data fun o α => AuxiliaryDataStructure (f α) o := by
  classical
  have h₀ := independent_family_measure.equiv_preserves_valid_config h (Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range f) C)
  have h₁ := independent_family_measure.joint_valid_implies_component_valid h₀
  exact independent_family_measure.equiv_preserves_valid_config h₁ (Equiv.piCongrLeft' (fun b : Set.range f => C b.1) (Equiv.ofInjective f hf).symm)

open Classical in
theorem setup_instance_from_universe (U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA commuting_subalgebra_def S q J X V Ps) :
    letI := U.lv.h_lv_instance; proper_analytic_action_data (fun o γ => U.lv.doubly_stoch_matrix_field γ o) := by
  letI := U.lv.h_lv_instance
  exact independent_family_measure.joint_valid_implies_component_valid U.lv.proper_action_data_2

open Classical in
theorem setup_instance_with_injective_map (U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA commuting_subalgebra_def S q J X V Ps) {f : κ → extended_index_type_main_existence_theorem κ Ps sc.n}
    (hf : Function.Injective f) : letI := U.lv.h_lv_instance; proper_analytic_action_data (fun o α => U.lv.doubly_stoch_matrix_field (f α) o) := by
  letI := U.lv.h_lv_instance
  exact finite_set_cardinality_injective_map (AuxiliaryDataStructure := fun γ => U.lv.doubly_stoch_matrix_field γ) (setup_instance_from_universe U) hf

open Classical in
theorem setup_instance_with_nezero_nat (U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA commuting_subalgebra_def S q J X V Ps) (ω : ℕ) [NeZero ω] :
    letI := U.lv.h_lv_instance; ∃ W : κ → saturation_set → uniform_ball w.D ω, proper_analytic_action_data (fun o => ((fun γ => U.lv.doubly_stoch_matrix_field γ o), (fun α => W α o))) := by
  letI := U.lv.h_lv_instance
  obtain ⟨E, hE, hI⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.integer_module_rank_bound (κ → uniform_ball w.D ω) (setup_instance_from_universe U).1
  exact ⟨fun α o => E o α, indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨setup_instance_from_universe U, hE, hI.symm⟩⟩

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.setup_instances_reindexing
