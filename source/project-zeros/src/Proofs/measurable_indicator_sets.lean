module
public import Proofs.tensor_solution_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions.cone_foldr_summability

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.lattice_approximation_constructions

variable {r n : ℕ}

def indicator_restrict_matrix (I : Set ℝ) (t : mono_data r) : mono_data r := fun i j => I.indicator (t i j)

theorem indicator_preserves_property {I : Set ℝ} (hI : MeasurableSet I) {t : mono_data r} (ht : all_satisfy_predicate n t) :
    all_satisfy_predicate n (indicator_restrict_matrix I t) := by
  intro i
  obtain ⟨hm, ⟨tangent_cone_condition, h_l1_norm_height⟩, hanti, hz⟩ := ht i
  refine ⟨fun m => (hm m).indicator hI, ⟨tangent_cone_condition, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · exact Set.indicator_apply_le' (fun _ => h_l1_norm_height m μ) (fun _ => zero_le)
  · exact Set.indicator_le_indicator (hanti m μ)
  · show I.indicator (t i m) = 0
    simp [hz m hm']

theorem is_measurable_cone_foldr_summability_2 (a : ℝ) : MeasurableSet (large_mu_set a) :=
  measurableSet_le measurable_const measurable_id

theorem measurable_set_transform {a : ℝ} {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (exceptional_mu_set a B e) :=
  (hB.diff (is_measurable_cone_foldr_summability_2 a)).inter (measurableSet_lt (by fun_prop) (by fun_prop))

theorem complement_union_sets_measurable {a lo : ℝ} {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (complement_union_sets a lo B) :=
  ((is_measurable_cone_foldr_summability_2 a).union
    (Finset.measurableSet_biUnion _ fun e _ => measurable_set_transform hB e)).compl

end spectral_character_approximation.lattice_approximation_constructions.cone_foldr_summability
