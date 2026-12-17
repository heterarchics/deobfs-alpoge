module
public import Proofs.cone_max_gaussian_bounds
public import Proofs.cone_relation_decomposition
public import Proofs.norm_midpoint_interpolation
public import Proofs.group_action_independence
public import Proofs.uniform_random_variable_equiv

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_integral_insert_and_membership
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

theorem cone_composition_identity (E : saturation_set → ZMod (p ^ n)) : truncated_composition_in_kernel p n ∘ E = E := by
  funext ω
  simp [truncated_composition_in_kernel]

theorem stabilizer_of_coloring.cone_membership_construction {E : saturation_set → ZMod (p ^ n)} (ha : decreasing_truncated_sequence_prop n a) (hE : proper_analytic_action_data E) : stabilizer_of_coloring E (mollifier_function_construction S n a E) := by
  have h := (cone_level_compatibility S ha le_rfl hE).1
  rwa [cone_composition_identity] at h

theorem step_function_unit_determinant_pair (E₁ E₂ : saturation_set → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    measurable_wrt (one_point_linear_combo E₁ E₂ v) (pair_height_add E₁ E₂) := by
  intro ω ω' h
  simp only [pair_height_add, Prod.mk.injEq] at h
  cases v with
  | infty => simp [one_point_linear_combo, h.2]
  | coe s => simp [one_point_linear_combo, h.1, h.2]

theorem cone_alt_difference_relation (E₁ E₂ : saturation_set → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    measurable_wrt (one_point_swap_combo (p := p) E₁ E₂ v) (pair_height_add E₁ E₂) := by
  intro ω ω' h
  simp only [pair_height_add, Prod.mk.injEq] at h
  cases v with
  | infty => simp [one_point_swap_combo, h.1]
  | coe s => simp [one_point_swap_combo, h.2]

theorem stabilizer_of_coloring.cone_combined_membership (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c) {E₁ E₂ : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data (pair_height_add E₁ E₂))
    (v : OnePoint (ZMod p)) : stabilizer_of_coloring (pair_height_add E₁ E₂) (cone_construction_cone_evaluation_decomposition_2 S n a c E₁ E₂ v) := by
  have hl := (single_update_comb_eq (p := p) hE v).1
  exact weighted_triple_approximation.predicate_closed_under_addition_sieve_projection_bounds ((stabilizer_of_coloring.cone_membership_construction S ha hl.prod_fst_x).mono (step_function_unit_determinant_pair E₁ E₂ v))
    ((stabilizer_of_coloring.cone_membership_construction S hc hl.snd).mono (cone_alt_difference_relation E₁ E₂ v))

end additive_combinatorics_sieve.Cone.cone_integral_insert_and_membership
