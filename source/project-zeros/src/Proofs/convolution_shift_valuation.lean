module
public import Proofs.cone_shift_subtraction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_shift_subtraction_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : product_finite_type → σ → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem base_case_base_case_and_polynomial_bound (n : ℕ) : decreasing_truncated_sequence_prop n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [Fact p.Prime] in
theorem cone_sub_zero (θ : ℝ≥0) : (fun i μ => (0 : ℕ → ℝ → ℝ≥0) i μ - θ) = 0 := by
  funext i μ
  simp

include S in
theorem cone_val_zero_cone_shift_subtraction_properties (θ : ℝ≥0) : probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W θ (0 : W.M.F) = 0 := by
  have h := convolution_shift_compatibility_cone_shift_subtraction_properties S (base_case_base_case_and_polynomial_bound 1) (base_case_base_case_and_polynomial_bound 1) θ (j := 0)
  rw [cone_sub_zero, P_zero_eq_zero S (modular_pair_constructions.coset_membership_single_index 0).unit_interval_measure, P_zero_eq_zero S (modular_pair_constructions.coset_membership_single_index 1).unit_interval_measure, op_zero_right] at h
  exact h

theorem cone_val_shift_additive {j : ℕ} (ha : decreasing_truncated_sequence_prop (j + 1) a) (hc : decreasing_truncated_sequence_prop (j + 1) c) (θ : ℝ≥0)
    {E E' : product_finite_type → ZMod (p ^ (j + 1))} (hE : uniform_random_variable (shifted_pair E E')) :
    probabilistic_independence_bounds.step_indicator_diff_orthogonal_pair_lattice_steps W θ (mollifier_function_construction S (j + 1) a E ⊞₂ mollifier_function_construction S (j + 1) c E') =
      mollifier_function_construction S (j + 1) (fun i μ => a i μ - θ) E ⊞₂ mollifier_function_construction S (j + 1) (fun i μ => c i μ - θ) E' := by
  have ad_level_zero_maps_to_level_k : modular_pair_constructions.span_relation_cone_pairing_decomposition (modular_pair_constructions.pair_index_finset p j 0 1) (modular_pair_constructions.case_q_with_r_or_x p j 0 1) := modular_pair_constructions.distinct_cosets_dependence_pair (by norm_num)
  have u0 : uniform_random_variable (modular_pair_constructions.modular_function_lifted_from_index p j 0) := (modular_pair_constructions.coset_membership_single_index 0).unit_interval_measure
  have u1 : uniform_random_variable (modular_pair_constructions.modular_function_lifted_from_index p j 1) := (modular_pair_constructions.coset_membership_single_index 1).unit_interval_measure
  have hu : stabilizer_of_coloring (modular_pair_constructions.case_q_with_r_or_x p j 0 1)
      (mollifier_function_construction S (j + 1) a (modular_pair_constructions.modular_function_lifted_from_index p j 0) ⊞₂ mollifier_function_construction S (j + 1) c (modular_pair_constructions.modular_function_lifted_from_index p j 1)) :=
    indep_add_mem (((cone_construction_is_cone S ha).eqv.span_implies u0).mono indep_left) (((cone_construction_is_cone S hc).eqv.span_implies u1).mono indep_right)
  obtain ⟨g, hg, hg'⟩ := uniform_random_variable.conj_pair_local ad_level_zero_maps_to_level_k.unit_interval_measure hE
  subst hg hg'
  rw [← (cone_construction_is_cone S ha).eqv g _ u0, ← (cone_construction_is_cone S hc).eqv g _ u1, ← smul_add_distributive, ← flow_commutes_with_group_action_probabilistic_independence_bounds_3 g (hu.coloring_stabilizer_with_local_implies_exists_coloring_stabilizer ad_level_zero_maps_to_level_k.unit_interval_measure.1) θ,
    convolution_shift_compatibility_cone_shift_subtraction_properties S ha hc θ, smul_add_distributive, (cone_construction_is_cone S (subtraction_preserves_property ha θ)).eqv g _ u0,
    (cone_construction_is_cone S (subtraction_preserves_property hc θ)).eqv g _ u1]

theorem cone_sum_zero_at_zero (a : ℕ → ℝ → ℝ≥0) (E : product_finite_type → ZMod (p ^ 0)) : mollifier_function_construction S 0 a E = 0 := by
  simp [mollifier_function_construction, span_of_finset_pairwise]

end additive_combinatorics_sieve.Cone.cone_shift_subtraction_properties
