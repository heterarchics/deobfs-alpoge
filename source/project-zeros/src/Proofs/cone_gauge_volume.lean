module
public import Proofs.measure_convolution_construction
public import Proofs.cone_sequence_construction
public import Proofs.cone_eval_mod_p
public import Proofs.low_filtration_height
public import Proofs.filtration_complement_evaluation
public import Proofs.convex_finsum_properties
public import Proofs.finprod_independent_family
public import Proofs.cone_set_integrability
public import Proofs.cone_measure_pairing

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure.cone_gauge_and_volume_identities
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem pairing_scalar_homogeneity_cone_gauge_and_volume_identities (t : ℝ≥0) :
    inner_product_module_map_teichmuller p (t • combined_subspace U) (combined_subspace U) = (t : ℝ) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
  unfold inner_product_module_map_teichmuller
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem cone_gauge_equality (hUI : U ⊆ open_interval_one_to_p p) (E : product_finite_type → ZMod (p ^ 1)) :
    additive_combinatorics_sieve.mollifier_function_construction S 1 (additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) E = S.G (combined_subspace U) 1 1 E := by
  have hd := additive_combinatorics_sieve.Cone.cone_coefficient_orthogonality (p := p) (combined_subspace U) 0 0
  have hc : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (combined_subspace U) = combined_subspace U := by
    simpa using additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_scaling_idempotent hUI (1 : ℝ≥0)
  simp only [if_pos rfl, hc] at hd
  rw [additive_combinatorics_sieve.Cone.cone_sum_decomposition_cone_evaluation_decomposition, Finset.range_one, conditional_lift_independence.finprod_singleton, hd]
  simp

theorem low_order_cone_equality (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (v : option_int_type) :
    S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) = cone_family_by_option_int S 1 (fun _ => additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) (index_split ι r) v := by
  classical
  have hst : additive_combinatorics_sieve.decreasing_truncated_sequence_prop 1 (additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) :=
    additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_measure_is_fejer_kernel_sequence (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  rw [cone_eval_constant_poly S (fun _ => hst) (fun _ => rfl) (construction_cone_separation_and_measure_2 (ι := ι)) v, low_filtration_decomposition.low_as_finset_sup S h_theta_param_2.pf (r + 1)]
  obtain ⟨ℒ, convex_set_exists, hmem, -, -⟩ := S.existence_orthogonal_cone_family (n := 1) (E := fun α ω => index_split ι r ω α) (construction_cone_separation_and_measure_2 (ι := ι))
  have hu : ∀ i < r + 1, (fun l : ℕ => S.G (combined_subspace U) (0 + 1) (0 + 1) (teichmuller_rep_eval ι (single_finsupp_probabilistic_independence_bounds l : finsupp_zmod_p_pow p 0))) i ∈ ℒ := by
    intro i hi
    have h := hmem ⟨i, hi⟩ _ (additive_combinatorics_sieve.Cone.cone_total_sum_member S hst (E := fun ω => index_split ι r ω ⟨i, hi⟩))
    rw [cone_gauge_equality S hUI] at h
    exact h
  refine (convex_finset_sum_and_digit_independence.finsum_range_eq_univ_fin convex_set_exists hu).trans ?_
  unfold additive_combinatorics_sieve.Cone.cone_module_from_family
  refine convex_finset_sum_and_digit_independence.finset_sum_congr_modular_pair_constructions fun α _ => ?_
  rw [cone_gauge_equality S hUI]
  rfl

theorem simplicial_complex_volume_identity (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (v : option_int_type) :
    inner_product_form (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) v) (S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1))) =
      (∑ i : Fin (r + 1), ((r : ℝ) - i)) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
  have hst : additive_combinatorics_sieve.decreasing_truncated_sequence_prop 1 (additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) :=
    additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_measure_is_fejer_kernel_sequence (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have hb := open_subset_x (p := p) (r := r) hW hUo hUI
  have hc : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (combined_subspace U) = combined_subspace U := by
    simpa using additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_scaling_idempotent hUI (1 : ℝ≥0)
  rw [low_order_cone_equality S hW hUo hUI h_theta_param_2 v, cross_eval_same_residue S hb (fun _ => hst) (construction_cone_separation_and_measure_2 (ι := ι)) v, cone_pairing_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e0 : decreasing_scalar_cone_sequence r 1 (combined_subspace U) i 0 = ((r - (i : ℕ) : ℕ) : ℝ≥0) • combined_subspace U := by
    funext μ
    simp [decreasing_scalar_cone_sequence, additive_combinatorics_sieve.Cone.truncate_at_j, nsmul_eq_mul]
  have e1 : additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U) 0 = combined_subspace U := by
    simp [additive_combinatorics_sieve.Cone.truncate_at_j]
  rw [additive_combinatorics_sieve.Cone.cross_sum_p_adic, Finset.sum_range_one, e0, e1, additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_scaling_idempotent hUI, hc,
    pairing_scalar_homogeneity_cone_gauge_and_volume_identities]
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_natCast, Nat.cast_sub hi]

end spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure.cone_gauge_and_volume_identities
