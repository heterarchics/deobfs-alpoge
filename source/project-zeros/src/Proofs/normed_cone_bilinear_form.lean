module
public import Proofs.measure_convolution_construction
public import Proofs.cone_sequence_construction
public import Proofs.finite_product_relation
public import Proofs.cone_gauge_volume
public import Proofs.cone_eval_mod_p
public import Proofs.low_filtration_height
public import Proofs.zeta_subgroup_relations
public import Proofs.antipodal_normed_cone
public import Proofs.lattice_eval_orthogonal

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem bilinear_form_smul_indicator (t : ℝ≥0) :
    inner_product_module_map_teichmuller p (t • combined_subspace U) (t • combined_subspace U) = (t : ℝ) ^ 2 * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
  unfold inner_product_module_map_teichmuller
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem squared_norm_explicit_sum (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (v : option_int_type) :
    norm_from_origin (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) v) ^ 2 =
      (∑ i : Fin (r + 1), ((r : ℝ) - i) ^ 2) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
  have hb := open_subset_x (p := p) (r := r) hW hUo hUI
  rw [← norm_sq_eq_sq_norm, cross_eval_same_residue S hb hb (construction_cone_separation_and_measure_2 (ι := ι)) v, cone_pairing_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : decreasing_scalar_cone_sequence r 1 (combined_subspace U) i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U) := by
    funext k μ
    simp only [decreasing_scalar_cone_sequence, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have e0 : (((r - (i : ℕ) : ℕ) : ℝ≥0) • additive_combinatorics_sieve.Cone.truncate_at_j 1 (combined_subspace U)) 0 = ((r - (i : ℕ) : ℕ) : ℝ≥0) • combined_subspace U := by
    funext μ
    simp [additive_combinatorics_sieve.Cone.truncate_at_j]
  rw [e, additive_combinatorics_sieve.Cone.cross_sum_p_adic, Finset.sum_range_one, e0, additive_combinatorics_sieve.Cone.cone_convolution_energy.cone_scaling_idempotent hUI, bilinear_form_smul_indicator]
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_natCast, Nat.cast_sub hi]

theorem squared_norm_general_construction (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hUo : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (h_theta_param_2 : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam) (v : option_int_type) :
    norm_from_origin (def_height_bounds_and_constructions_3 S U lam ι r v) ^ 2 = (∑ i, density_x r i ^ 2) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U) := by
  have h_le_two_s_minus_t := (S.triple_property_of_approximation (ι := ι) h_theta_param_2 0 (r + 1)).1
  have h_weyl_norm := open_set_relation_iteration S (r := r) (ι := ι) hW hUo hUI h_theta_param_2 v
  have embed_extended_into_augmented := (h_le_two_s_minus_t.symm.step_partition_characterization _).1 h_weyl_norm
  have hT := squared_norm_explicit_sum S (ι := ι) (r := r) hW hUo hUI v
  have h_torus := cone_gauge_and_volume_identities.simplicial_complex_volume_identity S (r := r) (ι := ι) hW hUo hUI h_theta_param_2 v
  have nonvanishing_period := (antipodal_properties (show S.canonical_lift_to_function (combined_subspace U) ι (low p 0 (r + 1)) ⊞₂ S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1) = 0 from h_le_two_s_minus_t)).1
  have one_point_weighted_sum_probabilistic_independence_bounds := (S.mass_lower_bound_instance (ι := ι) (m := 0) h_theta_param_2).zeta_fg_squared_equals_kappa_times_log_relative_index (low_is_finitely_generated (r + 1))
  rw [S.fg_case_simplifies (lam := lam) (low_is_finitely_generated (r + 1)), low_filtration_decomposition.low_eq_constant_vector, entropy_of_direct_sum_equals_sum_indices (fun _ => le_rfl),
    ← low_filtration_decomposition.low_eq_constant_vector] at one_point_weighted_sum_probabilistic_independence_bounds
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at one_point_weighted_sum_probabilistic_independence_bounds
  unfold def_height_bounds_and_constructions_3
  rw [norm_sq_expansion, ← norm_sq_eq_sq_norm (((r : ℝ≥0) / 2) • _), smul_invariant_dist, norm_sq_eq_sq_norm, inner_smul_right_normed_cone_structure, hT, nonvanishing_period, one_point_weighted_sum_probabilistic_independence_bounds]
  have h_degree_le_n : inner_product_form (cone_family_by_option_int S 1 (decreasing_scalar_cone_sequence r 1 (combined_subspace U)) (index_split ι r) v) (S.weight_majorant_definition (combined_subspace U) lam ι 0 (r + 1)) =
      -((∑ i : Fin (r + 1), ((r : ℝ) - i)) * inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U)) := by
    linarith
  rw [h_degree_le_n]
  have hρ : ∑ i, density_x r i ^ 2 =
      ∑ i : Fin (r + 1), ((r : ℝ) - i) ^ 2 - r * ∑ i : Fin (r + 1), ((r : ℝ) - i) + (r + 1) * ((r : ℝ) / 2) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hc : (r + 1 : ℝ) * ((r : ℝ) / 2) ^ 2 = ∑ _i : Fin (r + 1), ((r : ℝ) / 2) ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [density_x]
    ring
  rw [hρ]
  push_cast
  ring

end spectral_character_approximation.cone_evaluation_bounds.cone_separation_and_measure
