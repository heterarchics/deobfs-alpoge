module
public import Proofs.witt_vector_modular_forms
import Proofs.adelic_cone_integral
import Proofs.adelic_point_membership
import Proofs.teichmuller_cone_admissibility
import Proofs.lagrange_basis_teichmuller
import Proofs.gauge_function_additivity
import Proofs.lattice_eval_orthogonal
import Proofs.inner_product_boxplus_ops

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.cone_evaluation_bounds.entropy_bilinear_form_bounds.compatible_weight_decomposition
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix spectral_character_approximation.witt_vector_p_adic_framework spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.cone_evaluation_bounds.witt_vector_modular_form_construction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {X : equivariant_zeta_structure m Ω (inner_product_module_map_teichmuller p (combined_subspace U) (combined_subspace U))}
  {φ : Ω.tomatroid_structure_entropy_decomposition_determinant_4.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_4} (hφ : finite_strict_complete_distance.preserves_length φ) {ξ : encoding_function_type W (m + 1)} {c : Fin (r + 1) → ℕ → ℝ≥0}

namespace teichmuller_cone_integral

theorem teichmuller_map_is_measurable : uniform_random_variable (fun ω α => lift_to_zmod_power (p := p) (m := m) ι r α ω) := by
  have h := measurable_split_coordinates (p := p) (m := m) (ι := ι) (1 : transfer_structure_congruence p m) (r + 1)
  simpa [lift_to_zmod_power, probabilistic_independence_bounds.no_bad_pair_up_to_r] using h

theorem cone_scaled_eq_matrix_transform (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U)) =
      scalar_multiple_of_set_sequence (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [scalar_multiple_of_set_sequence, additive_combinatorics_sieve.Cone.truncate_at_j, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem matrix_transform_is_admissible (k : Fin (r + 1) → ℕ) (n : ℕ) :
    antitone_finitely_supported n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem scaled_cone_meets_property (k : Fin (r + 1) → ℕ) (n : ℕ) (hU : MeasurableSet U) (hUI : U ⊆ open_interval_one_to_p p) :
    all_satisfy_predicate n (fun i => k i • additive_combinatorics_sieve.Cone.truncate_at_j n (combined_subspace U)) := by
  rw [cone_scaled_eq_matrix_transform k n U]
  exact binomial_matrix_interpolation_properties.single_term_is_good (matrix_transform_is_admissible _ _) hU hUI

theorem cone_integral_scalar_mul (n k : ℕ) (a b : ℕ → ℝ → ℝ≥0) :
    additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (k • a) b = (k : ℝ) * additive_combinatorics_sieve.Cone.cross_sum_p_adic p n a b := by
  unfold additive_combinatorics_sieve.Cone.cross_sum_p_adic
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold inner_product_module_map_teichmuller
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator, Pi.smul_apply, nsmul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem decompose_integral_into_two_parts (n : ℕ) (γ : ℝ → ℝ≥0) (a : mono_data r) :
    cone_pairing_sum p n (constant_scalar_cone_sequence r n γ) a = cone_pairing_sum p n (decreasing_scalar_cone_sequence r n γ) a + cone_pairing_sum_reversed p n (decreasing_scalar_cone_sequence r n γ) a := by
  unfold cone_pairing_sum_reversed cone_pairing_sum
  rw [← Equiv.sum_comp Fin.revPerm (fun i => additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (decreasing_scalar_cone_sequence r n γ i) ((a ∘ Fin.rev) i)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := k.isLt
  have e : r - ((Fin.rev k : Fin (r + 1)) : ℕ) = (k : ℕ) := by
    rw [Fin.val_rev]
    omega
  simp only [Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev, decreasing_scalar_cone_sequence, constant_scalar_cone_sequence, cone_integral_scalar_mul]
  rw [e, Nat.cast_sub (by omega : (k : ℕ) ≤ r)]
  ring

end teichmuller_cone_integral

theorem existence_of_compatible_weight_decomposition (hU : IsOpen U) (hUI : U ⊆ open_interval_one_to_p p) (ok : valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace U) lam)
    (hX : ∀ N, fg_or_eventually N → finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.ζ N) = S.modular_filter_def (combined_subspace U) lam ι N) (hc : antitone_finitely_supported (m + 1) c)
    (hfc : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : antitone_finitely_supported (m + 1) y)
    (hfy : modulus_growth_condition_sieve_constructions p (scalar_multiple_of_set_sequence y U)) (hgy : approximate_nondecreasing p (combined_subspace U) (scalar_multiple_of_set_sequence y U)) :
    ∃ w : W.M.F, cone_reversed_coefficients S (m + 1) (scalar_multiple_of_set_sequence y U) (fun ω α => lift_to_zmod_power (m := m) ι r α ω) = (mapped_polynomial_element hφ (X := X) r).eval_composed_with_w_nonzero ⊞₂ w ∧
      (mapped_polynomial_element hφ (X := X) r).good_matrix_predicate w ∧
      cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) + inner_product_form (mapped_polynomial_element hφ (X := X) r).up (witt_vector_mf_construction (U := U) (m := m) S ι c) ≤
        inner_product_form w (witt_vector_mf_construction (U := U) (m := m) S ι c) := by
  classical
  set Z : product_finite_type → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => lift_to_zmod_power (p := p) (m := m) ι r α ω with z_def_4
  obtain ⟨hsplit, h_weyl_norm⟩ := sieve_convolution_identities.sieve_decomposition_identity_sieve_convolution_identities S ι hφ hU hUI ok hX hy hfy
  have hfr := sieve_convolution_identities.convolution_identity_open_subset S ι hU hUI hy hfy hgy
  rw [hfr] at hsplit h_weyl_norm
  refine ⟨_, hsplit, h_weyl_norm, ?_⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z := teichmuller_cone_integral.teichmuller_map_is_measurable ι
  have h_chi_mul : MeasurableSet U := hU.measurableSet
  have ha : all_satisfy_predicate (m + 1) (scalar_multiple_of_set_sequence c U) := binomial_matrix_interpolation_properties.single_term_is_good hc h_chi_mul hUI
  have h_t_eq_s : all_satisfy_predicate (m + 1) (scalar_multiple_of_set_sequence y U) := binomial_matrix_interpolation_properties.single_term_is_good hy h_chi_mul hUI
  have hUT : all_satisfy_predicate (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) :=
    teichmuller_cone_integral.scaled_cone_meets_property (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) h_chi_mul hUI
  have mem_v : all_satisfy_predicate (m + 1) (constant_scalar_cone_sequence r (m + 1) (combined_subspace U)) :=
    teichmuller_cone_integral.scaled_cone_meets_property (fun _ : Fin (r + 1) => r) (m + 1) h_chi_mul hUI
  have hfU : modulus_growth_condition_sieve_constructions p (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) := by
    intro i j μ _
    simp only [decreasing_scalar_cone_sequence, Pi.smul_apply, Fin.val_succ, Fin.coe_castSucc]
    exact nsmul_le_nsmul_left zero_le (Nat.sub_le_sub_left (Nat.le_succ _) r)
  have adelic_point_in_open := adelic_cone_construction.adelic_point_membership_in_open_set S ι hφ (r := r) hU hUI ok hX
  have hk := cone_pairwise_comparison S ι hφ hU hUI ok hX hc
  have h_step_decomp_iff := (adelic_point_in_open.step_partition_characterization (witt_vector_mf_construction (U := U) (m := m) S ι c)).1 hk.1
  have i_two_ge_one := additive_pairing (witt_vector_mf_construction (U := U) (m := m) S ι c)
    (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) Z 1 ⊞₂ cone_with_integer_shift S (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) Z 0)
    (finite_strict_complete_distance.lift_filter_from_submodule φ (hφ Unit) (X.sum_inr_zero_extension (-((r : ℤ) • uniform_weight_vector_cone_evaluation_bounds_3 r))).up)
  have alpha_plus_three_le_two_pow_i_two := additive_pairing (witt_vector_mf_construction (U := U) (m := m) S ι c) (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) Z 1)
    (cone_with_integer_shift S (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) Z 0)
  have h_decomp_14 : inner_product_form (cone_with_integer_shift S (m + 1) (scalar_multiple_of_set_sequence y U) Z 1) (witt_vector_mf_construction (U := U) (m := m) S ι c) =
      cone_pairing_sum p (m + 1) (scalar_multiple_of_set_sequence y U) (scalar_multiple_of_set_sequence c U) := by
    have h := cross_eval_same_residue S h_t_eq_s ha one_point_weighted_sum_probabilistic_independence_bounds (some 1)
    simpa [cone_family_by_option_int, witt_vector_mf_construction] using h
  have h_all_in_k0 : inner_product_form (cone_with_integer_shift S (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) Z 0) (witt_vector_mf_construction (U := U) (m := m) S ι c) =
      cone_pairing_sum_reversed p (m + 1) (decreasing_scalar_cone_sequence r (m + 1) (combined_subspace U)) (scalar_multiple_of_set_sequence c U) := by
    have h := cross_eval_distinct_mod_p S hUT ha hfU hfc one_point_weighted_sum_probabilistic_independence_bounds (u := some 1) (v := some 0)
      (by simp [option_int_type.mk_word])
    simpa [cone_family_by_option_int, witt_vector_mf_construction] using h
  have main_result_instance_witt_vector_weight_filtration : inner_product_form (cone_with_integer_shift S (m + 1) (constant_scalar_cone_sequence r (m + 1) (combined_subspace U)) Z 0) (witt_vector_mf_construction (U := U) (m := m) S ι c) =
      cone_pairing_sum p (m + 1) (constant_scalar_cone_sequence r (m + 1) (combined_subspace U)) (scalar_multiple_of_set_sequence c U) := by
    have h0 := cone_eval_constant_poly S mem_v (fun _ => rfl) one_point_weighted_sum_probabilistic_independence_bounds (some 0)
    have h1 := cone_eval_constant_poly S mem_v (fun _ => rfl) one_point_weighted_sum_probabilistic_independence_bounds (some 1)
    have h := cross_eval_same_residue S mem_v ha one_point_weighted_sum_probabilistic_independence_bounds (some 1)
    simp only [cone_family_by_option_int] at h0 h1 h
    rw [h0, ← h1]
    simpa [witt_vector_mf_construction] using h
  have hgr := teichmuller_cone_integral.decompose_integral_into_two_parts (p := p) (m + 1) (combined_subspace U) (scalar_multiple_of_set_sequence c U)
  have bound_monotone_exponent := boundary_integral_identity S ι hφ hU hUI ok hX hc hfc
  rw [inner_symm_normed_cone_structure] at h_decomp_14 h_all_in_k0 main_result_instance_witt_vector_weight_filtration
  rw [bound_monotone_exponent, inner_symm_normed_cone_structure]
  linarith

end spectral_character_approximation.cone_evaluation_bounds.entropy_bilinear_form_bounds.compatible_weight_decomposition
