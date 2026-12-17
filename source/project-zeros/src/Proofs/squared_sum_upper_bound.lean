module
public import Proofs.lagrange_basis_quadratic_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions.lagrange_basis_quadratic_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.lattice_approximation_constructions

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem sum_over_range_upper_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (L : tensor_parameter_structure p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) {B : Set ℝ} (hB : measurable_set_condition_lattice_approximation_constructions L B) :
    ∑ j ∈ Finset.range n, cone_integral_bound_cone_evaluation_bounds_3 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      cone_pairing_sum p n (tensor_entry_construction r L.a L.b L.c) (tensor_entry_construction r L.a L.b L.c) +
        ∑ e ∈ odd_range_filter L.a L.lo, cone_pairing_sum p n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) +
          cone_pairing_sum p n (complement_indicator_function r L.a L.lo L.b L.c B) (complement_indicator_function r L.a L.lo L.b L.c B) + log_bound_expression_lattice_approximation_constructions p r n := by
  haveI : IsFiniteMeasure (inverse_measure_on_Ico p) := additive_combinatorics_sieve.frobenius_energy_measure.is_finite_measure_frobenius_energy_measure
  have height_product_bound := cone_scaled_decomposition.from_L (r := r) L
  have h_t := fun e => cone_scaled_decomposition.from_L_with_set (r := r) L hB.1 e
  have h_continuous_3 := cone_scaled_decomposition.measurable_set_measure_bound (r := r) L hB.1
  have gram_det_result : ∀ t : mono_data r, cone_pairing_sum p n t t =
      ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1), ∫ μ in open_interval_one_to_p p, (t i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p := by
    intro t
    simp only [cone_pairing_sum, additive_combinatorics_sieve.Cone.cross_sum_p_adic, additive_combinatorics_sieve.Cone.cone_functional_analysis.bilinear_form_integral_sq]
    exact Finset.sum_comm
  have complex_structure_sq : (inverse_measure_on_Ico p).real (open_interval_one_to_p p) ≤ Real.log p :=
    (measureReal_mono (Set.subset_univ _)).trans_eq additive_combinatorics_sieve.frobenius_energy_measure.entropy_real_part
  have hc0 : (0 : ℝ) ≤ (r + 1) * (r : ℝ) ^ 2 := by positivity
  have h_bit_decode_eq : ∀ j, cone_integral_bound_cone_evaluation_bounds_3 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      ∑ i : Fin (r + 1), ∫ μ in open_interval_one_to_p p, (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p +
        ∑ e ∈ odd_range_filter (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), ∫ μ in open_interval_one_to_p p, (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p +
          ∑ i : Fin (r + 1), ∫ μ in open_interval_one_to_p p, (complement_indicator_function r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p +
            (r + 1) * (r : ℝ) ^ 2 * Real.log p := by
    intro j
    have h_integrable_9 : Integrable (fun μ => ∑ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2)
        ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)) :=
      integrable_finset_sum _ fun i _ => square_integrable_wrt_measure height_product_bound i j
    have iL : Integrable (fun μ => ∑ e ∈ odd_range_filter (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
        (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2) ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)) :=
      integrable_finset_sum _ fun e _ => integrable_finset_sum _ fun i _ => square_integrable_wrt_measure (h_t e) i j
    have iC : Integrable (fun μ => ∑ i : Fin (r + 1), (complement_indicator_function r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2)
        ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)) :=
      integrable_finset_sum _ fun i _ => square_integrable_wrt_measure h_continuous_3 i j
    have h_integrable_sum_sq : Integrable (fun μ => ∑ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ odd_range_filter (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2)
        ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)) := h_integrable_9.add iL
    have h_integrable_sum_sq_2 : Integrable (fun μ => ∑ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ odd_range_filter (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), (complement_indicator_function r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2) ((inverse_measure_on_Ico p).restrict (open_interval_one_to_p p)) :=
      h_integrable_sum_sq.add iC
    have hmono : cone_integral_bound_cone_evaluation_bounds_3 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
        ∫ μ in open_interval_one_to_p p, (∑ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ e ∈ odd_range_filter (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2 +
            ∑ i : Fin (r + 1), (complement_indicator_function r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2) ∂inverse_measure_on_Ico p := by
      unfold cone_integral_bound_cone_evaluation_bounds_3
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => Finset.sum_nonneg fun i _ => sq_nonneg _)
        (h_integrable_sum_sq_2.add (integrable_const _)) ?_
      filter_upwards [ae_restrict_mem additive_combinatorics_sieve.Cone.cone_set_is_measurable] with μ hμ
      exact cone_sum_squares_decomposition hW hp L hN hB j hμ
    have add_closed : ∫ μ in open_interval_one_to_p p, (∑ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ e ∈ odd_range_filter (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2 +
            ∑ i : Fin (r + 1), (complement_indicator_function r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2) ∂inverse_measure_on_Ico p =
        ∫ μ in open_interval_one_to_p p, ∑ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p +
          ∫ μ in open_interval_one_to_p p, ∑ e ∈ odd_range_filter (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p +
            ∫ μ in open_interval_one_to_p p, ∑ i : Fin (r + 1), (complement_indicator_function r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p +
              (inverse_measure_on_Ico p).real (open_interval_one_to_p p) * ((r + 1) * (r : ℝ) ^ 2) := by
      rw [integral_add h_integrable_sum_sq_2 (integrable_const _), integral_add h_integrable_sum_sq iC, integral_add h_integrable_9 iL, setIntegral_const,
        smul_eq_mul]
    have d_n_times_sum_squared_plus_one : ∫ μ in open_interval_one_to_p p, ∑ i : Fin (r + 1), (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p =
        ∑ i : Fin (r + 1), ∫ μ in open_interval_one_to_p p, (tensor_entry_construction r L.a L.b L.c i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p :=
      integral_finset_sum _ fun i _ => square_integrable_wrt_measure height_product_bound i j
    have eL : ∫ μ in open_interval_one_to_p p, ∑ e ∈ odd_range_filter (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
          (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p =
        ∑ e ∈ odd_range_filter (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), ∫ μ in open_interval_one_to_p p, (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p :=
      (integral_finset_sum _ fun e _ => integrable_finset_sum _ fun i _ => square_integrable_wrt_measure (h_t e) i j).trans
        (Finset.sum_congr rfl fun e _ => integral_finset_sum _ fun i _ => square_integrable_wrt_measure (h_t e) i j)
    have mod_qn_lift : ∫ μ in open_interval_one_to_p p, ∑ i : Fin (r + 1), (complement_indicator_function r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p =
        ∑ i : Fin (r + 1), ∫ μ in open_interval_one_to_p p, (complement_indicator_function r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p :=
      integral_finset_sum _ fun i _ => square_integrable_wrt_measure h_continuous_3 i j
    linarith [mul_le_mul_of_nonneg_right complex_structure_sq hc0]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) => h_bit_decode_eq j
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hswap : ∑ j ∈ Finset.range n, ∑ e ∈ odd_range_filter (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
        ∫ μ in open_interval_one_to_p p, (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p =
      ∑ e ∈ odd_range_filter (L.a : ℝ) L.lo, ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
        ∫ μ in open_interval_one_to_p p, (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p :=
    Finset.sum_comm
  have hL : ∑ e ∈ odd_range_filter (L.a : ℝ) L.lo, cone_pairing_sum p n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) =
      ∑ e ∈ odd_range_filter (L.a : ℝ) L.lo, ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
        ∫ μ in open_interval_one_to_p p, (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e i j μ : ℝ) ^ 2 ∂inverse_measure_on_Ico p :=
    Finset.sum_congr rfl fun e _ => gram_det_result _
  have hH := gram_det_result (tensor_entry_construction r L.a L.b L.c)
  have hC := gram_det_result (complement_indicator_function r L.a L.lo L.b L.c B)
  unfold log_bound_expression_lattice_approximation_constructions
  linarith

end spectral_character_approximation.lattice_approximation_constructions.lagrange_basis_quadratic_bounds

namespace spectral_character_approximation.lattice_approximation_constructions.cone_scaled_decomposition

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.lattice_approximation_constructions

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}
  {Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)}

theorem squared_sum_upper_bound_with_independence (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : tensor_parameter_structure p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → option_int_type)
    (hℓ : ∀ v, (ℓ v).mk_word p = v) {Δ : Type} {Z' : product_finite_type → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, stabilizer_of_coloring Z' (y v)) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z) (h_sets_eq : Indep Z Z') {B : Set ℝ} (hB : measurable_set_condition_lattice_approximation_constructions L B) (s : option_int_type) :
    norm_from_origin (convolution_mixture S L r N ℓ y Z s) ^ 2 ≤
      cone_pairing_sum p n (tensor_entry_construction r L.a L.b L.c) (tensor_entry_construction r L.a L.b L.c) +
        ∑ e ∈ odd_range_filter L.a L.lo, cone_pairing_sum p n (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) (indicator_weighted_function r L.a L.c L.integral_closure_level_bounds B e) +
          cone_pairing_sum p n (complement_indicator_function r L.a L.lo L.b L.c B) (complement_indicator_function r L.a L.lo L.b L.c B) +
            norm_from_origin (fibonacci_map_zmod_p p N y (s.mk_word p)) ^ 2 + log_bound_expression_lattice_approximation_constructions p r n := by
  have hnorm : norm_from_origin (convolution_mixture S L r N ℓ y Z s) ^ 2 ≤
      ∑ j ∈ Finset.range n, cone_integral_bound_cone_evaluation_bounds_3 p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j +
        norm_from_origin (fibonacci_map_zmod_p p N y (s.mk_word p)) ^ 2 := by
    have h := full_variance_bound S hW hn one_point_weighted_sum_probabilistic_independence_bounds h_sets_eq N (fun _ => L.a • L.b) (fun _ => L.a • L.c)
      (fun _ => chebyshev_energy_correction_bounds.scalar_mul_preserves_bound L.valuation_growth_b L.valuation_le_n L.a)
      (fun _ => chebyshev_energy_correction_bounds.scalar_mul_preserves_bound L.truncated_sequence_prop L.valuation_le_n L.a) ℓ hℓ hy (s.mk_word p)
    rw [convolution_mixture, lagrange_basis_quadratic_bounds.scalar_mul_distributes_over_pair]
    exact h
  have hsum := lagrange_basis_quadratic_bounds.sum_over_range_upper_bound (r := r) hW hp L hN hB
  linarith

end spectral_character_approximation.lattice_approximation_constructions.cone_scaled_decomposition
