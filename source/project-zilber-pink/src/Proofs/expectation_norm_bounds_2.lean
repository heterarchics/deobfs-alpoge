module
public import Proofs.convolution_sieve_hypotheses
public import Proofs.smoothed_fourier_bounds
public import Proofs.cone_condition_distance
public import Proofs.teichmuller_map_properties
public import Proofs.ball_truncation_lattice
public import Proofs.kernel_equivariance_local
public import Proofs.coordinate_dependence_reindex
public import Proofs.zmod_digit_extraction
public import Proofs.projection_norm_lipschitz
public import Proofs.gaussian_factor_summation
public import Proofs.martingale_eval_projection
public import Proofs.lattice_projection_contraction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Cone additive_combinatorics_sieve.sequence_construction_and_weighted_identities additive_combinatorics_sieve.measurable_bounded_integrals

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} {automorphic_data_structure_automorphic_equivariance_bounds : zeta_measure_structure D} {n : ℕ}
  {convolution_arg_2 convolution_arg : saturation_set → ZMod (p ^ n)} {t lam e S : ℝ} {k i₀ : ℕ} {om : ℕ → ℝ → ℝ≥0} {I₀ : Finset pair_index_type_entropy_decomposition_determinant}
  {G : Subgroup equiv_relabeling_as_monodromy_matrix} [Fintype G] {Y N' H' : ℕ} {ε₁ δ' δ M η h_complexity_nn ζ : ℝ}

namespace expectation_and_bilinear_form_bounds

theorem expectation_upper_bound {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (B : ℝ) (h : ∀ i, f i ≤ B) :
    𝔼 i, f i ≤ B := by
  rw [Finset.expect_eq_sum_div_card, div_le_iff₀ (by exact_mod_cast Finset.univ_nonempty.card_pos)]
  calc ∑ i, f i ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => h i
    _ = B * (Finset.univ : Finset ι).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem absolute_expectation_upper_bound {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (B : ℝ) (h : ∀ i, |f i| ≤ B) :
    |𝔼 i, f i| ≤ B := by
  refine abs_le.2 ⟨?_, expectation_upper_bound f B fun i => (abs_le.1 (h i)).2⟩
  have := expectation_upper_bound (fun i => -f i) B fun i => by have := (abs_le.1 (h i)).1; linarith
  rw [Finset.expect_neg_distrib] at this
  linarith

theorem bilinear_form_norm_bound_expectation_and_bilinear_form_bounds (s : OnePoint (positive_valuation_set p)) (z : W.M.F) (w : linear_recurrence_and_polynomial_bounds p W.M) : |martingale_type_via_monotone_linear_growth.derivation_image s z w| ≤ p_adic_norm_formula z * p_adic_norm_formula w := by
  have a := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z w s z 0
  have b := martingale_type_via_monotone_linear_growth.sup_norm_lipschitz_z w s 0 z
  have hz : dist z (0 : W.M.F) = p_adic_norm_formula z := by
    rw [dist_comm]; simpa using dist_op_right (0 : W.M.F) z
  rw [martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, sub_zero, hz] at a
  rw [martingale_type_via_monotone_linear_growth.eval_at_zero_is_zero_evaluation_continuity_lipschitz, zero_sub, dist_comm, hz] at b
  exact abs_le.2 ⟨by linarith, a⟩

end expectation_and_bilinear_form_bounds

open expectation_and_bilinear_form_bounds

namespace sieve_hypotheses_structure

variable (F : sieve_hypotheses_structure automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_complexity_nn ζ)
include F

theorem predicate_holds_norm_bounds_of_constructed_objects : decreasing_truncated_sequence_prop n om :=
  additive_combinatorics_sieve.Cone.cone_monotonicity_and_distance_bounds.cone_condition_monotone_in_n F.hyps.iterative_join (by
    have h1 := F.hyps.h_threshold_2
    have h2 : 0 < 1 / (2 * e) := by have := F.hyps.chain_edge_lengths_positive; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith))

theorem norm_bound_of_construction {a c : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M) (h_c_sq_bound : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) (s : OnePoint (ZMod p)) :
    p_adic_norm_formula (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n a c convolution_arg_2 convolution_arg s) ≤ 6 * M ^ 2 :=
  convolution_smoothed_fourier_bound automorphic_data_structure_automorphic_equivariance_bounds F.hw F.hM F.hn F.hnp ha hc ha4 h_c_sq_bound (single_update_comb_eq F.equiv_extension_preserves_injectivity s).1

theorem four_quantities_bounded_by_4M (i : ℕ) (μ : ℝ) :
    (pS t lam e om n i μ : ℝ) ≤ 4 * M ∧ (q_sequence t lam e om n i μ : ℝ) ≤ 4 * M ∧
      (w_sequence t lam e om n i μ : ℝ) ≤ 4 * M ∧ (sequence_x t lam e om n i μ : ℝ) ≤ 4 * M := by
  have h := bound_le_self F.hyps i μ
  have h1 := F.hSM; have h2 := F.hn; have h3 := F.hM
  exact ⟨by linarith [h.1], by linarith [h.2.1], by linarith [h.2.2.1], by linarith [h.2.2.2.1]⟩

theorem norm_of_main_construction_bound : p_adic_norm_formula (convolution_of_two_measures automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg) ≤ 6 * M ^ 2 := by
  have hb : ∀ i μ, (om i μ : ℝ) ≤ 4 * M := fun i μ => by
    have := F.hyps.product_bound_approximation_growth_bounds i μ; linarith [F.hSM, F.hM]
  exact convolution_smoothed_fourier_bound automorphic_data_structure_automorphic_equivariance_bounds F.hw F.hM F.hn F.hnp F.predicate_holds_norm_bounds_of_constructed_objects F.predicate_holds_norm_bounds_of_constructed_objects hb hb F.equiv_extension_preserves_injectivity

theorem norm_equality_norm_bounds_of_constructed_objects : p_adic_norm_formula (indexed_module_construction W I₀) = p_adic_norm_formula (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) := by
  have h1 := (satisfies_with_energy (W := W) I₀).2
  have h2 := norm_sq_W_eq_H (W := W) (independent_family_measure.reindex_is_local I₀)
  exact (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)).1 (h1.trans h2.symm)

theorem convex_combination_bound_sieve_approximation_bounds_2 (v : ℤ) (g : equiv_relabeling_as_monodromy_matrix) :
    p_adic_norm_formula (t.toNNReal • ((convolution_of_two_measures automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg ⊞₂ gamma_condition W (combined_modular_function_with_weight Y N' v)) ⊞₂
      (1 / 2 + e.toNNReal) • (g • indexed_module_construction W I₀))) ≤ 8 * t * M ^ 2 := by
  have height_of_finite_family_nonneg : 0 ≤ t := F.hyps.good_state_pos.le
  rw [norm_smul_nnreal, Real.coe_toNNReal _ height_of_finite_family_nonneg]
  have h1 := entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_reduction_relation.add_subadditive_norm (convolution_of_two_measures automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg ⊞₂ gamma_condition W (combined_modular_function_with_weight Y N' v))
    ((1 / 2 + e.toNNReal) • (g • indexed_module_construction W I₀))
  have h2 := entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_reduction_relation.add_subadditive_norm (convolution_of_two_measures automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg) (gamma_condition W (combined_modular_function_with_weight Y N' v))
  rw [norm_smul_nnreal, sc_teichmuller_lift.sigma_preserves_measure, F.norm_equality_norm_bounds_of_constructed_objects] at h1
  have h3 := F.norm_of_main_construction_bound
  have h4 := F.h_norm_bound_7 v
  have h5 := F.h_norm_bound_17
  have hM := F.hM
  have hθ : ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) ≤ 3 / 4 := by
    have := F.hyps.degree_bound_under_map_over_morphism
    push_cast
    rw [Real.coe_toNNReal']
    have : max e 0 ≤ 1 / 4 := max_le this (by norm_num)
    linarith
  have h_siegel_exists : (0 : ℝ) ≤ ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  have hT : 0 ≤ p_adic_norm_formula (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) := norm_nonneg_normed_cone_structure_3 _
  have H_product_rule : ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) * p_adic_norm_formula (gamma_condition W (coordinate_projection_probabilistic_independence_bounds I₀)) ≤ M := by
    nlinarith
  have m_le_m_sq : M ≤ M ^ 2 := by nlinarith
  have : p_adic_norm_formula ((convolution_of_two_measures automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg ⊞₂ gamma_condition W (combined_modular_function_with_weight Y N' v)) ⊞₂
      (1 / 2 + e.toNNReal) • (g • indexed_module_construction W I₀)) ≤ 8 * M ^ 2 := by linarith
  nlinarith

theorem norm_bound_beta_eta : p_adic_norm_formula F.T.β.η ≤ 7 * M ^ 2 := by
  have hs := F.T.β.h_support_dist ((0 : ZMod p) : OnePoint (ZMod p))
  have h1 := martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3 F.T.β.η (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p)))
  have h2 := entropy_decomposition_determinant.probabilistic_independence_bounds.matrix_reduction_relation.triangle_ineq_x
    (F.T.β.η.box_sum_over_finite_set (proportional_entries_from (K := positive_valuation_set p) p ((0 : ZMod p) : OnePoint (ZMod p))))
    (cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (pS t lam e om n) (q_sequence t lam e om n) convolution_arg_2 convolution_arg ((0 : ZMod p) : OnePoint (ZMod p)))
  have hst := for_pS_and_helpers F.hyps
  have h3 := F.norm_bound_of_construction hst.1 hst.2.1 (fun i μ => (F.four_quantities_bounded_by_4M i μ).1) (fun i μ => (F.four_quantities_bounded_by_4M i μ).2.1)
    ((0 : ZMod p) : OnePoint (ZMod p))
  have hε : ε₁ ≤ 1 := by
    have := F.sieve_error_bound_3; have := F.hδ1; have := F.hη; have := F.h_nonneg_22; linarith
  have hM := F.hM
  have m_le_m_sq : 1 ≤ M ^ 2 := by nlinarith
  rw [h1] at h2
  linarith

theorem norm_bound_scaled_construction (s : OnePoint (ZMod p)) :
    p_adic_norm_formula (t.toNNReal • cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (w_sequence t lam e om n) (sequence_x t lam e om n) convolution_arg_2 convolution_arg s) ≤ 6 * t * M ^ 2 := by
  have height_of_finite_family_nonneg : 0 ≤ t := F.hyps.good_state_pos.le
  have hst := for_pS_and_helpers F.hyps
  have h := F.norm_bound_of_construction hst.2.2.1 hst.2.2.2 (fun i μ => (F.four_quantities_bounded_by_4M i μ).2.2.1)
    (fun i μ => (F.four_quantities_bounded_by_4M i μ).2.2.2) s
  rw [norm_smul_nnreal, Real.coe_toNNReal _ height_of_finite_family_nonneg]
  nlinarith

theorem bilinear_form_bound_norm_and_expectation_bounds (s : OnePoint (positive_valuation_set p)) (w : linear_recurrence_and_polynomial_bounds p W.M) :
    |error_term_with_inverse_point automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e om F.T.β.η s w| ≤ 13 * t * M ^ 2 * p_adic_norm_formula w := by
  have height_of_finite_family_nonneg : 0 ≤ t := F.hyps.good_state_pos.le
  unfold error_term_with_inverse_point
  have h1 := bilinear_form_norm_bound_expectation_and_bilinear_form_bounds s (t.toNNReal • cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (w_sequence t lam e om n) (sequence_x t lam e om n) convolution_arg_2 convolution_arg
    (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) s)) w
  have h2 := F.norm_bound_scaled_construction (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) s)
  have h3 := inner_le_norm_mul_norm_normed_cone_structure_3 F.T.β.η w
  have h4 := F.norm_bound_beta_eta
  have hw := norm_nonneg_normed_cone_structure_3 w
  have h5 : p_adic_norm_formula (t.toNNReal • cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (w_sequence t lam e om n) (sequence_x t lam e om n) convolution_arg_2 convolution_arg
      (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) s)) * p_adic_norm_formula w ≤ 6 * t * M ^ 2 * p_adic_norm_formula w :=
    mul_le_mul_of_nonneg_right h2 hw
  have reduction_coordinate_height_dichotomy : |t * fin_sum_inclusion F.T.β.η w| ≤ 7 * t * M ^ 2 * p_adic_norm_formula w := by
    rw [abs_mul, abs_of_nonneg height_of_finite_family_nonneg]
    calc t * |fin_sum_inclusion F.T.β.η w| ≤ t * (p_adic_norm_formula F.T.β.η * p_adic_norm_formula w) := mul_le_mul_of_nonneg_left h3 height_of_finite_family_nonneg
      _ ≤ t * (7 * M ^ 2 * p_adic_norm_formula w) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hw) height_of_finite_family_nonneg
      _ = 7 * t * M ^ 2 * p_adic_norm_formula w := by ring
  calc _ ≤ |martingale_type_via_monotone_linear_growth.derivation_image s (t.toNNReal • cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (w_sequence t lam e om n) (sequence_x t lam e om n) convolution_arg_2 convolution_arg
        (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) s)) w| + |t * fin_sum_inclusion F.T.β.η w| := abs_sub _ _
    _ ≤ 13 * t * M ^ 2 * p_adic_norm_formula w := by linarith

end sieve_hypotheses_structure

theorem norm_of_composed_map_bound (F : sieve_hypotheses_structure automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_complexity_nn ζ)
    (θ : (Bool × Fin H') × G) : p_adic_norm_formula (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G θ) ≤ 8 * t * M ^ 2 := by
  unfold combined_measure_element
  exact F.convex_combination_bound_sieve_approximation_bounds_2 _ _

theorem lipschitz_bound_additive_combinatorics_sieve (F : sieve_hypotheses_structure automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_complexity_nn ζ)
    (s : OnePoint (positive_valuation_set p)) (w w' : linear_recurrence_and_polynomial_bounds p W.M) :
    error_term_with_inverse_point automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e om F.T.β.η s w - error_term_with_inverse_point automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e om F.T.β.η s w' ≤
      13 * t * M ^ 2 * dist w w' := by
  unfold error_term_with_inverse_point
  have height_of_finite_family_nonneg : 0 ≤ t := F.hyps.good_state_pos.le
  have h1 := martingale_type_via_monotone_linear_growth.eval_lipschitz_bound_evaluation_continuity_lipschitz w w' s (t.toNNReal • cone_construction_cone_evaluation_decomposition_2 automorphic_data_structure_automorphic_equivariance_bounds n (w_sequence t lam e om n) (sequence_x t lam e om n) convolution_arg_2 convolution_arg
    (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) s))
  have h2 := F.norm_bound_scaled_construction (Function.invFun (proportional_entries_from (K := positive_valuation_set p) p) s)
  have h3 := inner_lipschitz_in_second_arg F.T.β.η w' w
  have h4 := F.norm_bound_beta_eta
  have hd : 0 ≤ dist w w' := dist_nonneg
  rw [dist_comm] at h3
  have h5 := mul_le_mul_of_nonneg_right h2 hd
  have reduction_coordinate_height_dichotomy : t * (p_adic_norm_formula F.T.β.η * dist w w') ≤ t * (7 * M ^ 2 * dist w w') :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hd) height_of_finite_family_nonneg
  have h7 : t * (fin_sum_inclusion F.T.β.η w' - fin_sum_inclusion F.T.β.η w) ≤ t * (p_adic_norm_formula F.T.β.η * dist w w') :=
    mul_le_mul_of_nonneg_left h3 height_of_finite_family_nonneg
  nlinarith

open Classical in
theorem expectation_difference_bound [NeZero H'] (F : sieve_hypotheses_structure automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e S k i₀ om I₀ G Y N' H' ε₁ δ' δ M η h_complexity_nn ζ)
    (w : linear_recurrence_and_polynomial_bounds p W.M) (hw : p_adic_norm_formula w ≤ k * (8 * t * M ^ 2)) (A' : Set (OnePoint (positive_valuation_set p)))
    (hA' : A' ⊆ complement_set_one_point p H' k) :
    (𝔼 θ : (Bool × Fin H') × G, if character_evaluation_onepoint p Y H' G θ ∈ A' then
        martingale_type_via_monotone_linear_growth.derivation_image (character_evaluation_onepoint p Y H' G θ) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G θ) w -
          error_term_with_inverse_point automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e om F.T.β.η (character_evaluation_onepoint p Y H' G θ) w else 0) ≤
      10 ^ 4 * t * lam * M ^ 4 * (δ + ζ) := by
  have height_of_finite_family_nonneg : 0 ≤ t := F.hyps.good_state_pos.le
  have hM := F.hM
  have hwn := norm_nonneg_normed_cone_structure_3 w
  set f : ℤ → ℝ := fun v => if proportional_entries_from (K := positive_valuation_set p) p (((v : ZMod p) : OnePoint (ZMod p))) ∈ A' then
      averaged_smoothed_function_with_offset I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
          (convolution_of_two_measures automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg ⊞₂ gamma_condition W (combined_modular_function_with_weight Y N' v)) -
        error_term_with_inverse_point automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e om F.T.β.η (proportional_entries_from (K := positive_valuation_set p) p ((v : ZMod p) : OnePoint (ZMod p))) w
      else 0 with hf
  have h_sieve_weight_2 : (𝔼 θ : (Bool × Fin H') × G, if character_evaluation_onepoint p Y H' G θ ∈ A' then
        martingale_type_via_monotone_linear_growth.derivation_image (character_evaluation_onepoint p Y H' G θ) (combined_measure_element automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg t e Y N' H' I₀ G θ) w -
          error_term_with_inverse_point automorphic_data_structure_automorphic_equivariance_bounds n convolution_arg_2 convolution_arg t lam e om F.T.β.η (character_evaluation_onepoint p Y H' G θ) w else 0) =
      𝔼 x : Bool × Fin H', f (indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' x) := by
    rw [← Finset.univ_product_univ, Finset.expect_product]
    refine Finset.expect_congr rfl fun x _ => ?_
    simp only [hf, character_evaluation_onepoint, combined_measure_element, averaged_smoothed_function_with_offset]
    by_cases h : proportional_entries_from (K := positive_valuation_set p) p ((((indexing_map_density_and_fiber_bounds.negated_fin_embedding Y H' x : ℤ)) : ZMod p) : OnePoint (ZMod p)) ∈ A'
    · simp only [h, ↓reduceIte]
      rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
    · simp [h]
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ v, |f v| ≤ 21 * t * M ^ 2 * p_adic_norm_formula w := by
    intro v
    simp only [hf]
    split_ifs
    · have h1 : |averaged_smoothed_function_with_offset I₀ G ((v : ZMod p) : OnePoint (ZMod p)) t.toNNReal w (1 / 2 + e.toNNReal)
          (convolution_of_two_measures automorphic_data_structure_automorphic_equivariance_bounds n om convolution_arg_2 convolution_arg ⊞₂ gamma_condition W (combined_modular_function_with_weight Y N' v))| ≤ 8 * t * M ^ 2 * p_adic_norm_formula w := by
        unfold averaged_smoothed_function_with_offset
        refine absolute_expectation_upper_bound _ _ fun g => (bilinear_form_norm_bound_expectation_and_bilinear_form_bounds _ _ _).trans ?_
        exact mul_le_mul_of_nonneg_right (F.convex_combination_bound_sieve_approximation_bounds_2 v g) hwn
      have h2 := F.bilinear_form_bound_norm_and_expectation_bounds (proportional_entries_from (K := positive_valuation_set p) p ((v : ZMod p) : OnePoint (ZMod p))) w
      calc _ ≤ _ := abs_sub _ _
        _ ≤ 21 * t * M ^ 2 * p_adic_norm_formula w := by linarith
    · simp only [abs_zero]; positivity
  have extended_node_to_base := indexing_map_density_and_fiber_bounds.expected_difference_bound (H := Y) (H' := H') (p := p) (f := f) homogeneous_poly_eval_bound_galois_valuation_analytic_structure F.y_le_p
    (by rw [Nat.cast_sub F.y_le_p]; exact F.p_minus_y_bound)
  have hsq : √(h_complexity_nn + 2 * η + ε₁) ≤ δ := by
    calc √(h_complexity_nn + 2 * η + ε₁) ≤ √(δ ^ 2) := Real.sqrt_le_sqrt F.sieve_error_bound_3
      _ = δ := Real.sqrt_sq F.h_delta_nonneg_3
  have h_le_sum_2 : p ≤ Y + H' := by
    have h1 := F.p_minus_y_bound
    have h2 : ζ * H' ≤ H' := mul_le_of_le_one_left (Nat.cast_nonneg _) F.hζ
    exact_mod_cast (show (p : ℝ) ≤ Y + H' by linarith)
  have y_le_p := F.y_le_p
  have h_lift_preserves_pair : ∀ j : Fin H', (f ((j : ℤ) + 1) + f ((j : ℤ) + 1 + p)) / 2 ≤
      t * p_adic_norm_formula w * (100 * M ^ 2 * δ) := by
    intro j
    have hj := j.isLt
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ((((j : ℤ) + 1 + p : ℤ) : ZMod p) : OnePoint (ZMod p)) =
        ((((j : ℤ) + 1 : ℤ) : ZMod p) : OnePoint (ZMod p)) := by
      push_cast; simp
    simp only [hf, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation]
    split_ifs with h
    · obtain ⟨c, hc, hcb, -⟩ := hA' h
      have hvc : (((j : ℤ) + 1 : ℤ) : ZMod p) = c := by
        have := (proportional_entries_from (K := positive_valuation_set p) p).injective hc
        exact_mod_cast this
      have hs : ((((j : ℤ) + 1 : ℤ) : ZMod p) : OnePoint (ZMod p)) ∉ finset_to_onepoint_image p H' k := by
        intro hm
        simp only [finset_to_onepoint_image, Finset.mem_image] at hm
        obtain ⟨c', hc', he⟩ := hm
        have : c' = (((j : ℤ) + 1 : ℤ) : ZMod p) := by exact_mod_cast he
        exact hcb (hvc ▸ this ▸ hc')
      have hv1 : |((j : ℤ) + 1)| ≤ H' := abs_le.2 ⟨by omega, by omega⟩
      have global_presentation_existence_conjecture_trivial : |((j : ℤ) + 1) + p - Y| ≤ 2 * H' := abs_le.2 ⟨by omega, by omega⟩
      have main_structure_graded_algebra_evaluation_complex := (F.edges ((j : ℤ) + 1) hv1 global_presentation_existence_conjecture_trivial).some
      have hnl := s_plus_U13_bound automorphic_data_structure_automorphic_equivariance_bounds F.hw F.hyps F.equiv_extension_preserves_injectivity F.T F.h_delta_prime_bound F.hM F.hn F.hnp F.hSM F.ht hs main_structure_graded_algebra_evaluation_complex F.hη F.h_nonneg_22
        (by linarith [F.sieve_error_bound_3, F.hδ1]) F.hH le_rfl F.hG w F.h_norm_bound_17 (F.hpr _)
      rw [shift_invariant_convolution automorphic_data_structure_automorphic_equivariance_bounds F.equiv_extension_preserves_injectivity F.predicate_holds_norm_bounds_of_constructed_objects, shift_invariant_convolution automorphic_data_structure_automorphic_equivariance_bounds F.equiv_extension_preserves_injectivity F.predicate_holds_norm_bounds_of_constructed_objects] at hnl
      have hb : t * p_adic_norm_formula w * (100 * M ^ 2 * √(h_complexity_nn + 2 * η + ε₁)) ≤ t * p_adic_norm_formula w * (100 * M ^ 2 * δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
      simp only [error_term_with_inverse_point, lipschitz_homomorphism_fiber_function.inv_fun_left_id_one_point]
      simp only [convolution_of_two_measures] at hnl ⊢
      linarith
    · simp only [add_zero, zero_div]
      have := F.h_delta_nonneg_3
      positivity
  have hj := expectation_upper_bound _ _ h_lift_preserves_pair
  have hX : t * p_adic_norm_formula w ≤ 8 * t * lam * M ^ 2 := by
    rw [F.hyps.log_sum_expansion]
    calc t * p_adic_norm_formula w ≤ t * (k * (8 * t * M ^ 2)) := mul_le_mul_of_nonneg_left hw height_of_finite_family_nonneg
      _ = 8 * t * (k * t) * M ^ 2 := by ring
  have is_homogeneous_2 : 0 ≤ lam := by rw [F.hyps.log_sum_expansion]; positivity
  have h_delta_nonneg_3 := F.h_delta_nonneg_3
  have zeta_nonneg := F.zeta_nonneg
  have hA : 0 ≤ 100 * M ^ 2 * δ := by positivity
  have hB : 0 ≤ 21 * M ^ 2 * ζ := by positivity
  have h1 : t * p_adic_norm_formula w * (100 * M ^ 2 * δ) ≤ 8 * t * lam * M ^ 2 * (100 * M ^ 2 * δ) :=
    mul_le_mul_of_nonneg_right hX hA
  have h2 : 21 * t * M ^ 2 * p_adic_norm_formula w * ζ ≤ 8 * t * lam * M ^ 2 * (21 * M ^ 2 * ζ) := by
    calc 21 * t * M ^ 2 * p_adic_norm_formula w * ζ = t * p_adic_norm_formula w * (21 * M ^ 2 * ζ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hX hB
  have h3 : 0 ≤ t * lam * M ^ 4 * δ := by positivity
  have h4 : 0 ≤ t * lam * M ^ 4 * ζ := by positivity
  rw [h_sieve_weight_2]
  nlinarith

end additive_combinatorics_sieve
