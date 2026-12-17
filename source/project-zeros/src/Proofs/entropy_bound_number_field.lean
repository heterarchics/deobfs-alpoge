module

public import Proofs.sieve_weighted_bounds
public import Proofs.eigenvalue_disjointness
public import Proofs.reduction_distance_bounds
public import Proofs.product_pairwise_distance
public import Proofs.bilinear_integral_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.prime_weight_entropy_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem entropy_bound_by_log_card_prime_weight_entropy_bounds {K : Type} [Field K] (W : admissible_structure_entropy_decomposition_determinant K) {Γ Δ : Type} [Fintype Γ] {V : product_finite_type → Γ} (hV : uniform_random_variable V)
    {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt Z V) : norm_from_origin (kernel_quotient_path_construction W Z) ^ 2 ≤ Real.log (Fintype.card Γ) := by
  rw [norm_sq_W_eq_H (hV.1.pair_relation_base one_point_weighted_sum_probabilistic_independence_bounds)]
  exact (entropy_deterministic_map hV.1 one_point_weighted_sum_probabilistic_independence_bounds).trans_eq hV.H

theorem entropy_sum_decomposition (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : ι → Type}
    [∀ i, Fintype (Γ i)] {X : ∀ i, product_finite_type → Γ i} (hX : uniform_random_variable (fun o i => X i o)) (y : ι → w.W.M.F)
    (hy : ∀ i, is_nonpositive_on_special_set (y i)) (hf : ∀ i, stabilizer_of_coloring (X i) (y i)) :
    norm_from_origin (span_of_finset_pairwise Finset.univ y) ^ 2 = ∑ i, norm_from_origin (y i) ^ 2 := by
  have h := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairing_with_sum hX y y hy hy hf hf
  simpa only [norm_sq_eq_sq_norm] using h

theorem scalar_mul_preserves_vanishing (w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {Δ : Type} {Z : product_finite_type → Δ} {x : w.W.M.F} (hx : stabilizer_of_coloring Z x) (c : ℝ≥0) :
    stabilizer_of_coloring Z (c • x) := by
  intro g hg
  rw [smul_comm, hx g hg]

theorem scaled_sum_bound_prime_weight_entropy_bounds {g : Parameters} {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ht : g.consistent_weighting a) (hm : ∀ k, Measurable (a k))
    (c : ℝ≥0) (h1 : ∀ k μ, c * a k μ ≤ 1) : (c : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve n a a ≤ n * (g.K * g.η) := by
  have hb : g.consistent_weighting (fun k μ => c * a k μ) :=
    ⟨fun k i hi μ hμ μ' hμ' => by simp only [ht.1 k i hi μ hμ μ' hμ'], fun k μ hμ => by simp [ht.2 k μ hμ]⟩
  have h := bilinear_form_bound_additive_combinatorics_sieve_3 (n := n) hb h1 (fun k => (hm k).const_mul c)
  have he : weighted_integral_sum_additive_combinatorics_sieve n (fun k μ => c * a k μ) (fun k μ => c * a k μ) = (c : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve n a a := by
    unfold weighted_integral_sum_additive_combinatorics_sieve
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_const_mul]
    congr 1
    funext μ
    push_cast
    ring
  linarith

theorem entropy_bound_number_field (E : main_structure_spectral_character_approximation L) (hc : 4 ≤ E.nat_matrix_to_real) (hZT : E.Z ≤ E.sc.T) {m q : ℕ} [NeZero q] {s : ℝ}
    (hs : 0 < s) {v : main_structure_spectral_character_approximation.weight_function_type L} (hon : bounded_measurable_function.is_pull_family E.g m (E.weighted_step_function v)) (hm1 : 1 ≤ m) (hmn : m ≤ E.sc.n)
    (hAv : ∀ τ j k, (E.A : ℝ) * v τ j k ≤ s) (h_graded_ring_cond : E.g.β ≤ s) (hq : is_admissible_packing E.w E.sc m q)
    {X : product_finite_type → vec_mod_q E.w.D q} (hX : uniform_random_variable X) :
    norm_from_origin (E.A • E.ℛ.sieve_map_definition (E.weighted_step_function v) q X) ^ 2 ≤
      s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z + 1) := by
  have hypotheses_imply_all_satisfying : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (E.weighted_step_function v) := ⟨hm1, hmn, E.g, E.beta_T_bounds, E.beta_times_t_le_b_2, hon⟩
  have h1 := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.resultant_difference_bound E.ℛ (by omega) (by omega) hypotheses_imply_all_satisfying hypotheses_imply_all_satisfying hq hX
  rw [norm_sq_eq_sq_norm] at h1
  have h_coeff_eq_5 := (abs_le.mp h1).2
  have h_z_nonneg : (0 : ℝ) < E.Z := by linarith [E.lower_bound_z]
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ E.A := (E.A).2
  have k_eta_bound_2 : (E.g.K : ℝ) * E.g.η ≤ Real.log E.Z := (Real.le_log_iff_exp_le h_z_nonneg).2 E.exp_neg_keta_le_three_pow
  have gram_det_result : (E.A : ℝ) ^ 2 * automorphism_family_distance m (E.weighted_step_function v) (E.weighted_step_function v) ≤
      s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z) := by
    unfold automorphism_family_distance
    rw [Finset.mul_sum]
    have hτ : ∀ τ : L ≃ₐ[ℚ] L, (E.A : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve m (E.weighted_step_function v τ) (E.weighted_step_function v τ) ≤
        s ^ 2 * (m * Real.log E.Z) := by
      intro τ
      set c : ℝ≥0 := E.A / s.toNNReal with h_c_def_4
      have h_basis_ext : (c : ℝ) = E.A / s := by
        rw [h_c_def_4, NNReal.coe_div, Real.coe_toNNReal _ hs.le]
      have hle : ∀ k μ, c * E.weighted_step_function v τ k μ ≤ 1 := by
        intro k μ
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, h_basis_ext, NNReal.coe_one, div_mul_eq_mul_div,
          div_le_one hs]
        by_cases hμ : ∃ j < E.alg_closure_zmod_p_unitary_approximation_setup, μ ∈ E.union_of_sets_for_block j
        · obtain ⟨j, hj, log_height_bound_2⟩ := hμ
          rw [main_structure_spectral_character_approximation.eigenvalue_support_properties.v_on_eigenvalue_support E v hj log_height_bound_2]
          exact hAv τ j k
        · push_neg at hμ
          rw [main_structure_spectral_character_approximation.eigenvalue_support_properties.v_off_eigenvalue_support_zero E v hμ]
          simp [hs.le]
      have hg := scaled_sum_bound_prime_weight_entropy_bounds (n := m) (hon τ).2.1 (hon τ).1.1 c hle
      rw [h_basis_ext, div_pow] at hg
      have pfaffian_as_determinant_of_submatrix : (0 : ℝ) < s ^ 2 := by positivity
      have minpoly_nat_degree_ne_zero : (m : ℝ) * (E.g.K * E.g.η) ≤ m * Real.log E.Z :=
        mul_le_mul_of_nonneg_left k_eta_bound_2 (Nat.cast_nonneg _)
      have : (E.A : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve m (E.weighted_step_function v τ) (E.weighted_step_function v τ) ≤ s ^ 2 * (m * (E.g.K * E.g.η)) := by
        have := mul_le_mul_of_nonneg_left hg pfaffian_as_determinant_of_submatrix.le
        rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ pfaffian_as_determinant_of_submatrix.ne'] at this
        linarith
      linarith [mul_le_mul_of_nonneg_left minpoly_nat_degree_ne_zero pfaffian_as_determinant_of_submatrix.le]
    calc ∑ τ, (E.A : ℝ) ^ 2 * weighted_integral_sum_additive_combinatorics_sieve m (E.weighted_step_function v τ) (E.weighted_step_function v τ)
        ≤ ∑ alg_hom : L ≃ₐ[ℚ] L, s ^ 2 * (m * Real.log E.Z) := Finset.sum_le_sum fun τ _ => hτ τ
      _ = s ^ 2 * (Fintype.card (L ≃ₐ[ℚ] L) * m * Real.log E.Z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h_sum_bound_3 : (E.A : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ s ^ 2 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ := E.beta_T_bounds.1.1.1
    have beta_ne_zero : 0 ≤ E.g.β := E.g.beta_pos_x.le
    have hA : (E.A : ℝ) ≤ E.g.β * E.sc.T := by
      have : (E.A : ℝ) = max (E.g.β * E.Z) 0 := rfl
      rw [this]
      exact max_le (mul_le_mul_of_nonneg_left hZT beta_ne_zero) (by positivity)
    have cumulative_implication : E.sc.T ^ 4 ≤ E.sc.T ^ E.nat_matrix_to_real := pow_le_pow_right₀ analytic_approx hc
    have h_cd_positive : (0 : ℝ) < E.sc.T ^ E.nat_matrix_to_real := by positivity
    have coroot_commutes_with_other_e : E.sc.e * E.sc.T ^ 4 ≤ 1 := by
      calc E.sc.e * E.sc.T ^ 4 ≤ (E.sc.T ^ E.nat_matrix_to_real)⁻¹ * E.sc.T ^ E.nat_matrix_to_real :=
            mul_le_mul he cumulative_implication (by positivity) (inv_nonneg.mpr h_cd_positive.le)
        _ = 1 := inv_mul_cancel₀ h_cd_positive.ne'
    have he0 : 0 ≤ E.sc.e := E.sc.chain_edge_lengths_positive.le
    calc (E.A : ℝ) ^ 2 * (E.sc.e * E.sc.T ^ 2) ≤ (E.g.β * E.sc.T) ^ 2 * (E.sc.e * E.sc.T ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_poly_coeff_nonneg hA 2) (by positivity)
      _ = E.g.β ^ 2 * (E.sc.e * E.sc.T ^ 4) := by ring
      _ ≤ E.g.β ^ 2 * 1 := mul_le_mul_of_nonneg_left coroot_commutes_with_other_e (by positivity)
      _ ≤ s ^ 2 := by rw [mul_one]; exact pow_le_pow_left₀ beta_ne_zero h_graded_ring_cond 2
  rw [norm_smul_nnreal, mul_pow]
  have hA2 : (0 : ℝ) ≤ (E.A : ℝ) ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_left h_coeff_eq_5 hA2
  nlinarith [this, gram_det_result, h_sum_bound_3]

theorem norm_subadditive_norm_group_action_properties {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (x y : X) :
    norm_from_origin (x ⊞₂ y) ≤ norm_from_origin x + norm_from_origin y := by
  have h := norm_sq_expansion x y
  have hi := (abs_le.mp (inner_le_norm_mul_norm_normed_cone_structure_3 x y)).2
  nlinarith [norm_nonneg_normed_cone_structure_3 (x ⊞₂ y), norm_nonneg_normed_cone_structure_3 x, norm_nonneg_normed_cone_structure_3 y]

end spectral_character_approximation.prime_weight_entropy_bounds

end
