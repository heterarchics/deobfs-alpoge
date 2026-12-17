module
public import Proofs.line_configuration_matrix
public import Proofs.frame_norm_bound

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

def graph_data_with_weight_condition.exponential_growth_bound_linear_recurrence_and_polynomial_bounds (s : graph_data_with_weight_condition) (Q : ℝ) : ℝ :=
  Q * (((s.σ.degree_param_map_ring_hom_group * s.β.d : ℕ) : ℝ) ^ 2 * 2 ^ (s.σ.degree_param_map_ring_hom_group * s.β.d) *
    ((((s.σ.degree_param_map_ring_hom_group * s.β.d : ℕ) : ℝ) * ((4 * s.auxiliary_degree_sq_plus_r : ℕ) : ℝ) + 1) *
      (2 * ((fiber_dim_formula s.σ.g 4 : ℕ) + 1) * Q) ^ (s.σ.degree_param_map_ring_hom_group * s.β.d - 1)))

theorem graph_data_with_weight_condition.exp_bound_from_growth_bound (s : graph_data_with_weight_condition) (c : ℝ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ Q x : ℝ, 0 ≤ Q → 1 ≤ x → Q ≤ Real.exp (c * x) → s.exponential_growth_bound_linear_recurrence_and_polynomial_bounds Q ≤ Real.exp (c' * x) := by
  obtain ⟨n, hn⟩ : ∃ n, n = s.σ.degree_param_map_ring_hom_group * s.β.d := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (n : ℝ) ^ 2 * 2 ^ n * (((n : ℝ) * ((4 * s.auxiliary_degree_sq_plus_r : ℕ) : ℝ) + 1) *
      (2 * ((fiber_dim_formula s.σ.g 4 : ℕ) + 1)) ^ (n - 1)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K + |c| * ((n - 1 + 1 : ℕ) : ℝ), add_nonneg hK0 (mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)), fun Q x hQ hx hQx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hQ' : Q ≤ Real.exp (|c| * x) :=
    hQx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c) hx0))
  have heq : s.exponential_growth_bound_linear_recurrence_and_polynomial_bounds Q = K * Q ^ (n - 1 + 1) := by
    rw [graph_data_with_weight_condition.exponential_growth_bound_linear_recurrence_and_polynomial_bounds, ← hn, hK, mul_pow]
    ring
  have h1 : K ≤ Real.exp (K * x) :=
    (by linarith [Real.add_one_le_exp K] : K ≤ Real.exp K).trans (Real.exp_le_exp.2 (by nlinarith))
  have h2 : Q ^ (n - 1 + 1) ≤ Real.exp (|c| * ((n - 1 + 1 : ℕ) : ℝ) * x) := by
    calc Q ^ (n - 1 + 1) ≤ Real.exp (|c| * x) ^ (n - 1 + 1) := pow_le_pow_left₀ hQ hQ' _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  rw [heq]
  calc K * Q ^ (n - 1 + 1) ≤ Real.exp (K * x) * Real.exp (|c| * ((n - 1 + 1 : ℕ) : ℝ) * x) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp ((K + |c| * ((n - 1 + 1 : ℕ) : ℝ)) * x) := by rw [← Real.exp_add]; ring_nf

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} (C : global_covering_structure la X e) {f : fiber_index_type s.σ.g → X.K}

theorem existence_of_element_with_bounded_valuation (hT : combined_properties_bundle_structure) {Q : ℝ} {lam : fiber_index_type s.σ.g → ℝ}
    (hf : ∀ k : valuation_subring_structure s.σ.g, reduced_basis_structure (X.core_K_indexed k.1) ((C.build_covering_data hT).closure_system_sublattice (X.core_K_indexed k.1) k.1)
      ((C.build_covering_data hT).norm s.local_height_error_bound k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {v : InfinitePlace X.F} {t : fiber_index_type s.σ.g → X.F} (height_of_finite_family_nonneg : ∀ i, t i ≠ 0) (ht : ∀ i, lam i ≤ v (t i))
    (ht' : ∀ i, v (t i) ≤ 2 * lam i) {A : ℕ} {computable_inv_computable_function_closure_2 : X.F} (hq : ∀ i, v (computable_inv_computable_function_closure_2 ^ A) * lam i ≤ 1) {z : X.F} {B : ℝ}
    {pivot : Fin (fiber_dim_formula s.σ.g 4)} (hpos : 0 < lam ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩)
    (hB : v z * s.exponential_growth_bound_linear_recurrence_and_polynomial_bounds Q ≤ B * lam ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩) :
    ∃ T : configuration_data s, C.infinite_place_condition f T (T.loc_scale A (fun i => (t i)⁻¹) computable_inv_computable_function_closure_2) z pivot v B := by
  classical
  have h_f_in_ring : ∀ i, f i ∈ X.core_K_indexed i.1.1 := fun i => by
    rw [← (hf i.1).span_eq]
    exact Submodule.subset_span ⟨i.2, rfl⟩
  obtain ⟨c, γ, i, M, hc, hM, hMb⟩ := frame_indexing_data.matrix_inversion_bound (C.filtration_bound hT 4)
    (hf (valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le)) (v := v) (t := fun a => t ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩)
    (fun a => height_of_finite_family_nonneg _) (fun a => ht' _)
  obtain ⟨T, hTi, h_threshold_le_t, h_tl_upper_bound, h_continuous_4, h_exponent_identity, h_one_le_t_pow⟩ := configuration_data.exists_line_configuration_with_exponent_identity (s := s) true false
    (L := lift_index_set_to_sum (C.infinite_place_index_set v)) (c := c) (fun l => (hc l).1) (fun l => (hc l).2.1)
    (i := i) (fun l => (hc l).2.2.trans s.parameter_size_inequalities.1)
  refine ⟨T, ⟨hTi, fun η hη c' => ?_, ?_⟩⟩
  · rw [h_tl_upper_bound] at hη
    have hr : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(Nat.cast_nonneg s.β.r : (0 : ℝ) ≤ s.β.r)])
    rcases c' with j | b
    · have eval2_homogeneous_scaling_compatible_embedding_lifting : v (T.loc_scale A (fun i => (t i)⁻¹) computable_inv_computable_function_closure_2 (.inl j)) * lam j ≤ 1 := by
        simp only [configuration_data.loc_scale, hTi, ite_true]
        split_ifs
        · rw [map_inv₀, inv_mul_le_iff₀ (v.pos_iff.2 (height_of_finite_family_nonneg j)), mul_one]
          exact ht j
        · exact hq j
      have hnorm : (C.build_frame η).matrix_max_abs_entry v s.local_height_error_bound (C.scalar_family_evaluation f η (.inl j)) ≤ lam j :=
        ((C.build_covering_data hT).frame_triv_valuation_le_norm (k := j.1.1) hη (f j)).trans ((hf j.1).norm_le v j.2)
      rw [Frame.frame_sup_norm_scalar]
      calc _ ≤ v (T.loc_scale A (fun i => (t i)⁻¹) computable_inv_computable_function_closure_2 (.inl j)) * lam j :=
            mul_le_mul_of_nonneg_left hnorm (AbsoluteValue.nonneg _ _)
        _ ≤ 1 := eval2_homogeneous_scaling_compatible_embedding_lifting
        _ ≤ _ := hr
    cases b
    · have h0 : T.loc_scale A (fun i => (t i)⁻¹) computable_inv_computable_function_closure_2 (.inr false) = 0 := by simp [configuration_data.loc_scale, h_threshold_le_t]
      rw [h0, Frame.frame_sup_norm_scalar, map_zero, zero_mul]
      positivity
    · simp only [configuration_data.loc_scale, one_smul]
      exact C.bound_beta_r_plus_two hη _
  · have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ a, T.loc_scale A (fun i => (t i)⁻¹) computable_inv_computable_function_closure_2 (s.pivot_as_sum_inl a) =
        (t ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩)⁻¹ := fun a => by
      simp [configuration_data.loc_scale, hTi, valuation_subring_structure.step_5a17_reduction]
    have h_matrix_def : (Matrix.of fun l a => ((C.build_frame (T.line l)).trace_polynomial
        ((C.build_frame (T.line l)).triv 4 (f ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩) *
          ∏ c', (T.loc_scale A (fun i => (t i)⁻¹) computable_inv_computable_function_closure_2 c' • C.scalar_family_evaluation f (T.line l) c') ^ (T.poly_implies_tower_bound l c' : ℕ))).coeff
            (T.index l)) =
        Matrix.of fun l a => (C.build_frame (c l)).frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds 4
          (fun a => (t ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩)⁻¹ • f ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩) (γ l) (i l)
          (f ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩) := by
      ext l a
      simp only [Matrix.of_apply]
      rw [h_one_le_t_pow X.K (fun c' => T.loc_scale A (fun i => (t i)⁻¹) computable_inv_computable_function_closure_2 c' • C.scalar_family_evaluation f (T.line l) c') l, h_exponent_identity l, h_continuous_4]
      simp only [eval2_homogeneous_scaling_compatible_embedding_lifting, Frame.frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds, global_covering_structure.scalar_family_evaluation, map_smul]
      rfl
    obtain ⟨N, hN, hNM⟩ := C.matrix_invertibility_from_coefficient_identity h_f_in_ring T
      (fun a => by rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; exact inv_ne_zero (height_of_finite_family_nonneg _)) (h_matrix_def ▸ hM)
    refine ⟨N, hN, fun j => ?_⟩
    rw [mul_assoc, hNM, map_mul]
    have hd : v (M pivot j) * lam ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩ ≤ s.exponential_growth_bound_linear_recurrence_and_polynomial_bounds Q := hMb pivot j
    refine le_of_mul_le_mul_right ?_ hpos
    calc v z * v (M pivot j) * lam ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩
        = v z * (v (M pivot j) * lam ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, pivot⟩) := mul_assoc _ _ _
      _ ≤ v z * s.exponential_growth_bound_linear_recurrence_and_polynomial_bounds Q := mul_le_mul_of_nonneg_left hd (apply_nonneg v z)
      _ ≤ _ := hB

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
