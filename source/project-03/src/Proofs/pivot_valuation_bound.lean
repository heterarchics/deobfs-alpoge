module
public import Proofs.line_configuration_matrix
public import Proofs.reduction_data_valuation
public import Proofs.matrix_valuation_invertibility

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} (C : global_covering_structure la X e) {f : fiber_index_type s.σ.g → X.K}

theorem exists_pivot_in_S (hT : combined_properties_bundle_structure) {Q : ℝ} {lam : fiber_index_type s.σ.g → ℝ}
    (hf : ∀ k : valuation_subring_structure s.σ.g, reduced_basis_structure (X.core_K_indexed k.1) ((C.build_covering_data hT).closure_system_sublattice (X.core_K_indexed k.1) k.1)
      ((C.build_covering_data hT).norm s.local_height_error_bound k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hN : ∀ u ∈ (C.build_covering_data hT).closure_system_sublattice (X.core_K_indexed 4) 4, ∃ c : Fin (fiber_dim_formula s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∈ X.S) {r : X.F} (hr0 : r ≠ 0) (hr : l.valuation X.F r < 1) :
    ∃ t : configuration_data s, ∀ (A : ℕ) (inverse_tendsto_to_one : fiber_index_type s.σ.g → X.F) (computable_inv_computable_function_closure_2 : X.F) pivot,
      C.finite_place_condition f t (t.loc_scale A inverse_tendsto_to_one computable_inv_computable_function_closure_2) ((s.σ.degree_param_map_ring_hom_group * s.β.d).factorial * (N₀ : X.F) ^ (s.σ.degree_param_map_ring_hom_group * s.β.d) *
        r ^ (s.σ.degree_param_map_ring_hom_group * s.β.d - 1)) pivot l := by
  classical
  have h_f_in_ring : ∀ i, f i ∈ X.core_K_indexed i.1.1 := fun i => frame_indexing_data.mem_spectrum_implies_mem_E ((hf i.1).mem i.2)
  have hat : (C.build_covering_data hT).spectrum_to_set l = lift_index_set_to_sum (C.height_one_index_set l) := by
    simp [global_covering_structure.build_covering_data, hl]
  have hb := hf (valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le)
  obtain ⟨c, γ, i, M, hc, hM, boolean_component_weight⟩ := frame_indexing_data.matrix_invertibility_with_valuation_bound (C.filtration_bound hT 4) hb.linearIndependent
    hb.span_eq hb.mem hN₀ hN hr0 hr
  obtain ⟨t, hinf, cone_satisfaction_2, kernel_witness, has_deriv_at_smul_single, hidx, ineq_bound⟩ := configuration_data.exists_line_configuration_with_exponent_identity (s := s) false false
    (L := lift_index_set_to_sum (C.height_one_index_set l)) (c := c) (fun e => hat ▸ (hc e).1) (γ := γ) (fun e => (hc e).2.1)
    (i := i) fun e => (hc e).2.2.trans s.parameter_size_inequalities.1
  refine ⟨t, fun A inverse_tendsto_to_one computable_inv_computable_function_closure_2 pivot => ?_⟩
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ a, t.loc_scale A inverse_tendsto_to_one computable_inv_computable_function_closure_2 (s.pivot_as_sum_inl a) = 1 := fun a => by simp [configuration_data.loc_scale, hinf]
  refine ⟨hinf, fun η hη c' => ?_, ?_⟩
  · rw [kernel_witness] at hη
    rcases c' with i' | _ | _
    · simp only [configuration_data.loc_scale, hinf, Bool.false_eq_true, ↓reduceIte, one_smul]
      exact (frame_indexing_data.mem_spectrum_iff_forall_levels.1 ((hf i'.1).mem i'.2) l).2 η (hat ▸ hη)
    · simp only [configuration_data.loc_scale, cone_satisfaction_2, Bool.false_eq_true, ↓reduceIte, zero_smul]
      exact zero_mem _
    · simp only [configuration_data.loc_scale, one_smul]
      exact C.in_perturbed_var_map_bounds hη
  obtain ⟨N, hN1, hNM⟩ := C.matrix_invertibility_from_coefficient_identity h_f_in_ring t (sc := t.loc_scale A inverse_tendsto_to_one computable_inv_computable_function_closure_2) (fun a => by rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; exact one_ne_zero) (M := M) (by
    have h_matrix_def : (Matrix.of fun e a => ((C.build_frame (t.line e)).trace_polynomial
        ((C.build_frame (t.line e)).triv 4 (f ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩) *
          ∏ c, (t.loc_scale A inverse_tendsto_to_one computable_inv_computable_function_closure_2 c • C.scalar_family_evaluation f (t.line e) c) ^ (t.poly_implies_tower_bound e c : ℕ))).coeff (t.index e)) =
        Matrix.of fun e a => ((C.build_covering_data hT).frame (c e)).frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds 4 (fun a => f ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩)
          (γ e) (i e) (f ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩) := by
      ext e a
      simp only [Matrix.of_apply]
      rw [ineq_bound X.K (fun c => t.loc_scale A inverse_tendsto_to_one computable_inv_computable_function_closure_2 c • C.scalar_family_evaluation f (t.line e) c) e]
      simp only [eval2_homogeneous_scaling_compatible_embedding_lifting, one_smul, hidx, has_deriv_at_smul_single, Frame.frame_coefficient_extraction_linear_recurrence_and_polynomial_bounds]
      rfl
    rw [h_matrix_def]
    exact hM)
  refine ⟨N, hN1, fun j => ?_⟩
  have h := hNM pivot j
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting, one_mul] at h
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting, mul_one, h]
  exact boolean_component_weight pivot j

private theorem valuation_of_nat_coe_le_one (l : HeightOneSpectrum (𝓞 X.F)) (n : ℕ) : l.valuation X.F (n : X.F) ≤ 1 := by
  simpa using l.valuation_le_one (n : 𝓞 X.F)

private theorem finite_place_condition.le_mul_left_mono {t : configuration_data s} {sc : extended_fiber_index s.σ.g → X.F} {z w : X.F}
    {pivot : Fin (fiber_dim_formula s.σ.g 4)} {l : HeightOneSpectrum (𝓞 X.F)} (h : C.finite_place_condition f t sc z pivot l)
    (hw : l.valuation X.F w ≤ 1) : C.finite_place_condition f t sc (w * z) pivot l := by
  obtain ⟨N, hN, boolean_component_weight⟩ := h.inverse
  exact ⟨h.finite, h.mem, N, hN, fun j => by
    rw [mul_assoc w z, mul_assoc w, map_mul]
    exact mul_le_one' hw (boolean_component_weight j)⟩

private theorem exists_pivot_not_in_S {J : ℝ} (he : X.generating_condition_with_local J e) (hT : combined_properties_bundle_structure) {Q : ℝ}
    {lam : fiber_index_type s.σ.g → ℝ}
    (hf : ∀ k : valuation_subring_structure s.σ.g, reduced_basis_structure (X.core_K_indexed k.1) ((C.build_covering_data hT).closure_system_sublattice (X.core_K_indexed k.1) k.1)
      ((C.build_covering_data hT).norm s.local_height_error_bound k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ} (hN₀ : N₀ ≠ 0)
    (hN : ∀ u ∈ (C.build_covering_data hT).closure_system_sublattice (X.core_K_indexed 4) 4, ∃ c : Fin (fiber_dim_formula s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) :
    ∃ t : configuration_data s, ∀ (A : ℕ) (inverse_tendsto_to_one : fiber_index_type s.σ.g → X.F) (computable_inv_computable_function_closure_2 : X.F) pivot,
      C.finite_place_condition f t (t.loc_scale A inverse_tendsto_to_one computable_inv_computable_function_closure_2) (N₀ : X.F) pivot l := by
  classical
  set c₀ : s.extended_vertex_type := .inl (C.pair l).1 with hc₀
  have hat : (C.build_covering_data hT).spectrum_to_set l = {c₀} := by simp [global_covering_structure.build_covering_data, hl, c₀]
  have hW := C.valuation_membership_property_perturbed_var_map_bounds he hl
  have hb := hf (valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le)
  obtain ⟨j, i, M, hji, hM, boolean_component_weight⟩ := frame_indexing_data.matrix_invertibility_via_polynomial (C.filtration_bound hT 4) hb.linearIndependent
    hb.span_eq hb.mem hN₀ hN hat hW (C.one_perturbed_var_map_bounds_3 c₀)
  obtain ⟨t, hinf, cone_satisfaction_2, kernel_witness, has_deriv_at_smul_single, hidx, ineq_bound⟩ := configuration_data.nonzero_fibonacci_coefficient (s := s) false true
    (L := {c₀}) (c := fun _ => c₀) (fun _ => rfl) (γ := j) (fun e => (hji e).1.trans_le (C.le_sigma_times_beta_d c₀))
    (i := i) fun e => (hji e).2.trans s.parameter_size_inequalities.2.1
  refine ⟨t, fun A inverse_tendsto_to_one computable_inv_computable_function_closure_2 pivot => ?_⟩
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ c, t.loc_scale A inverse_tendsto_to_one computable_inv_computable_function_closure_2 c = 1 := by
    rintro (c | _ | _) <;> simp [configuration_data.loc_scale, hinf, cone_satisfaction_2]
  have h_f_in_ring : ∀ i, f i ∈ X.core_K_indexed i.1.1 := fun i => frame_indexing_data.mem_spectrum_implies_mem_E ((hf i.1).mem i.2)
  refine ⟨hinf, fun η hη c' => ?_, ?_⟩
  · rw [kernel_witness, Set.mem_singleton_iff] at hη
    subst hη
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, one_smul]
    rcases c' with i' | _ | _
    · exact (frame_indexing_data.mem_spectrum_iff_forall_levels.1 ((hf i'.1).mem i'.2) l).2 _ (by rw [hat]; rfl)
    · exact hW.relation_implies_membership_dup
    · exact C.coefficient_membership_in_set he hl (l := l)
  obtain ⟨N, hN1, hNM⟩ := C.matrix_invertibility_from_coefficient_identity h_f_in_ring t (sc := t.loc_scale A inverse_tendsto_to_one computable_inv_computable_function_closure_2)
    (fun a => by rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; exact one_ne_zero) (M := M) (by
    have h_matrix_def : (Matrix.of fun e a => ((C.build_frame (t.line e)).trace_polynomial
        ((C.build_frame (t.line e)).triv 4 (f ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩) *
          ∏ c, (t.loc_scale A inverse_tendsto_to_one computable_inv_computable_function_closure_2 c • C.scalar_family_evaluation f (t.line e) c) ^ (t.poly_implies_tower_bound e c : ℕ))).coeff (t.index e)) =
        Matrix.of fun e a => (((C.build_covering_data hT).frame c₀).trace_polynomial (((C.build_covering_data hT).frame c₀).triv 4
          (f ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩) * C.eval2_at_gamma (C.pair l).1 ^ j e)).coeff (i e) := by
      ext e a
      simp only [Matrix.of_apply]
      rw [ineq_bound X.K (fun c => t.loc_scale A inverse_tendsto_to_one computable_inv_computable_function_closure_2 c • C.scalar_family_evaluation f (t.line e) c) e]
      simp only [eval2_homogeneous_scaling_compatible_embedding_lifting, one_smul, hidx, has_deriv_at_smul_single]
      rfl
    rw [h_matrix_def]
    exact hM)
  refine ⟨N, hN1, fun j => ?_⟩
  have h := hNM pivot j
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting, one_mul] at h
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting, mul_one, h]
  exact boolean_component_weight pivot j

theorem exists_pivot_multiple_N0 {J : ℝ} (he : X.generating_condition_with_local J e) (hT : combined_properties_bundle_structure) {Q : ℝ} {lam : fiber_index_type s.σ.g → ℝ}
    (hf : ∀ k : valuation_subring_structure s.σ.g, reduced_basis_structure (X.core_K_indexed k.1) ((C.build_covering_data hT).closure_system_sublattice (X.core_K_indexed k.1) k.1)
      ((C.build_covering_data hT).norm s.local_height_error_bound k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {N₀ : ℕ}
    (hN : ∀ u ∈ (C.build_covering_data hT).closure_system_sublattice (X.core_K_indexed 4) 4, ∃ c : Fin (fiber_dim_formula s.σ.g 4) → 𝓞 X.F,
      (N₀ : X.F) • u = ∑ a, (c a : X.F) • f ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) (n : ℕ) :
    ∃ t : configuration_data s, ∀ (A : ℕ) (inverse_tendsto_to_one : fiber_index_type s.σ.g → X.F) (computable_inv_computable_function_closure_2 : X.F) pivot,
      C.finite_place_condition f t (t.loc_scale A inverse_tendsto_to_one computable_inv_computable_function_closure_2) ((n * N₀ : ℕ) : X.F) pivot l := by
  by_cases hN₀ : N₀ = 0
  · obtain ⟨N', nat_between_bounds, -, hN'⟩ := (hf (valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le)).index
    obtain ⟨t, ht⟩ := C.exists_pivot_not_in_S he hT hf nat_between_bounds.ne' hN' hl
    refine ⟨t, fun A inverse_tendsto_to_one computable_inv_computable_function_closure_2 pivot => ?_⟩
    convert (ht A inverse_tendsto_to_one computable_inv_computable_function_closure_2 pivot).le_mul_left_mono C (w := 0) (by simp) using 1
    simp [hN₀]
  · obtain ⟨t, ht⟩ := C.exists_pivot_not_in_S he hT hf hN₀ hN hl
    refine ⟨t, fun A inverse_tendsto_to_one computable_inv_computable_function_closure_2 pivot => ?_⟩
    convert (ht A inverse_tendsto_to_one computable_inv_computable_function_closure_2 pivot).le_mul_left_mono C (valuation_of_nat_coe_le_one l n) using 1
    push_cast
    rfl

private theorem product_sigma_d_ge_one (s : graph_data_with_weight_condition) : 1 ≤ s.σ.degree_param_map_ring_hom_group * s.β.d := by
  have h := s.σ.two_le
  have : 0 < s.σ.degree_param_map_ring_hom_group := by unfold hyperbolic_graph_data.degree_param_map_ring_hom_group; omega
  exact Nat.mul_pos this s.β.d_pos

private theorem log_prod_abs_norm_bound (X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d) :
    Real.log (∏ l ∈ X.S, Ideal.absNorm l.asIdeal : ℕ) ≤ d * X.size := by
  have kernel_nonzero : ∀ l ∈ X.S, (Ideal.absNorm l.asIdeal : ℝ) ≠ 0 := fun l _ => by
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot
  have h_hypothesis : 0 ≤ Real.log |(discr X.F : ℝ)| := by
    apply Real.log_nonneg
    have h : (1 : ℤ) ≤ |discr X.F| := Int.one_le_abs (discr_ne_zero X.F)
    exact_mod_cast h
  have hd : (0 : ℝ) < d := by
    rw [← X.finrank_eq]
    exact_mod_cast Module.finrank_pos
  rw [Nat.cast_prod, Real.log_prod kernel_nonzero]
  simp only [geometric_setup_linear_recurrence_and_polynomial_bounds.size, conductor_bound, X.finrank_eq]
  rw [mul_add, mul_add, mul_div_cancel₀ _ hd.ne']
  nlinarith

theorem exists_uniform_pivot_bound {J : ℝ} (he : X.generating_condition_with_local J e) (hT : combined_properties_bundle_structure) {Q : ℝ} {lam : fiber_index_type s.σ.g → ℝ}
    (hf : ∀ k : valuation_subring_structure s.σ.g, reduced_basis_structure (X.core_K_indexed k.1) ((C.build_covering_data hT).closure_system_sublattice (X.core_K_indexed k.1) k.1)
      ((C.build_covering_data hT).norm s.local_height_error_bound k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩) :
    ∃ U : ℕ, 0 < U ∧ Real.log U ≤ Real.log (s.σ.degree_param_map_ring_hom_group * s.β.d).factorial +
        (s.σ.degree_param_map_ring_hom_group * s.β.d : ℕ) * (Real.log Q + d * X.size) ∧
      ∀ l, ∃ t : configuration_data s, ∀ (A : ℕ) (inverse_tendsto_to_one : fiber_index_type s.σ.g → X.F) (computable_inv_computable_function_closure_2 : X.F) pivot,
        C.finite_place_condition f t (t.loc_scale A inverse_tendsto_to_one computable_inv_computable_function_closure_2) U pivot l := by
  classical
  have hb := hf (valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le)
  obtain ⟨N₀, hN₀, h_n0, hN⟩ := hb.index
  obtain ⟨m, hm⟩ : ∃ m, s.σ.degree_param_map_ring_hom_group * s.β.d = m + 1 := ⟨_, (Nat.sub_add_cancel (product_sigma_d_ge_one s)).symm⟩
  set r : ℕ := ∏ l ∈ X.S, Ideal.absNorm l.asIdeal with hr
  have hr0 : 0 < r := Finset.prod_pos fun l _ => Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr l.ne_bot)
  refine ⟨(s.σ.degree_param_map_ring_hom_group * s.β.d).factorial * N₀ ^ (s.σ.degree_param_map_ring_hom_group * s.β.d) * r ^ (s.σ.degree_param_map_ring_hom_group * s.β.d - 1),
    by positivity, ?_, fun l => ?_⟩
  · have log_bound_2 : Real.log N₀ ≤ Real.log Q := Real.log_le_log (by exact_mod_cast hN₀) h_n0
    have log_r_nonneg : 0 ≤ Real.log r := Real.log_natCast_nonneg r
    have h_log_neg : Real.log r ≤ d * X.size := log_prod_abs_norm_bound X
    rw [hm, Nat.add_sub_cancel]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    nlinarith
  by_cases hl : l ∈ X.S
  · have lead_neq_r : (r : 𝓞 X.F) ∈ l.asIdeal := by
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun l => Ideal.absNorm l.asIdeal) hl
      rw [hr, hk, Nat.cast_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
    have hrv : l.valuation X.F (r : X.F) < 1 := by
      simpa using (l.valuation_lt_one_iff_mem (r : 𝓞 X.F)).2 lead_neq_r
    obtain ⟨t, ht⟩ := C.exists_pivot_in_S hT hf hN₀.ne' hN hl (Nat.cast_ne_zero.2 hr0.ne') hrv
    refine ⟨t, fun A inverse_tendsto_to_one computable_inv_computable_function_closure_2 pivot => ?_⟩
    convert ht A inverse_tendsto_to_one computable_inv_computable_function_closure_2 pivot using 1
    push_cast
    rfl
  · obtain ⟨t, ht⟩ := C.exists_pivot_multiple_N0 he hT hf hN hl
      ((s.σ.degree_param_map_ring_hom_group * s.β.d).factorial * N₀ ^ m * r ^ m)
    refine ⟨t, fun A inverse_tendsto_to_one computable_inv_computable_function_closure_2 pivot => ?_⟩
    convert ht A inverse_tendsto_to_one computable_inv_computable_function_closure_2 pivot using 2
    rw [hm, Nat.add_sub_cancel, pow_succ]
    ring

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
