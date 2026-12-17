module
public import Proofs.spectrum_height_data
public import Proofs.place_sum_finite_fibers
public import Proofs.finite_place_height_bound_3

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} {ψ φ : Type}

namespace global_covering_structure.canonical_table_structure

variable {C : global_covering_structure la X e} {c : extended_structure_with_pivot s ψ φ} {f : fiber_index_type s.σ.g → X.K} {lam : fiber_index_type s.σ.g → ℝ}
  {B Q : ℝ} {hT : combined_properties_bundle_structure} (F : C.extended_spectrum_data c lam B) {t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ X.F} (h : C.canonical_table_structure c f F.U F.q t)
  (hc : ∀ i, c.lines i = lift_index_set_to_sum (c.pivot_target_set i))
  (hf : ∀ k : valuation_subring_structure s.σ.g, reduced_basis_structure (X.core_K_indexed k.1) ((C.build_covering_data hT).closure_system_sublattice (X.core_K_indexed k.1) k.1)
    ((C.build_covering_data hT).norm s.local_height_error_bound k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
include h

private theorem le_upper_union_K {w : AbsoluteValue X.F ℝ} {g : φ} {u : X.F}
    (hu : t.small c g = u) (hs : bounded_difference_condition w u C.a (c.raise g) (c.lower g)) (i j : Fin s.β.r) :
    w (t.part g i j) ≤ 1 ∧ w (t.coeff_map_3 g i j) ≤ 1 := by
  rw [h.table_eq_small_div_part, h.fiber_count_function_evaluation, hu]
  by_cases hij : i = j
  · subst hij
    simp [scaled_power_quotient]
  · exact hs i j hij

include hc hf in
theorem finite_place_bounded_by_one_absolute_value_bounds_4 (l : HeightOneSpectrum (𝓞 X.F)) :
    ∀ z ∈ t.curry_at_pair c (F.spectrum_decomp l), FinitePlace.mk l z ≤ 1 := by
  by_cases hl : l ∈ X.S
  swap
  · obtain ⟨p, hp, h_lift_preserves_pair⟩ := F.good l hl
    rw [hp]
    exact h.pair p l hl h_lift_preserves_pair
  obtain ⟨g, hg, hε, hq, hsplit⟩ := F.option_condition l hl
  rw [hg]
  have h_j_bound_2 : t.small c g = (F.U : X.F) := by simp [full_data_linear_recurrence_and_polynomial_bounds.small, hε, h.U_eq]
  have hpc := fun i j => le_upper_union_K F h (w := (FinitePlace.mk l).1) h_j_bound_2 hsplit i j
  intro z hz
  simp only [full_data_linear_recurrence_and_polynomial_bounds.curry_at_pair, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range] at hz
  rcases hz with rfl | (((hz | ⟨q', hq', rfl⟩) | ⟨nat_log_eval, rfl⟩) | ⟨nat_log_eval, rfl⟩)
  · rw [h_j_bound_2, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    exact HeightOneSpectrum.adicAbv_natCast_le_one (K := X.F) (v := l) _
  · simp only [table_data.curry_at_pair, Set.mem_insert_iff, Set.mem_iUnion] at hz
    rcases hz with rfl | ⟨η, hη, hz⟩
    · rw [hε, pow_zero, map_one]
    · have h_eta_in_index : η ∈ lift_index_set_to_sum (C.height_one_index_set l) := by rw [← hq, ← hc]; exact hη
      refine (h.canonical g η).entry_le_one (fun j => ?_) z hz
      rcases j with i | (_ | _)
      · have hmem : C.scalar_family_evaluation f η (.inl i) ∈ (C.build_frame η).padic_integral_closure l := by
          have hb := frame_indexing_data.mem_spectrum_iff_forall_levels.1 ((hf i.1).mem  i.2) l
          exact hb.2 η (by simp only [global_covering_structure.build_covering_data, hl, ↓reduceIte]; exact h_eta_in_index)
        simp only [extended_structure_with_pivot.loc_scale, hε, mul_zero, pow_zero]
        split_ifs <;> rw [one_smul] <;> exact hmem
      · simp only [extended_structure_with_pivot.loc_scale, zero_smul]
        exact zero_mem _
      · simp only [extended_structure_with_pivot.loc_scale, one_smul, global_covering_structure.scalar_family_evaluation]
        exact C.in_perturbed_var_map_bounds h_eta_in_index
  · have hq'' : q' ∈ C.height_one_index_set l := hq ▸ hq'
    rw [h.proj_to_spec_satisfies_scheme_covering.b_eq_at_q hq''.1]
    exact hq''.2
  · exact (hpc _ _).1
  · exact (hpc _ _).2

include hc hf in
theorem infinite_place_bounded (v : InfinitePlace X.F) :
    ∀ z ∈ t.curry_at_pair c (.inr (F.phi_map v)), v z ≤ s.height_bound_expression_linear_recurrence_and_polynomial_bounds := by
  obtain ⟨hε, hq, hsplit⟩ := F.infinite v
  set g := F.phi_map v
  have h_j_bound_2 : t.small c g = (F.U : X.F)⁻¹ := by simp [full_data_linear_recurrence_and_polynomial_bounds.small, hε, h.base_inverse]
  have hpc := fun i j => le_upper_union_K F h (w := v.1) h_j_bound_2 hsplit i j
  have zero_character_bounded_denominator : (0 : ℝ) < F.q := by have := F.prime_pow_ge_two; positivity
  have h_val_pos : v (F.q : X.F) = F.q := InfinitePlace.map_natCast v F.q
  have hvU : v (F.U : X.F) = F.U := InfinitePlace.map_natCast v F.U
  have hr : (0 : ℝ) ≤ s.β.r + 2 := by positivity
  have hM : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith)
  have h_nonneg_7 : (0 : ℝ) ≤ lagrange_coeff_norm_sum s.local_height_error_bound * 2 ^ (s.σ.degree_param_map_ring_hom_group * s.β.d) *
      (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.degree_param_map_ring_hom_group * s.β.d + Fintype.card (extended_fiber_index s.σ.g) * s.degree_bound_extended_vertex_fiber_types) :=
    mul_nonneg (mul_nonneg (zero_le_one.trans (lagrange_coeff_norm_sum_ge_one _)) (by positivity)) (by positivity)
  have h1 : (1 : ℝ) ≤ s.height_bound_expression_linear_recurrence_and_polynomial_bounds := by
    unfold graph_data_with_weight_condition.height_bound_expression_linear_recurrence_and_polynomial_bounds
    linarith
  have norm_inv_two_real_le_one : (s.β.r : ℝ) + 2 ≤ s.height_bound_expression_linear_recurrence_and_polynomial_bounds := by
    unfold graph_data_with_weight_condition.height_bound_expression_linear_recurrence_and_polynomial_bounds
    linarith
  intro z hz
  simp only [full_data_linear_recurrence_and_polynomial_bounds.curry_at_pair, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range] at hz
  rcases hz with rfl | (((hz | ⟨q', hq', rfl⟩) | ⟨nat_log_eval, rfl⟩) | ⟨nat_log_eval, rfl⟩)
  · rw [h_j_bound_2, map_inv₀, hvU]
    exact (inv_le_one_of_one_le₀ (by exact_mod_cast (by have := F.U_ge_two; omega : 1 ≤ F.U))).trans h1
  · simp only [table_data.curry_at_pair, Set.mem_insert_iff, Set.mem_iUnion] at hz
    rcases hz with rfl | ⟨η, hη, hz⟩
    · rw [hε, pow_one, h.inv_computable, map_inv₀, h_val_pos]
      exact (inv_le_one_of_one_le₀ (by exact_mod_cast (by have := F.prime_pow_ge_two; omega : 1 ≤ F.q))).trans h1
    · have h_lift_root : η ∈ lift_index_set_to_sum (C.infinite_place_index_set v) := by rw [← hq, ← hc]; exact hη
      have h_theta_bound_9 : η ∈ (C.build_covering_data hT).place_to_set v := h_lift_root
      have mem_core_k : ∀ i, f i ∈ X.core_K_indexed i.1.1 := fun i => frame_indexing_data.mem_spectrum_implies_mem_E ((hf i.1).mem i.2)
      have hcard : 1 ≤ Fintype.card (extended_fiber_index s.σ.g) := Fintype.card_pos_iff.2 ⟨.inr true⟩
      refine ((h.canonical g η).infinite_place_bound_from_frame (B := s.local_height_error_bound) (D := (8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r)
        (n := s.σ.degree_param_map_ring_hom_group * s.β.d) (fun j => (C.combined_filtration_bound mem_core_k η j).smul _) (C.le_sigma_times_beta_d η) ?_
        le_rfl hM (fun j => ?_) z hz).trans (le_add_of_nonneg_right hr)
      · unfold graph_data_with_weight_condition.local_height_error_bound
        exact Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hcard))
      · rw [Frame.frame_sup_norm_scalar]
        rcases j with i | (_ | _)
        · have hn : (C.build_frame η).matrix_max_abs_entry v s.local_height_error_bound ((C.build_frame η).triv i.1.1 (f i)) ≤ lam i :=
            (frame_indexing_data.frame_triv_valuation_le_norm h_theta_bound_9 _).trans ((hf i.1).norm_le v i.2)
          have quadratic_form_real_part_nonnegativity := Frame.frame_sup_norm_nonneg (η := C.build_frame η) (v := v) (B := s.local_height_error_bound)
            ((C.build_frame η).triv i.1.1 (f i))
          simp only [extended_structure_with_pivot.loc_scale, hε, mul_one, global_covering_structure.scalar_family_evaluation]
          split_ifs with hi
          · subst hi
            rw [map_pow, h_val_pos]
            calc _ ≤ Real.exp B * Real.exp (-B) :=
                  mul_le_mul F.pow_le (hn.trans F.h_lambda_bound_3) quadratic_form_real_part_nonnegativity (Real.exp_pos _).le
              _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
              _ ≤ _ := hM
          · rw [map_pow, map_inv₀, h_val_pos]
            calc _ ≤ ((F.q : ℝ)⁻¹) ^ c.A * (F.q : ℝ) ^ c.A :=
                  mul_le_mul_of_nonneg_left (hn.trans (F.lam_bound_exp i)) (by positivity)
              _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ zero_character_bounded_denominator.ne', one_pow]
              _ ≤ _ := hM
        · simp only [extended_structure_with_pivot.loc_scale, map_zero, zero_mul]
          exact zero_le_one.trans hM
        · simp only [extended_structure_with_pivot.loc_scale, map_one, one_mul, global_covering_structure.scalar_family_evaluation]
          exact C.bound_beta_r_plus_two h_lift_root _
  · have hq'' : q' ∈ C.infinite_place_index_set v := hq ▸ hq'
    rw [h.proj_to_spec_satisfies_scheme_covering.b_eq_at_q hq''.1]
    refine hq''.2.trans (le_trans ?_ norm_inv_two_real_le_one)
    simp
  · exact (hpc _ _).1.trans h1
  · exact (hpc _ _).2.trans h1

theorem regulator_log_identity : logarithmic_height_sum_diophantine_approximation_framework_2 (t.summand_weight c) (fun v => .inr (F.phi_map v))
    (fun w => F.spectrum_decomp w.maximalIdeal) = d * (Real.log F.q - 2 * Real.log F.U) := by
  have hU : 0 < F.U := by have := F.U_ge_two; omega
  have hq : (0 : ℝ) < F.q := by have := F.prime_pow_ge_two; positivity
  have hfin : ∀ w : FinitePlace X.F, t.summand_weight c (F.spectrum_decomp w.maximalIdeal) = (F.U : X.F)⁻¹ := by
    intro w
    by_cases hl : w.maximalIdeal ∈ X.S
    · obtain ⟨g, hg, hε, -⟩ := F.option_condition _ hl
      rw [hg]
      simp [full_data_linear_recurrence_and_polynomial_bounds.summand_weight, full_data_linear_recurrence_and_polynomial_bounds.complement_value, hε, h.base_inverse]
    · obtain ⟨p, hp, -⟩ := F.good _ hl
      rw [hp]
      simp [full_data_linear_recurrence_and_polynomial_bounds.summand_weight, h.base_inverse]
  have hinf : ∀ v : InfinitePlace X.F, t.summand_weight c (.inr (F.phi_map v)) = (((F.U : ℚ) / F.q : ℚ) : X.F) := by
    intro v
    simp [full_data_linear_recurrence_and_polynomial_bounds.summand_weight, full_data_linear_recurrence_and_polynomial_bounds.complement_value, (F.infinite v).1, h.U_eq, h.inv_computable, div_eq_mul_inv]
  have hq' : 0 < F.q := by have := F.prime_pow_ge_two; omega
  rw [place_sum_log_formula hU (div_pos (by exact_mod_cast hU) (by exact_mod_cast hq')) hfin hinf, X.finrank_eq]
  push_cast
  rw [Real.log_div (by positivity) hq.ne']
  ring

end global_covering_structure.canonical_table_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
