import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma psh_scalar_multiple (hM : covering_algebraic_closure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {B : X → ℝ}
    (hB : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) (k : ℕ) : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds ((k : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, hz, -, bound_add_diophantine_approximation_bounds_7, -⟩ := hM n X U hU
  induction k with
  | zero => simpa using hz
  | succ k ih => rw [Nat.cast_succ, add_smul, one_smul]; exact bound_add_diophantine_approximation_bounds_7 _ _ ih hB

private lemma quasi_psh_sum (hM : covering_algebraic_closure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {φ ψ : X → ℝ}
    (hφ : U.is_difference_of_basis_elements φ) (hψ : U.is_difference_of_basis_elements ψ) : U.is_difference_of_basis_elements (φ + ψ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  obtain ⟨-, -, -, -, -, -, -, bound_add_diophantine_approximation_bounds_7, -⟩ := hM n X U hU
  exact ⟨B + C, B' + C', bound_add_diophantine_approximation_bounds_7 _ _ hB hC, bound_add_diophantine_approximation_bounds_7 _ _ hB' hC', by abel⟩

private lemma bounded_closed_under_nat_scalar_mult_v2 (hM : covering_algebraic_closure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {φ : X → ℝ}
    (hφ : U.is_difference_of_basis_elements φ) (k : ℕ) : U.is_difference_of_basis_elements ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact ⟨(k : ℝ) • B, (k : ℝ) • B', psh_scalar_multiple hM hU hB k, psh_scalar_multiple hM hU hB' k,
    smul_sub _ _ _⟩

private lemma bounded_closed_under_int_scalar_mult (hM : covering_algebraic_closure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {φ : X → ℝ}
    (hφ : U.is_difference_of_basis_elements φ) (k : ℤ) : U.is_difference_of_basis_elements ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact ⟨(j : ℝ) • B, (j : ℝ) • B', psh_scalar_multiple hM hU hB j, psh_scalar_multiple hM hU hB' j,
      by push_cast; rw [smul_sub]⟩
  · exact ⟨(j : ℝ) • B', (j : ℝ) • B, psh_scalar_multiple hM hU hB' j, psh_scalar_multiple hM hU hB j,
      by push_cast; rw [neg_smul, smul_sub, neg_sub]⟩

private lemma implies_valuation_dimension_and_covering_bounds {U : structure_with_polynomial_data X n} {φ : X → ℝ} (hφ : U.is_difference_of_basis_elements φ) : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma preservation_of_property_under_transform_valuation_dimension_and_covering_bounds (hM : covering_algebraic_closure_properties) {d : ℕ} {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {y : X → lifting_data_valuation_ring_axioms d}
    {κ : X → ℝ} (hψ : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds (eval_at_gen_hom y)) (hκ : U.is_difference_of_basis_elements κ) (v : ℤ × ℤ × ℤ) : U.is_difference_of_basis_elements (U.bounded_hull y κ v) := by
  obtain ⟨-, -, -, -, -, hz, hα, -, -⟩ := hM n X U hU
  have hα' : U.is_difference_of_basis_elements U.α := ⟨U.α, 0, hα, hz, (sub_zero _).symm⟩
  have hψ' : U.is_difference_of_basis_elements (eval_at_gen_hom y) := ⟨eval_at_gen_hom y, 0, hψ, hz, (sub_zero _).symm⟩
  exact quasi_psh_sum hM hU (quasi_psh_sum hM hU (bounded_closed_under_int_scalar_mult hM hU hα' _)
    (bounded_closed_under_int_scalar_mult hM hU hψ' _)) (bounded_closed_under_int_scalar_mult hM hU hκ _)

end Weights

private lemma eval_scaled_by_integer {X : Type} {n d : ℕ} (U : structure_with_polynomial_data X n) (y : X → lifting_data_valuation_ring_axioms d) (κ : X → ℝ) (v : ℤ × ℤ × ℤ) (m : ℕ) :
    U.bounded_hull y κ ((m : ℤ) * v.1, (m : ℤ) * v.2.1, (m : ℤ) * v.2.2) = (m : ℝ) • U.bounded_hull y κ v := by
  simp only [structure_with_polynomial_data.bounded_hull, Int.cast_mul, Int.cast_natCast, mul_smul, smul_add]


private lemma fwdDiff_div_commutes (f : ℕ → ℤ) (c : ℝ) (n m : ℕ) :
    (fwdDiff 1)^[n] (fun k => (f k : ℝ) / c) m = (((fwdDiff 1)^[n] f m : ℤ) : ℝ) / c := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  ring

private lemma dim_subset_le {X : Type} {A B : Set (X → ℂ)} (hAB : A ⊆ B)
    [Module.Finite ℂ (Submodule.span ℂ B)] : dim A ≤ dim B :=
  Submodule.finrank_mono (Submodule.span_mono hAB)

theorem main_theorem_implication_instance : implies_core := by
  intro l haar_measure_def common dim_bound_pullback valuation_dim_implication mult_chart_invariance chord_slope_val_bound lowerBound base_setup_properties_2 deep main_theorem_assembly_valuation_transcendence_main n d M X _ U V y κ v
    hD h_remaining_14 η hη
  obtain ⟨term_cunpqh, hopen, h_trans_basis, ⟨b, hind⟩, hcan⟩ := hD
  obtain ⟨⟨J, hUV⟩, h, hh, height_bound_with_discriminant_height_and_lattice_definitions⟩ := h_remaining_14
  have hUs : U.valid_branch_chart := term_cunpqh.1
  obtain ⟨-, -, -, -, -, h_mem_nhds_3, weak_diff_bound, -, h_diff_conclusion⟩ := l.weakly_differentiable_of_norm_bounded (n + 1) X U hUs
  obtain ⟨hψ, -⟩ := base_setup_properties_2 (n + 1) d X U y hUs h_trans_basis
  have hκ : U.is_difference_of_basis_elements κ := by
    obtain ⟨c, hc⟩ := hcan.free
    exact ⟨κ + (c : ℝ) • U.α, (c : ℝ) • U.α, hc, psh_scalar_multiple l.weakly_differentiable_of_norm_bounded hUs weak_diff_bound c,
      (add_sub_cancel_right _ _).symm⟩
  have derivation_comb_zero : U.is_difference_of_basis_elements (U.bounded_hull y κ v) := preservation_of_property_under_transform_valuation_dimension_and_covering_bounds l.weakly_differentiable_of_norm_bounded hUs hψ hκ v
  obtain ⟨h_witness_change, component_weight, left_kernel_prop, h_last_component_25⟩ := l.change (n + 1) X U V J term_cunpqh hUV
  have hVs : V.valid_branch_chart := h_witness_change.1
  obtain ⟨-, -, -, -, -, -, h_weakly_differentiable, -, h_weak_diff_4⟩ := l.weakly_differentiable_of_norm_bounded (n + 1) X V hVs
  obtain ⟨T, I, -, h_cd_positive, mem_v, -⟩ := common (n + 1) X U V V J J term_cunpqh hUV hUV
  obtain ⟨-, -, good_limit_2, change_result⟩ := l.change (n + 1) X V T I h_witness_change mem_v
  set g := V.limit_valuation (root_element y)
  obtain ⟨X', _, π, e, m', he, hm', hcov, hlift, hroots, h_intro_hypothesis_2⟩ :=
    deep n d ⌈2 * |g| / η⌉₊ X (Fin (M + 1)) U y b (fun i => κ + ((i : ℕ) : ℝ) • U.bounded_hull y κ v) term_cunpqh hopen h_trans_basis
      hind (fun i => quasi_psh_sum l.weakly_differentiable_of_norm_bounded hUs hκ (bounded_closed_under_nat_scalar_mult_v2 l.weakly_differentiable_of_norm_bounded hUs derivation_comb_zero i)) η hη
  obtain ⟨h_roth_bound, -, -, -, h_cov_3⟩ := h_last_component_25 X' π e hcov
  obtain ⟨h_exists_witness, -, -, -, h_boundary_pullback⟩ := change_result X' π e h_roth_bound
  obtain ⟨hWs, w_integral_x, -⟩ := l.cover (n + 1) X X' V π e hVs h_roth_bound
  have coroot_commutes_with_other_e : (0 : ℝ) < e := by exact_mod_cast he
  refine ⟨fun m => (((dim ((V.pull π).submatrix_adjugate_row ((m : ℝ) • (V.pull π).α)) : ℤ) : ℝ) / e), ?_, ?_, ?_⟩
  · obtain ⟨kernel_nonzero, -, -, -, -, kernel_witness⟩ := l.line n
    obtain ⟨-, -, -, -, -, h_final_8, -, -, -⟩ := l.weakly_differentiable_of_norm_bounded (n + 1) X' (V.pull π) hWs
    have bound_result_2 := haar_measure_def.cond_implication_2 n X' (V.pull π) 0 hWs h_final_8
    have h_extra_22 := main_theorem_assembly_valuation_transcendence_main n d m' e X X' U V J y κ π term_cunpqh h_trans_basis hκ hcan.finite hUV hcov (by omega) hroots
    obtain ⟨L, complexification_tensor_lift, hL2, pade_approx_main⟩ := (bound_result_2.and ((kernel_witness X' (V.pull π) hWs).and h_extra_22)).exists
    obtain ⟨hCs, h_homomorphism_result, -⟩ := hL2
    obtain ⟨-, -, -, -, -, h_shifted_threshold, -, -, -⟩ := l.weakly_differentiable_of_norm_bounded 1 X' ((V.pull π).line_chart L) hCs
    have valuation_compat_4 : ((V.pull π).line_chart L).frame_degree 0 = 0 := by
      have := ((l.degree X' _ hCs).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
      simpa using this
    have h_ratio_bound_6 : 2 * g / m' ≤ η := by
      have h_m_ne_zero : (0 : ℝ) < m' := by exact_mod_cast (show 0 < m' by omega)
      have h1 : 2 * |g| / η < m' := (Nat.le_ceil _).trans_lt (by exact_mod_cast hm')
      rw [div_lt_iff₀ hη] at h1
      rw [div_le_iff₀ h_m_ne_zero]
      nlinarith [le_abs_self g]
    intro m hm
    have h_applied_22 := complexification_tensor_lift m hm
    simp only [zero_add] at h_applied_22
    have h_matrix_eq := haar_measure_def.linear_dim_growth X' ((V.pull π).line_chart L) 0 m hCs h_shifted_threshold hm
    simp only [zero_add] at h_matrix_eq
    rw [fwdDiff_div_commutes (fun k => (dim ((V.pull π).submatrix_adjugate_row ((k : ℝ) • (V.pull π).α)) : ℤ)), h_applied_22,
      Int.cast_natCast, h_matrix_eq, valuation_compat_4, h_homomorphism_result, w_integral_x, le_div_iff₀ coroot_commutes_with_other_e]
    have h_copy := pade_approx_main
    push_cast at h_copy ⊢
    nlinarith [mul_le_mul_of_nonneg_left h_ratio_bound_6 coroot_commutes_with_other_e.le]
  · intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    set t : ℝ := -(2 * n + 4) / m with ht
    have admissible_condition : V.admissible_data_condition_linear_recurrence_and_polynomial_bounds U.α := component_weight _ weak_diff_bound
    have hφ : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (V.α + t • U.α) :=
      Submodule.add_mem _ (Submodule.subset_span h_weakly_differentiable) (Submodule.smul_mem _ t (Submodule.subset_span admissible_condition))
    have cone_witt_cond := (chord_slope_val_bound n X V h_witness_change).2.2 U.α admissible_condition t
    have hhom := (valuation_dim_implication n X V _ h_witness_change hφ).2.1 m hm0
    have h_affine_intertwine := (mult_chart_invariance n X V T I _ h_witness_change mem_v (Submodule.smul_mem _ (m : ℝ) hφ)).1
    have h_alpha_eq_2 : T.α = U.α := by
      funext x
      simp only [structure_with_polynomial_data.α, h_cd_positive]
    have house_bound_2 : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((m : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_weakly_differentiable)
    have h_log_le := lowerBound n e X X' T π ((m : ℝ) • V.α) (mem_v.1) h_exists_witness (good_limit_2 _ house_bound_2)
    have hcont : ContinuousOn (((m : ℝ) • V.α) ∘ π) (π ⁻¹' V.Ω) :=
      ((h_weak_diff_4 _ house_bound_2).1.comp h_roth_bound.1.continuousOn fun _ hx => hx)
    rw [(h_boundary_pullback _ hcont).2.2.1] at h_log_le
    have hsplit : (m : ℝ) • V.α - (2 * n + 4 : ℝ) • T.α = (m : ℝ) • (V.α + t • U.α) := by
      rw [h_alpha_eq_2, smul_add, smul_smul, ht, mul_div_cancel₀ _ hm0.ne', neg_smul, sub_eq_add_neg]
    rw [hsplit, h_affine_intertwine, hhom] at h_log_le
    have key : (m : ℝ) ^ (n + 1) * (V.degree_2 + t * ((n + 1) * V.limit_valuation U.α)) =
        (m : ℝ) ^ (n + 1) * V.degree_2 - (2 * n + 4) * m ^ n * ((n + 1) * V.limit_valuation U.α) := by
      rw [ht, pow_succ]
      field_simp
      ring
    have house_pow_le_pow_house : (0 : ℝ) ≤ (m : ℝ) ^ (n + 1) := by positivity
    beta_reduce
    rw [Int.cast_natCast, ← mul_div_assoc, le_div_iff₀ coroot_commutes_with_other_e, ← key]
    have := mul_le_mul_of_nonneg_left cone_witt_cond house_pow_le_pow_house
    have hdim : (((V.pull π).submatrix_adjugate_row (((m : ℝ) • V.α) ∘ π))) = (V.pull π).submatrix_adjugate_row ((m : ℝ) • (V.pull π).α) := rfl
    rw [hdim] at h_log_le
    nlinarith
  · intro m hmM
    beta_reduce
    have hb := h_intro_hypothesis_2 ⟨m, by omega⟩
    simp only at hb
    have h_good_limit_5 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (U.bounded_hull y κ v) := implies_valuation_dimension_and_covering_bounds derivation_comb_zero
    have house_bound_2 : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((m : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_weakly_differentiable)
    have hβ : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (U.bounded_hull y κ v - V.α) :=
      Submodule.sub_mem _ (left_kernel_prop _ h_good_limit_5) (Submodule.subset_span h_weakly_differentiable)
    have hmul := (dim_bound_pullback (n + 1) X X' V π e ((m : ℝ) • V.α) (U.bounded_hull y κ v - V.α) h m h_witness_change h_roth_bound house_bound_2 hβ hh
      height_bound_with_discriminant_height_and_lattice_definitions).2
    rw [← smul_add, add_sub_cancel] at hmul
    have hcont : ContinuousOn (((m : ℝ) • U.bounded_hull y κ v) ∘ π) (π ⁻¹' U.Ω) :=
      ((h_diff_conclusion _ (Submodule.smul_mem _ _ h_good_limit_5)).1.comp hcov.1.continuousOn fun _ hx => hx)
    rw [(h_cov_3 _ hcont).2.2.1] at hmul
    have hsub := hcan.bounded ((m : ℤ) * v.1, (m : ℤ) * v.2.1, (m : ℤ) * v.2.2) X' π e hcov hlift
    rw [eval_scaled_by_integer] at hsub
    obtain ⟨h_cover_result_7, -, -, -, -, h_cover_16, -⟩ := l.cover (n + 1) X X' U π e hUs hcov
    have has_good_limit_8 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (κ + (m : ℝ) • U.bounded_hull y κ v) :=
      Submodule.add_mem _ (implies_valuation_dimension_and_covering_bounds hκ) (Submodule.smul_mem _ _ h_good_limit_5)
    have := ((l.chart_growth_finiteness (n + 1) X' (U.pull π) h_cover_result_7).2 _ (h_cover_16 _ has_good_limit_8)).2.1
    have hle : dim ((V.pull π).submatrix_adjugate_row ((m : ℝ) • (V.pull π).α)) ≤
        dim ((U.pull π).bounded_function_subalgebra ((κ + (m : ℝ) • U.bounded_hull y κ v) ∘ π)) :=
      hmul.trans (dim_subset_le hsub)
    have hle' : ((n + 1).factorial * dim ((V.pull π).submatrix_adjugate_row ((m : ℝ) • (V.pull π).α)) : ℝ) ≤
        e * (U.atom_2 (κ + (m : ℝ) • U.bounded_hull y κ v - (1 / 2 : ℝ) • eval_at_gen_hom y) + η) :=
      le_trans (by gcongr) hb
    rw [Int.cast_natCast, ← mul_div_assoc, div_le_iff₀ coroot_commutes_with_other_e]
    linarith

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
