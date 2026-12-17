import Proofs.vanishing_order_bump_functions

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.Core
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma psh_scalar_multiple (hM : covering_algebraic_closure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {B : X → ℝ}
    (hB : U.vertical_independent B) (k : ℕ) : U.vertical_independent ((k : ℝ) • B) := by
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

private lemma implies_valuation_dimension_and_covering_bounds {U : structure_with_polynomial_data X n} {φ : X → ℝ} (hφ : U.is_difference_of_basis_elements φ) : U.HasGoodLimit φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma bounded_closed_under (hM : covering_algebraic_closure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {ψ κ : X → ℝ}
    (hψ : U.is_difference_of_basis_elements ψ) (hκ : U.is_difference_of_basis_elements κ) (v : ℤ × ℤ × ℤ) : U.is_difference_of_basis_elements (U.matrix_patch ψ κ v) := by
  obtain ⟨-, -, -, -, -, hz, hα, -, -⟩ := hM n X U hU
  have hα' : U.is_difference_of_basis_elements U.α := ⟨U.α, 0, hα, hz, (sub_zero _).symm⟩
  exact quasi_psh_sum hM hU (quasi_psh_sum hM hU (bounded_closed_under_int_scalar_mult hM hU hα' _)
    (bounded_closed_under_int_scalar_mult hM hU hψ _)) (bounded_closed_under_int_scalar_mult hM hU hκ _)

end Weights

private lemma nat_scalar_mult {X : Type} {n : ℕ} (U : structure_with_polynomial_data X n) (ψ κ : X → ℝ) (v : ℤ × ℤ × ℤ) (k : ℕ) :
    U.matrix_patch ψ κ ((k : ℤ) * v.1, (k : ℤ) * v.2.1, (k : ℤ) * v.2.2) = (k : ℝ) • U.matrix_patch ψ κ v := by
  simp only [structure_with_polynomial_data.matrix_patch, Int.cast_mul, Int.cast_natCast, mul_smul, smul_add]

private lemma fwdDiff_div_commutes (f : ℕ → ℤ) (c : ℝ) (n k : ℕ) :
    (fwdDiff 1)^[n] (fun i => (f i : ℝ) / c) k = (((fwdDiff 1)^[n] f k : ℤ) : ℝ) / c := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  ring

private lemma dim_subset_le {X : Type} {A B : Set (X → ℂ)} (hAB : A ⊆ B)
    [Module.Finite ℂ (Submodule.span ℂ B)] : dim A ≤ dim B :=
  Submodule.finrank_mono (Submodule.span_mono hAB)

theorem core_prop_6_premise_chain : prop_6_premise_chain := by
  intro l encard_cover_bound core_box_twist_hypothesis_bundle error_term_basic_properties deep main_theorem_assembly_valuation_transcendence_main n m M X _ A U V ψ κ θ v hD h_remaining_12 η hη
  obtain ⟨⟨J, hUV⟩, h, hh, height_bound_with_discriminant_height_and_lattice_definitions⟩ := h_remaining_12
  have term_lgcbvn : U.connected_branch_chart := hD.prime_homogeneous_ideal_from_evaluation
  have hUs : U.valid_branch_chart := term_lgcbvn.1
  obtain ⟨-, -, -, -, -, h_mem_nhds_3, weak_diff_bound, -, h_diff_conclusion⟩ := l.weakly_differentiable_of_norm_bounded (n + 1) X U hUs
  obtain ⟨c, h_card_bound_11, h_witt_coeff⟩ := hD.free
  have nonvanishing_persists : U.vertical_independent ((c : ℝ) • U.α) := psh_scalar_multiple l.weakly_differentiable_of_norm_bounded hUs weak_diff_bound c
  have hκ : U.is_difference_of_basis_elements κ := ⟨κ + (c : ℝ) • U.α, (c : ℝ) • U.α, h_card_bound_11, nonvanishing_persists, (add_sub_cancel_right _ _).symm⟩
  have h_epsilon_bound_3 : U.is_difference_of_basis_elements ((m : ℝ) • ψ) :=
    ⟨(m : ℝ) • ψ + (c : ℝ) • U.α, (c : ℝ) • U.α, h_witt_coeff, nonvanishing_persists, (add_sub_cancel_right _ _).symm⟩
  have hψ : U.HasGoodLimit ψ := by
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hD.pos.ne'
    have := Submodule.smul_mem _ (m : ℝ)⁻¹ (implies_valuation_dimension_and_covering_bounds h_epsilon_bound_3)
    rwa [smul_smul, inv_mul_cancel₀ hm0, one_smul] at this
  have derivation_comb_zero : U.is_difference_of_basis_elements (U.matrix_patch ((m : ℝ) • ψ) κ v) := bounded_closed_under l.weakly_differentiable_of_norm_bounded hUs h_epsilon_bound_3 hκ v
  obtain ⟨h_witness_change, component_weight_2, left_kernel_prop, h_last_component_21⟩ := l.change (n + 1) X U V J term_lgcbvn hUV
  have hVs : V.valid_branch_chart := h_witness_change.1
  obtain ⟨-, -, -, -, -, -, h_weakly_differentiable, -, h_weak_diff_4⟩ := l.weakly_differentiable_of_norm_bounded (n + 1) X V hVs
  obtain ⟨T, I, -, h_cd_positive, mem_v, -⟩ := core_box_twist_hypothesis_bundle.common (n + 1) X U V V J J term_lgcbvn hUV hUV
  obtain ⟨-, -, good_limit_2, change_result⟩ := l.change (n + 1) X V T I h_witness_change mem_v
  have h_intro_hypothesis : ∀ i : Fin (M + 1), ∀ᶠ j in atTop, ((n + 1).factorial *
      dim ((U.pull (A.proj j)).cauchy_bounded_distance ((κ + ((i : ℕ) : ℝ) • U.matrix_patch ((m : ℝ) • ψ) κ v) ∘ A.proj j)) : ℝ) ≤
      (A.N j).index * (U.atom_2 (κ + ((i : ℕ) : ℝ) • U.matrix_patch ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η) := fun i =>
    deep n X A U ψ _ term_lgcbvn hD.bound hD.order_triviality hψ
      (quasi_psh_sum l.weakly_differentiable_of_norm_bounded hUs hκ (bounded_closed_under_nat_scalar_mult_v2 l.weakly_differentiable_of_norm_bounded hUs derivation_comb_zero i)) η hη
  have h_extra_12 := main_theorem_assembly_valuation_transcendence_main n X A U V J κ θ term_lgcbvn hκ hD.boundary.1 hD.over_set_definition hD.finite hUV η hη
  obtain ⟨j, hdj, eventually_exists_2⟩ := ((Filter.eventually_all.2 h_intro_hypothesis).and h_extra_12).exists
  obtain ⟨h_exp_pos, error_term_prop, -⟩ := error_term_basic_properties X A j
  set π := A.proj j with hπ
  set e := (A.N j).index with he
  have hcov : U.degree_d_covering π e := error_term_prop (n + 1) U
  obtain ⟨h_roth_bound, -, -, -, h_cov⟩ := h_last_component_21 _ π e hcov
  obtain ⟨h_exists_witness, -, -, -, h_boundary_pullback⟩ := change_result _ π e h_roth_bound
  obtain ⟨hWs, w_integral_x, -⟩ := l.cover (n + 1) X _ V π e hVs h_roth_bound
  have coroot_commutes_with_other_e : (0 : ℝ) < e := by exact_mod_cast h_exp_pos
  refine ⟨fun k => (((dim ((V.pull π).adjoin_element_reduction_mod_p ((k : ℝ) • (V.pull π).α)) : ℤ) : ℝ) / e), ?_, ?_, ?_⟩
  · obtain ⟨kernel_nonzero, -, -, -, -, kernel_witness_2⟩ := l.line n
    obtain ⟨-, -, -, -, -, h_final_5, -, -, -⟩ := l.weakly_differentiable_of_norm_bounded (n + 1) _ (V.pull π) hWs
    have bound_result := encard_cover_bound.cond_implication_2 n _ (V.pull π) 0 hWs h_final_5
    obtain ⟨L, complexification_tensor_lift, hL2, pade_approx_main⟩ := (bound_result.and ((kernel_witness_2 _ (V.pull π) hWs).and eventually_exists_2)).exists
    obtain ⟨hCs, h_homomorphism_result, -⟩ := hL2
    obtain ⟨-, -, -, -, -, h_shifted_threshold, -, -, -⟩ := l.weakly_differentiable_of_norm_bounded 1 _ ((V.pull π).line_chart L) hCs
    have valuation_compat_4 : ((V.pull π).line_chart L).quotient_index 0 = 0 := by
      have := ((l.degree _ _ hCs).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
      simpa using this
    intro k hk
    have applied := complexification_tensor_lift k hk
    simp only [zero_add] at applied
    have h_matrix_eq := encard_cover_bound.linear_dim_growth _ ((V.pull π).line_chart L) 0 k hCs h_shifted_threshold hk
    simp only [zero_add] at h_matrix_eq
    rw [fwdDiff_div_commutes (fun i => (dim ((V.pull π).adjoin_element_reduction_mod_p ((i : ℝ) • (V.pull π).α)) : ℤ)), applied,
      Int.cast_natCast, h_matrix_eq, valuation_compat_4, h_homomorphism_result, w_integral_x, le_div_iff₀ coroot_commutes_with_other_e]
    have h_copy := pade_approx_main
    push_cast at h_copy ⊢
    nlinarith
  · intro k hk
    have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
    set t : ℝ := -(2 * n + 4) / k with ht
    have admissible_condition : V.vertical_independent U.α := component_weight_2 _ weak_diff_bound
    have hφ : V.HasGoodLimit (V.α + t • U.α) :=
      Submodule.add_mem _ (Submodule.subset_span h_weakly_differentiable) (Submodule.smul_mem _ t (Submodule.subset_span admissible_condition))
    have cone_witt_cond := (core_box_twist_hypothesis_bundle.chord_slope_val_bound n X V h_witness_change).2.2 U.α admissible_condition t
    have hhom := (core_box_twist_hypothesis_bundle.valuation_dim_implication n X V _ h_witness_change hφ).2.1 k transition_matrix_existence
    have h_affine_intertwine := (core_box_twist_hypothesis_bundle.mult_chart_invariance n X V T I _ h_witness_change mem_v (Submodule.smul_mem _ (k : ℝ) hφ)).1
    have h_alpha_eq_2 : T.α = U.α := by
      funext x
      simp only [structure_with_polynomial_data.α, h_cd_positive]
    have ly_eq_e_yz : V.HasGoodLimit ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_weakly_differentiable)
    have h_log_le_2 := core_box_twist_hypothesis_bundle.lowerBound n e X _ T π ((k : ℝ) • V.α) (mem_v.1) h_exists_witness (good_limit_2 _ ly_eq_e_yz)
    have hcont : ContinuousOn (((k : ℝ) • V.α) ∘ π) (π ⁻¹' V.Ω) :=
      ((h_weak_diff_4 _ ly_eq_e_yz).1.comp h_roth_bound.1.continuousOn fun _ hx => hx)
    rw [(h_boundary_pullback _ hcont).2.2.1] at h_log_le_2
    have hsplit : (k : ℝ) • V.α - (2 * n + 4 : ℝ) • T.α = (k : ℝ) • (V.α + t • U.α) := by
      rw [h_alpha_eq_2, smul_add, smul_smul, ht, mul_div_cancel₀ _ transition_matrix_existence.ne', neg_smul, sub_eq_add_neg]
    rw [hsplit, h_affine_intertwine, hhom] at h_log_le_2
    have key : (k : ℝ) ^ (n + 1) * (V.max_fiber_cardinality + t * ((n + 1) * V.limit_valuation U.α)) =
        (k : ℝ) ^ (n + 1) * V.max_fiber_cardinality - (2 * n + 4) * k ^ n * ((n + 1) * V.limit_valuation U.α) := by
      rw [ht, pow_succ]
      field_simp
      ring
    have house_pow_le_pow_house : (0 : ℝ) ≤ (k : ℝ) ^ (n + 1) := by positivity
    beta_reduce
    rw [Int.cast_natCast, ← mul_div_assoc, le_div_iff₀ coroot_commutes_with_other_e, ← key]
    have := mul_le_mul_of_nonneg_left cone_witt_cond house_pow_le_pow_house
    have hdim : (((V.pull π).adjoin_element_reduction_mod_p (((k : ℝ) • V.α) ∘ π))) = (V.pull π).adjoin_element_reduction_mod_p ((k : ℝ) • (V.pull π).α) := rfl
    rw [hdim] at h_log_le_2
    nlinarith
  · intro k h_degree_bound_22
    beta_reduce
    have hb := hdj ⟨k, by omega⟩
    simp only at hb
    have h_good_limit_7 : U.HasGoodLimit (U.matrix_patch ((m : ℝ) • ψ) κ v) := implies_valuation_dimension_and_covering_bounds derivation_comb_zero
    have ly_eq_e_yz : V.HasGoodLimit ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span h_weakly_differentiable)
    have hβ : V.HasGoodLimit (U.matrix_patch ((m : ℝ) • ψ) κ v - V.α) :=
      Submodule.sub_mem _ (left_kernel_prop _ h_good_limit_7) (Submodule.subset_span h_weakly_differentiable)
    have hmul := (core_box_twist_hypothesis_bundle.dim_bound_pullback (n + 1) X _ V π e ((k : ℝ) • V.α) (U.matrix_patch ((m : ℝ) • ψ) κ v - V.α) h k h_witness_change
      h_roth_bound ly_eq_e_yz hβ hh height_bound_with_discriminant_height_and_lattice_definitions).2
    rw [← smul_add, add_sub_cancel] at hmul
    have hcont : ContinuousOn (((k : ℝ) • U.matrix_patch ((m : ℝ) • ψ) κ v) ∘ π) (π ⁻¹' U.Ω) :=
      ((h_diff_conclusion _ (Submodule.smul_mem _ _ h_good_limit_7)).1.comp hcov.1.continuousOn fun _ hx => hx)
    rw [(h_cov _ hcont).2.2.1] at hmul
    have hsub := hD.norm_bound_term ((k : ℤ) * v.1, (k : ℤ) * v.2.1, (k : ℤ) * v.2.2) j
    rw [nat_scalar_mult] at hsub
    obtain ⟨h_cover_result_6, -, -, -, -, h_cover_11, -⟩ := l.cover (n + 1) X _ U π e hUs hcov
    have has_good_limit_9 : U.HasGoodLimit (κ + (k : ℝ) • U.matrix_patch ((m : ℝ) • ψ) κ v) :=
      Submodule.add_mem _ (implies_valuation_dimension_and_covering_bounds hκ) (Submodule.smul_mem _ _ h_good_limit_7)
    have := ((l.chart_growth_finiteness (n + 1) _ (U.pull π) h_cover_result_6).2 _ (h_cover_11 _ has_good_limit_9)).2.1
    have hle : dim ((V.pull π).adjoin_element_reduction_mod_p ((k : ℝ) • (V.pull π).α)) ≤
        dim ((U.pull π).cauchy_bounded_distance ((κ + (k : ℝ) • U.matrix_patch ((m : ℝ) • ψ) κ v) ∘ π)) :=
      hmul.trans (dim_subset_le hsub)
    have hle' : ((n + 1).factorial * dim ((V.pull π).adjoin_element_reduction_mod_p ((k : ℝ) • (V.pull π).α)) : ℝ) ≤
        e * (U.atom_2 (κ + (k : ℝ) • U.matrix_patch ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η) :=
      le_trans (by gcongr) hb
    rw [Int.cast_natCast, ← mul_div_assoc, div_le_iff₀ coroot_commutes_with_other_e]
    linarith

end bounded_height_framework.height_bound_conjectures_2.Core
