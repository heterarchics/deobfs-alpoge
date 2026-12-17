import Proofs.multiplicity_chart_invariance

noncomputable section

open Filter

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma psh_scalar_multiple (hM : covering_algebraic_closure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart) {B : X → ℝ}
    (hB : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds B) (m : ℕ) : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds ((m : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, h0, -, bound_add_diophantine_approximation_bounds_7, -⟩ := hM n X U hU
  induction m with
  | zero => simpa using h0
  | succ m ih => simpa [add_smul] using bound_add_diophantine_approximation_bounds_7 _ _ ih hB

private lemma add_scalar_preserves (hM : covering_algebraic_closure_properties) {U : structure_with_polynomial_data X n} (hU : U.valid_branch_chart)
    {φ χ : X → ℝ} (hφ : U.is_difference_of_basis_elements φ) (hχ : U.is_difference_of_basis_elements χ) (m : ℕ) : U.is_difference_of_basis_elements (φ + (m : ℝ) • χ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hχ
  have bound_add_diophantine_approximation_bounds_7 := (hM n X U hU).2.2.2.2.2.2.2.1
  refine ⟨B + (m : ℝ) • C, B' + (m : ℝ) • C', bound_add_diophantine_approximation_bounds_7 _ _ hB (psh_scalar_multiple hM hU hC m),
    bound_add_diophantine_approximation_bounds_7 _ _ hB' (psh_scalar_multiple hM hU hC' m), ?_⟩
  rw [smul_sub]
  abel

private lemma implies_valuation_dimension_and_covering_bounds {U : structure_with_polynomial_data X n} {φ : X → ℝ} (h : U.is_difference_of_basis_elements φ) : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma transfer_via (hC : chart_compatibility_under_jacobian) {U V : structure_with_polynomial_data X n} {J : X → ℂ} (hU : U.connected_branch_chart)
    (hV : U.graded_automorphism V J) {φ : X → ℝ} (h : U.is_difference_of_basis_elements φ) : V.is_difference_of_basis_elements φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  obtain ⟨-, h_generic, -⟩ := hC n X U V J hU hV
  exact ⟨B, B', h_generic B hB, h_generic B' hB', rfl⟩

private lemma nonnegativity_bound (hH : weight_asymptotic_limit_existence) {W : structure_with_polynomial_data X (n + 1)} (hW : W.valid_branch_chart) {φ ψ : X → ℝ}
    (hφ : W.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) (hψ : W.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ψ)
    (delta_neighborhood : ∃ᶠ l in integer_real_part_set n, (W.line_chart l).frame_degree ψ ≤ 2 * (W.line_chart l).frame_degree φ) :
    0 ≤ W.limit_valuation (φ - (1 / 2 : ℝ) • ψ) := by
  obtain ⟨h_closed_bound, -⟩ := hH n X W hW
  have hφ' := h_closed_bound φ hφ
  have hψ' := h_closed_bound ψ hψ
  obtain ⟨l, hl, hlφ, factorization_bound_2⟩ := (delta_neighborhood.and_eventually (hφ'.1.and hψ'.1)).exists
  have hneg : W.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation ((-(1 / 2 : ℝ)) • ψ) := Submodule.smul_mem _ _ hψ
  rw [sub_eq_add_neg, ← neg_smul, hφ'.2.2 _ hneg, hψ'.2.1]
  rw [hlφ, factorization_bound_2] at hl
  linarith

theorem main_result_77 : prop_star := by
  intro intro_hypothesis_2 h_q_w_applied h_dual_derivations intro_hypothesis_12 h_size_bound_2 h_extra_39 n d μ E X _ U y L hE hU hy hL hμ η hη
  obtain ⟨Λ, h_lambda_def⟩ : ∃ Λ : X → ℝ, Λ = L - (1 / 2 : ℝ) • eval_at_gen_hom y + U.α := ⟨_, rfl⟩
  obtain ⟨h_extension_6, -, -, h_cover_property_3, hcover, -⟩ := h_extra_39 (n + 1) d X U y hU.1 hy
  have h_diff_witness : U.admissible_data_condition_linear_recurrence_and_polynomial_bounds U.α := (intro_hypothesis_2.weakly_differentiable_of_norm_bounded (n + 1) X U hU.1).2.2.2.2.2.2.1
  have h_exp_growth : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation L := implies_valuation_dimension_and_covering_bounds hL
  have hΛ : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation Λ := by
    rw [h_lambda_def]
    exact Submodule.add_mem _ (Submodule.sub_mem _ h_exp_growth (Submodule.smul_mem _ _ (Submodule.subset_span h_extension_6)))
      (Submodule.subset_span h_diff_witness)
  obtain ⟨r, ξ, h_root_2, h_sigma_bound, witness_b_2, hσ⟩ := intro_hypothesis_12 n μ X U Λ hU hΛ hμ
  obtain ⟨V, χ, hUV, h_pullback_eq, hχ, group_morphism_eq_of_hom_eq, hdim⟩ := h_size_bound_2 n r X U ξ hU h_root_2 h_sigma_bound
  have hV : V.connected_branch_chart := (intro_hypothesis_2.change (n + 1) X U V 1 hU hUV).1
  have is_diff_of_basis_2 : V.is_difference_of_basis_elements (L + (μ : ℝ) • χ) :=
    add_scalar_preserves intro_hypothesis_2.weakly_differentiable_of_norm_bounded hV.1 (transfer_via intro_hypothesis_2.change hU hUV hL) hχ μ
  by_cases hfr : ∃ᶠ j in atTop,
      η * (E j).deg ≤ (dim ((V.pull ((E j).proj y)).bounded_function_subalgebra ((L + (μ : ℝ) • χ) ∘ (E j).proj y)) : ℝ)
  · exfalso
    have hyV : V.is_admissible_tuple y := h_cover_property_3 V 1 hUV
    obtain ⟨h_intertwining_cond, -, -, -, h_witness_15, -⟩ := h_extra_39 (n + 1) d X V y hV.1 hyV
    have hβ : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • eval_at_gen_hom y) :=
      Submodule.sub_mem _ (implies_valuation_dimension_and_covering_bounds is_diff_of_basis_2) (Submodule.smul_mem _ _ (Submodule.subset_span h_intertwining_cond))
    have h_nat_degree_le_p : ∀ V' J, V.graded_automorphism V' J → 0 ≤ V'.limit_valuation (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • eval_at_gen_hom y) := by
      intro V' J submodule_setup
      obtain ⟨hV', -, -, change_witness⟩ := intro_hypothesis_2.change (n + 1) X V V' J hV submodule_setup
      have h_main_13 : V'.is_admissible_tuple y := (h_extra_39 (n + 1) d X V y hV.1 hyV).2.2.2.1 V' J submodule_setup
      have h_sum_in_v : V'.admissible_data_condition_linear_recurrence_and_polynomial_bounds (eval_at_gen_hom y) := (h_extra_39 (n + 1) d X V' y hV'.1 h_main_13).1
      have h_is_difference : V'.is_difference_of_basis_elements (L + (μ : ℝ) • χ) := transfer_via intro_hypothesis_2.change hV submodule_setup is_diff_of_basis_2
      refine nonnegativity_bound h_q_w_applied hV'.1 (implies_valuation_dimension_and_covering_bounds h_is_difference) (Submodule.subset_span h_sum_in_v) ?_
      refine hE n X V' y (L + (μ : ℝ) • χ) η hV' h_main_13 h_is_difference hη ?_
      refine hfr.mono fun j hj => ?_
      obtain ⟨term_zhdctf, h_mem_15⟩ := h_witness_15 (E j)
      have hcont : ContinuousOn ((L + (μ : ℝ) • χ) ∘ (E j).proj y) ((E j).proj y ⁻¹' V.Ω) :=
        ((intro_hypothesis_2.weakly_differentiable_of_norm_bounded (n + 1) X V hV.1).2.2.2.2.2.2.2.2 _ (implies_valuation_dimension_and_covering_bounds is_diff_of_basis_2)).1.comp
          term_zhdctf.continuousOn fun _ hz => hz
      rw [((change_witness _ ((E j).proj y) (E j).deg h_mem_15).2.2.2.2 _ hcont).2.2.2]
      exact hj
    obtain ⟨k, hk, h, hh, height_bound_with_discriminant_height_and_lattice_definitions⟩ := h_dual_derivations n X V _ hV hβ (Or.inr h_nat_degree_le_p) 1 one_pos
    have h_has_good_limit_8 : V.α = U.α := by
      funext x
      simp only [structure_with_polynomial_data.α, h_pullback_eq]
    have h_sum_elim_eq_2 : (k : ℝ) • (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • eval_at_gen_hom y + (1 : ℝ) • V.α) =
        (k : ℝ) • Λ + ((k * μ : ℕ) : ℝ) • χ := by
      rw [h_has_good_limit_8, h_lambda_def]
      funext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      ring
    rw [h_sum_elim_eq_2] at hh
    obtain ⟨g, hg, hgf, coeff_eval_eq⟩ := group_morphism_eq_of_hom_eq ((k : ℝ) • Λ) (k * μ) (Submodule.smul_mem _ _ hΛ) h hh
    have hg0 : g = 0 := hσ k hk g hg coeff_eval_eq
    apply height_bound_with_discriminant_height_and_lattice_definitions
    funext x
    by_cases hx : x ∈ V.Ω
    · rw [← hgf hx, hg0]
    · exact hh.2.1 x hx
  · rw [not_frequently] at hfr
    filter_upwards [hfr] with j hj
    rw [not_le] at hj
    have hd := hdim ((E j).Over y) ((E j).proj y) (E j).deg μ L (hcover (E j)).2 h_exp_growth
    have hd' : (dim ((U.pull ((E j).proj y)).bounded_function_subalgebra (L ∘ (E j).proj y)) : ℝ) ≤
        dim ((V.pull ((E j).proj y)).bounded_function_subalgebra ((L + (μ : ℝ) • χ) ∘ (E j).proj y)) +
          r * ((E j).deg * U.degree_2 * (μ + n).choose (n + 1)) := by
      exact_mod_cast hd
    have hvol : U.atom_2 (Λ + (μ : ℝ) • U.α) = U.atom_2 (L - (1 / 2 : ℝ) • eval_at_gen_hom y + (μ + 1 : ℝ) • U.α) := by
      rw [h_lambda_def, add_smul, one_smul]
      congr 1
      abel
    rw [hvol] at witness_b_2
    have hP : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
    have h1 : 0 ≤ ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) := by positivity
    have key : (r : ℝ) * ((E j).deg * U.degree_2 * (μ + n).choose (n + 1)) ≤
        (E j).deg * ((μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
          U.atom_2 (L - (1 / 2 : ℝ) • eval_at_gen_hom y + (μ + 1 : ℝ) • U.α)) := by
      calc (r : ℝ) * ((E j).deg * U.degree_2 * (μ + n).choose (n + 1))
          = ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) * (r * U.degree_2 * (μ : ℝ) ^ (n + 1)) := by
            field_simp
        _ ≤ ((E j).deg : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
            U.atom_2 (L - (1 / 2 : ℝ) • eval_at_gen_hom y + (μ + 1 : ℝ) • U.α) := mul_le_mul_of_nonneg_left witness_b_2 h1
        _ = _ := by ring
    nlinarith [hd', hj, key]

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
