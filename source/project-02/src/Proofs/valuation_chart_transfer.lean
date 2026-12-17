import Proofs.vanishing_order_bump_functions

noncomputable section

open Filter

namespace bounded_height_framework.height_bound_conjectures_2.Core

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

private lemma property_transfer_under_approximation (hC : chart_compatibility_under_jacobian) {U V : structure_with_polynomial_data X n} {J : X → ℂ} (hU : U.connected_branch_chart)
    (hV : U.graded_automorphism V J) {φ : X → ℝ} (h : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ) : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation φ :=
  (hC n X U V J hU hV).2.2.1 φ h

private lemma refinement_domain_subset {U V : structure_with_polynomial_data X n} {J : X → ℂ} (hV : U.graded_automorphism V J) : V.Ω ⊆ U.Ω := by
  obtain ⟨-, -, ⟨h, -, sym_implies, -⟩, -⟩ := hV
  rw [sym_implies]
  exact fun x hx => hx.1

private lemma coordinate_function_transfer (hM : covering_algebraic_closure_properties) {U V : structure_with_polynomial_data X n} {J : X → ℂ} (hU : U.valid_branch_chart)
    (hV : U.graded_automorphism V J) (l : Fin n) : V.polynomial_growth_holomorphic fun x => U.p x l := by
  have h := (hM n X U hU).1 (MvPolynomial.X l)
  simp only [MvPolynomial.eval_X] at h
  exact hV.2.2.2.1 _ h

private lemma nonnegativity_bound (hH : valuation_dimension_and_covering_bounds.weight_asymptotic_limit_existence) {W : structure_with_polynomial_data X (n + 1)} (hW : W.valid_branch_chart) {φ ψ : X → ℝ}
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
  intro intro_hypothesis_2 hE frobenius_twist_evaluation intro_hypothesis_12 h_size_bound_2 n c μ t i X _ A U ψ W L hB hW hWU hWp hψ hL hμ ht h_jacket_instance η hη
  obtain ⟨Λ, h_lambda_def⟩ : ∃ Λ : A.finite_intermediate_fields i → ℝ, Λ = L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (1 / t : ℝ) • W.α := ⟨_, rfl⟩
  have h_diff_witness : W.admissible_data_condition_linear_recurrence_and_polynomial_bounds W.α := (intro_hypothesis_2.weakly_differentiable_of_norm_bounded (n + 1) _ W hW.1).2.2.2.2.2.2.1
  have h_exp_growth : W.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation L := implies_valuation_dimension_and_covering_bounds hL
  have hΛ : W.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation Λ := by
    rw [h_lambda_def]
    exact Submodule.add_mem _ (Submodule.sub_mem _ h_exp_growth (Submodule.smul_mem _ _ hψ))
      (Submodule.smul_mem _ _ (Submodule.subset_span h_diff_witness))
  obtain ⟨r, x, injective_implication, hxW, witness_b_2, hσ⟩ := intro_hypothesis_12 n c μ t _ W Λ hW hΛ hμ ht h_jacket_instance
  obtain ⟨V, χ, hWV, h_pullback_eq, hχ, group_morphism_eq_of_hom_eq, hdim⟩ := h_size_bound_2 n r _ W x hW injective_implication hxW
  have hV : V.connected_branch_chart := (intro_hypothesis_2.change (n + 1) _ W V 1 hW hWV).1
  have is_diff_of_basis_2 : V.is_difference_of_basis_elements (L + (μ : ℝ) • χ) :=
    add_scalar_preserves intro_hypothesis_2.weakly_differentiable_of_norm_bounded hV.1 (transfer_via intro_hypothesis_2.change hW hWV hL) hχ μ
  have h_covering_2 : ∀ j (h : i ≤ j), W.degree_d_covering (A.borel_step h) ((A.N j).relIndex (A.N i)) :=
    fun j h => ((frobenius_twist_evaluation X A j).2.2.2.2.2 i h).2.2 (n + 1) W
  by_cases hfr : ∃ᶠ j in atTop, ∃ h : i ≤ j,
      η * (A.N j).relIndex (A.N i) ≤ (dim ((V.pull (A.borel_step h)).bounded_function_subalgebra ((L + (μ : ℝ) • χ) ∘ A.borel_step h)) : ℝ)
  · exfalso
    have h_intertwining_cond : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (ψ ∘ A.proj i) := property_transfer_under_approximation intro_hypothesis_2.change hW hWV hψ
    have hβ : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i)) :=
      Submodule.sub_mem _ (implies_valuation_dimension_and_covering_bounds is_diff_of_basis_2) (Submodule.smul_mem _ _ h_intertwining_cond)
    have h_third : 0 < (A.N i).index := (frobenius_twist_evaluation X A i).1
    have h_nat_degree_le_p : ∀ V' J, V.graded_automorphism V' J → 0 ≤ V'.limit_valuation (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i)) := by
      intro V' J submodule_setup
      obtain ⟨hV', -, -, change_witness⟩ := intro_hypothesis_2.change (n + 1) _ V V' J hV submodule_setup
      have h_is_difference : V'.is_difference_of_basis_elements (L + (μ : ℝ) • χ) := transfer_via intro_hypothesis_2.change hV submodule_setup is_diff_of_basis_2
      have h_sum_in_v : V'.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (ψ ∘ A.proj i) := property_transfer_under_approximation intro_hypothesis_2.change hV submodule_setup h_intertwining_cond
      refine nonnegativity_bound hE.h_weight_limit hV'.1 (implies_valuation_dimension_and_covering_bounds h_is_difference) h_sum_in_v ?_
      have hmaps : Set.MapsTo (A.proj i) V'.Ω U.Ω :=
        fun y hy => hWU (refinement_domain_subset hWV (refinement_domain_subset submodule_setup hy))
      have infimum_related_value : ∀ l, V'.polynomial_growth_holomorphic fun y => U.p (A.proj i y) l := by
        intro l
        have h := coordinate_function_transfer intro_hypothesis_2.weakly_differentiable_of_norm_bounded hV.1 submodule_setup l
        simpa [h_pullback_eq, hWp] using h
      refine hB i n V' (L + (μ : ℝ) • χ) (η / (A.N i).index) hV' hmaps infimum_related_value h_is_difference (by positivity) ?_
      refine hfr.mono fun j ⟨h, hj⟩ => ⟨h, ?_⟩
      have h_covering_11 : V.degree_d_covering (A.borel_step h) ((A.N j).relIndex (A.N i)) :=
        ((intro_hypothesis_2.change (n + 1) _ W V 1 hW hWV).2.2.2 _ (A.borel_step h) _ (h_covering_2 j h)).1
      have hcont : ContinuousOn ((L + (μ : ℝ) • χ) ∘ A.borel_step h) (A.borel_step h ⁻¹' V.Ω) :=
        ((intro_hypothesis_2.weakly_differentiable_of_norm_bounded (n + 1) _ V hV.1).2.2.2.2.2.2.2.2 _ (implies_valuation_dimension_and_covering_bounds is_diff_of_basis_2)).1.comp
          ((frobenius_twist_evaluation X A j).2.2.2.2.2 i h).2.1.continuous.continuousOn fun _ hz => hz
      rw [((change_witness _ (A.borel_step h) _ h_covering_11).2.2.2.2 _ hcont).2.2.2]
      have hidx : ((A.N j).index : ℝ) = (A.N j).relIndex (A.N i) * (A.N i).index := by
        exact_mod_cast (Subgroup.relIndex_mul_index (A.anti h)).symm
      have hI : ((A.N i).index : ℝ) ≠ 0 := by positivity
      rw [hidx, show η / (A.N i).index * ((A.N j).relIndex (A.N i) * (A.N i).index : ℝ) =
        η * (A.N j).relIndex (A.N i) by field_simp]
      exact hj
    obtain ⟨k, hk, g, hg, hg0⟩ := hE.dual n _ V _ hV hβ (Or.inr h_nat_degree_le_p) (1 / t) (by positivity)
    have h_has_good_limit_8 : V.α = W.α := by
      funext y
      simp only [structure_with_polynomial_data.α, h_pullback_eq]
    have h_sum_elim_eq_2 : (k : ℝ) • (L + (μ : ℝ) • χ - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (1 / t : ℝ) • V.α) =
        (k : ℝ) • Λ + ((k * μ : ℕ) : ℝ) • χ := by
      rw [h_has_good_limit_8, h_lambda_def]
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      ring
    rw [h_sum_elim_eq_2] at hg
    obtain ⟨g', hg', hgg', h_homogeneous_in_set⟩ := group_morphism_eq_of_hom_eq ((k : ℝ) • Λ) (k * μ) (Submodule.smul_mem _ _ hΛ) g hg
    have h_hg_at_zero : g' = 0 := hσ k hk g' hg' h_homogeneous_in_set
    apply hg0
    funext y
    by_cases hy : y ∈ V.Ω
    · rw [← hgg' hy, h_hg_at_zero]
    · exact hg.2.1 y hy
  · rw [not_frequently] at hfr
    filter_upwards [hfr] with j hj h
    have hj' : (dim ((V.pull (A.borel_step h)).bounded_function_subalgebra ((L + (μ : ℝ) • χ) ∘ A.borel_step h)) : ℝ) <
        η * (A.N j).relIndex (A.N i) := by
      by_contra hc
      exact hj ⟨h, not_lt.mp hc⟩
    have hd := hdim (A.finite_intermediate_fields j) (A.borel_step h) ((A.N j).relIndex (A.N i)) μ L (h_covering_2 j h) h_exp_growth
    have hd' : (dim ((W.pull (A.borel_step h)).bounded_function_subalgebra (L ∘ A.borel_step h)) : ℝ) ≤
        dim ((V.pull (A.borel_step h)).bounded_function_subalgebra ((L + (μ : ℝ) • χ) ∘ A.borel_step h)) +
          r * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1)) := by
      exact_mod_cast hd
    have hvol : W.atom_2 (Λ + (c / t : ℝ) • W.α) =
        W.atom_2 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α) := by
      rw [h_lambda_def]
      congr 1
      funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hvol] at witness_b_2
    have hP : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
    have h1 : 0 ≤ ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) := by positivity
    have key : (r : ℝ) * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1)) ≤
        (A.N j).relIndex (A.N i) * ((μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
          W.atom_2 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α)) := by
      calc (r : ℝ) * ((A.N j).relIndex (A.N i) * (μ + n).choose (n + 1))
          = ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
              (r * (μ : ℝ) ^ (n + 1)) := by
            field_simp
        _ ≤ ((A.N j).relIndex (A.N i) : ℝ) * (μ + n).choose (n + 1) / (μ : ℝ) ^ (n + 1) *
            W.atom_2 (L - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + ((c + 1) / t : ℝ) • W.α) := by
            gcongr
        _ = _ := by ring
    nlinarith [hd', hj', key]

end bounded_height_framework.height_bound_conjectures_2.Core
