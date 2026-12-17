import Mathlib
import Proofs.bounded_exponentiation
set_option autoImplicit false

namespace bilinear_form_shift_operator
open Matrix

private lemma bilinear_form_via_matrix_dot_product {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (a b : ι → ℤ) :
    alternating_bilinear_form_siegel_parabolic_covering E (evaluate_over_D a) (evaluate_over_D b) = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
  simp [alternating_bilinear_form_siegel_parabolic_covering, evaluate_over_D, dotProduct, mulVec, Matrix.map_apply]

private lemma dual_of_scaled_vector {ι : Type} [Fintype ι] (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ))
    (hL : ∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) (a : ι → ℤ) : Dual E L (apply_group_element_at_index 2 a) := by
  intro b hb
  obtain ⟨b', rfl⟩ := hL b hb
  refine ⟨a ⬝ᵥ E *ᵥ b', ?_⟩
  rw [← bilinear_form_via_matrix_dot_product]
  have h1 : apply_group_element_at_index 2 a = (1 / 2 : ℝ) • evaluate_over_D a := by
    ext i; simp [apply_group_element_at_index, evaluate_over_D]; ring
  have h2 : evaluate_over_D (2 • b') = (2 : ℝ) • evaluate_over_D b' := by
    ext i; simp [evaluate_over_D]
  rw [h1, h2]
  simp only [alternating_bilinear_form_siegel_parabolic_covering, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

theorem main_implication_chain_result_bilinear_form_shift_operator : tree_edge → main_rank_bound → m_def_11 → functor_preserves_fn → dual_lattice_property := by
  intro hA1 implication_chain_4 nonarch_absval_prop denom_clearing ι _ _ R₀ hR hκ
  obtain ⟨c, bound_iterated, hc⟩ := bounded_exponentiation_property_assembly (Fintype.card ι) R₀ hR hκ
  refine ⟨c, approximation_growth_bounds.up bound_iterated, ?_⟩
  clear bound_iterated hκ hR
  intro E J θ k _ η L N' ω W hθ hdom hN' h_intro_24 h_pow_le_n hω h_orthogonal_nilpotent h_extra_46 hW
  have evaluation_degree_bound_weighted_homogeneity_evaluation_integrality : evaluate_over_D ω ≠ 0 := by
    intro h
    apply h_orthogonal_nilpotent
    funext i
    simpa [evaluate_over_D] using congrFun h i
  have hs : 0 < norm_sq_of_bounded_degree E J (evaluate_over_D ω) := hθ.to_mvpolynomial.pos _ evaluation_degree_bound_weighted_homogeneity_evaluation_integrality
  obtain ⟨M, hM, hineq, hbound⟩ :=
    hc (Module.finrank ℚ k) η (norm_sq_of_bounded_degree E J (evaluate_over_D ω)) hdom.nonneg hs
  have not_indep_x : ∀ y : Fin (2 * M ^ Fintype.card ι + 1) → ι → ℝ, (∀ i, Dual E L (y i)) →
      ∃ ξ : Fin (2 * M ^ Fintype.card ι + 1) → ℂ, ξ ≠ 0 ∧
        ∀ x ∈ W, ∑ i, ξ i * structure_morphism_data E (y i) θ x = 0 := by
    intro y hy
    exact nonarch_absval_prop ι E J _ (fun i => structure_morphism_data E (y i) θ) L N' ω W hN' h_intro_24
      (fun i => (hA1 ι E J).2.1 (y i) θ hθ.jet_implies) hW
      (implication_chain_4 ι E J θ k η L N' M ω y hθ hdom hN' h_intro_24 hω h_orthogonal_nilpotent h_extra_46 hM hy hineq)
  obtain ⟨a, ha⟩ := hdom.ne
  obtain ⟨δ, h_delta_nonneg_3, hδr, hδ⟩ :=
    denom_clearing ι E θ L W _ hθ.to_mvpolynomial.ad_L_anticommutes_with ⟨apply_group_element_at_index 2 a, dual_of_scaled_vector E L h_pow_le_n a, ha⟩ not_indep_x
  refine ⟨δ, h_delta_nonneg_3, ?_, hδ⟩
  have hle : δ ≤ 2 * M ^ Fintype.card ι := by omega
  calc (δ : ℝ) ≤ ((2 * M ^ Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast hle
    _ = 2 * (M : ℝ) ^ Fintype.card ι := by push_cast; ring
    _ ≤ _ := hbound

end bilinear_form_shift_operator

