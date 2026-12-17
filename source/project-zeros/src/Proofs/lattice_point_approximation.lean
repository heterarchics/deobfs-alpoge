module

public import Proofs.diophantine_approximation_stability
public import Proofs.uniform_random_extension
public import Proofs.approximation_distance_bound
public import Proofs.diophantine_distance_bound
public import Proofs.approximation_distance_bound_8
public import Proofs.negation_lifting_invariance

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.lattice_point_approximation_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem approximate_lattice_point_counting_bound : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : bounded_measurable_function L) (b : ι → bounded_measurable_function L)
      (X : product_finite_type → vec_mod_q E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : product_finite_type → vec_mod_q E.w.D (E.P ^ e))
      (H : product_finite_type → vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → product_finite_type → vec_mod_q E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e) → E.parameter_size_constraints_complexity_degree_bounds m s₀ (E.P ^ e * E.Υ ^ 2) → E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.parameter_size_constraints_complexity_degree_bounds m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.parameter_size_constraints_complexity_degree_bounds m (b z) (E.P ^ e)) →
      E.closeness_condition m r (E.Z ^ k')⁻¹ s₀ → E.closeness_condition m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.closeness_condition m r (E.Z ^ k')⁻¹ (b z)) →
      E.good_norm_condition m r (E.P ^ e) → E.good_norm_condition m r (E.P ^ e * E.Υ ^ 4) →
      uniform_random_variable (fun ω => (X ω, Y ω, H ω, fun z => T z ω)) →
      dist (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q X Y) ⊞₂ E.ℛ.sieve_map_definition s₀ _ Y ⊞₂ E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T))
          (E.S.residual_map (E.ℛ.sieve_map_definition s₁ _ (E.add_mod_q (E.lift_mod_n r Y H (E.P ^ e * E.Υ ^ 4)) X) ⊞₂ E.ℛ.sieve_map_definition s₀ _ X ⊞₂
        E.product_construction_diophantine_approximation_main_10 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨ceiling_quotient_formula, c1, h1⟩ := approximation_distance_bounds_2.approximation_distance_bound_approximation_distance_bounds_3_2 (L := L) κ (k + 1)
  obtain ⟨degree_formula_local_embedding_approximation, c2, h2⟩ := approximation_distance_bounds_2.diophantine_approximation_distance_bound (L := L) κ (k + 1)
  obtain ⟨unit_shift_lemma, matrix_divisibility_implies_subspace_preservation, h3⟩ := approximation_distance_bounds_2.approximation_distance_bound_approximation_distance_bounds_3_3 (L := L) κ (k + 1)
  obtain ⟨pair_four_eq_neg_2, four_element_fin_vector, h4⟩ := approximation_distance_bounds_2.distance_bound_with_parameters (L := L) κ (k + 1)
  refine ⟨max (max ceiling_quotient_formula degree_formula_local_embedding_approximation) (max unit_shift_lemma pair_four_eq_neg_2), max (max c1 c2) (max matrix_divisibility_implies_subspace_preservation four_element_fin_vector), ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H T hι hr hasFDeriv_re_of_hasDerivAt hs rational_in_zmultiples_implies_zero h_equiv_eq hf1 main_hypothesis hfb r_nonneg hR1 hRb hS hS' hU
  have h_z_nonneg : 0 < E.Z := by linarith [E.lower_bound_z]
  have jac_det_field : (1 : ℝ) ≤ E.Z := by linarith [E.lower_bound_z]
  have h_has_fderiv_2 : ∀ {j : ℕ}, j ≤ max (max ceiling_quotient_formula degree_formula_local_embedding_approximation) (max unit_shift_lemma pair_four_eq_neg_2) → ∀ {a : bounded_measurable_function L},
      E.closeness_condition m r (E.Z ^ (max (max ceiling_quotient_formula degree_formula_local_embedding_approximation) (max unit_shift_lemma pair_four_eq_neg_2)))⁻¹ a → E.closeness_condition m r (E.Z ^ j)⁻¹ a :=
    fun hj _ ha => main_structure_spectral_character_approximation.closeness_condition.mono le_rfl le_rfl
      (inv_anti₀ (pow_pos h_z_nonneg _) (pow_le_pow_right₀ jac_det_field hj)) ha
  obtain ⟨H', hU'⟩ := approximation_distance_bounds_2.extension_of_property (Θ := vec_mod_q E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) _ hU
  have e1 := h1 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr hasFDeriv_re_of_hasDerivAt hs rational_in_zmultiples_implies_zero h_equiv_eq hf1 main_hypothesis hfb (h_has_fderiv_2 (by simp) r_nonneg) (h_has_fderiv_2 (by simp) hR1)
    (fun z => h_has_fderiv_2 (by simp) (hRb z)) hS hS' hU'
  have e2 := h2 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr hasFDeriv_re_of_hasDerivAt hs rational_in_zmultiples_implies_zero h_equiv_eq hf1 main_hypothesis hfb (h_has_fderiv_2 (by simp) r_nonneg) (h_has_fderiv_2 (by simp) hR1)
    (fun z => h_has_fderiv_2 (by simp) (hRb z)) hS hS' hU'
  have eval_rename_sum_inr_eq_aeval_map := h3 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr hasFDeriv_re_of_hasDerivAt hs rational_in_zmultiples_implies_zero h_equiv_eq hf1 main_hypothesis hfb (h_has_fderiv_2 (by simp) r_nonneg) (h_has_fderiv_2 (by simp) hR1)
    (fun z => h_has_fderiv_2 (by simp) (hRb z)) hS hS' hU'
  have bounded_rational_projection_from_linear_map := h4 E (hE.mono (by simp)) m r e s₀ s₁ b X Y H H' T hι hr hasFDeriv_re_of_hasDerivAt hs rational_in_zmultiples_implies_zero h_equiv_eq hf1 main_hypothesis hfb (h_has_fderiv_2 (by simp) r_nonneg) (h_has_fderiv_2 (by simp) hR1)
    (fun z => h_has_fderiv_2 (by simp) (hRb z)) hS hS' hU'
  have h_set_eq_2 : 4 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h4 : 4 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_z_nonneg]
      linarith [E.lower_bound_z]
    have hk : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg h_z_nonneg.le _)
    nlinarith
  have t1 := (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add e1 e2) eval_rename_sum_inr_eq_aeval_map)
  have t2 := (dist_triangle _ _ _).trans (add_le_add t1 bounded_rational_projection_from_linear_map)
  refine t2.trans ?_
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation.lattice_point_approximation_bounds

end
