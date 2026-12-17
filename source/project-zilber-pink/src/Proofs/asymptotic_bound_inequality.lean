module
public import Proofs.galois_twist_approximation
public import Proofs.norm_coverage_condition
public import Proofs.galois_approximation_props
public import Proofs.structured_family_convergence
public import Proofs.lattice_point_approx
public import Proofs.convergence_distance_bound
public import Proofs.height_decomposition
public import Proofs.bounded_orthogonality
public import Proofs.field_automorphism_bound
public import Proofs.isometry_distance_bounds_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_inequality_bound_main_existence_theorem {Y κ' υ d A bounded_commuting_family submodule_extension_structure orthogonal_pair_l e term_qobevq r_val bounded_degree_condition_witness_weighted_valuation : ℝ} (moller_character_formula : 0 ≤ d)
    (hd : d ^ 2 ≤ 2 * orthogonal_pair_l + 2 * (50 * e) * (bounded_commuting_family + submodule_extension_structure)) (hcap : Y ≤ κ' - υ + 0 + d * A + term_qobevq * bounded_commuting_family)
    (he0 : 0 ≤ e) (h_product_bound_3 : bounded_commuting_family + submodule_extension_structure ≤ 3 * r_val ^ 3 + r_val ^ 2) (hP : bounded_commuting_family ≤ 2 * r_val ^ 3 + r_val ^ 2)
    (hA : A ≤ r_val) (h_poly_coeff_nonneg : 0 ≤ A) (he : 100 * e * (3 * r_val ^ 3 + r_val ^ 2) ≤ bounded_degree_condition_witness_weighted_valuation)
    (val_one_implies_zero : term_qobevq * (2 * r_val ^ 3 + r_val ^ 2) ≤ bounded_degree_condition_witness_weighted_valuation) (weight_nonneg_x : 0 ≤ term_qobevq) :
    Y ≤ κ' - υ + r_val * √(2 * orthogonal_pair_l + bounded_degree_condition_witness_weighted_valuation) + bounded_degree_condition_witness_weighted_valuation := by
  have h1 : 2 * (50 * e) * (bounded_commuting_family + submodule_extension_structure) ≤ 100 * e * (3 * r_val ^ 3 + r_val ^ 2) := by
    have := mul_le_mul_of_nonneg_left h_product_bound_3 (by positivity : (0 : ℝ) ≤ 100 * e)
    linarith
  have hds : d ≤ √(2 * orthogonal_pair_l + bounded_degree_condition_witness_weighted_valuation) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 : d * A ≤ r_val * √(2 * orthogonal_pair_l + bounded_degree_condition_witness_weighted_valuation) := by
    calc d * A ≤ √(2 * orthogonal_pair_l + bounded_degree_condition_witness_weighted_valuation) * r_val := mul_le_mul hds hA h_poly_coeff_nonneg (Real.sqrt_nonneg _)
      _ = r_val * √(2 * orthogonal_pair_l + bounded_degree_condition_witness_weighted_valuation) := mul_comm _ _
  have h3 : term_qobevq * bounded_commuting_family ≤ bounded_degree_condition_witness_weighted_valuation := le_trans (mul_le_mul_of_nonneg_left hP weight_nonneg_x) val_one_implies_zero
  linarith

theorem lift_concat (hH : uniform_nonempty_property L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (r_val : ℝ) (σ : L ≃ₐ[ℚ] L) (p : transcendental_witness L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : field_data_structure_main_existence_theorem w c cF sc g r_val σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (algebraic_closure_Q_in_C : ν → ℕ) [∀ γ, NeZero (algebraic_closure_Q_in_C γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (delta_mul_preserves_relation : ℝ) (Λ : w.compatible_family_truncated_gauge_approximation sc ν algebraic_closure_Q_in_C a delta_mul_preserves_relation), delta_mul_preserves_relation ≤ (sc.T ^ 5)⁻¹ →
      K.bounded_family_condition algebraic_closure_Q_in_C a → (Fintype.card ν : ℝ) ≤ r_val ^ 4 →
    ∀ X : ∀ γ, saturation_set → uniform_ball w.D (algebraic_closure_Q_in_C γ), proper_analytic_action_data (fun o γ => X γ o) → p_adic_norm_formula (Λ.scaled_y0 X) ^ 2 ≤ r_val ^ 6 →
    ∀ (pos : κ → ν), Function.Injective pos → ∀ (hpos : K.U.good_sequence_properties fun α => algebraic_closure_Q_in_C (pos α)),
    ∀ (ω : ℕ) [NeZero ω] (W : κ → saturation_set → uniform_ball w.D ω),
      proper_analytic_action_data (fun o => ((fun γ => X γ o), (fun α => W α o))) → prime_ideal_degree p ∣ ω →
      (∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * algebraic_closure_Q_in_C (pos α) / 4) →
    ∀ u : (w.A.res p.1.P).M.F,
      (u = 0 ∨ u = w.field_map p (K.U.combine_2 (fun α => algebraic_closure_Q_in_C (pos α)) hpos fun α => X (pos α))) →
    ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) → ∀ orthogonal_pair_l υ : ℝ, 0 ≤ orthogonal_pair_l →
      fin_sum_inclusion (w.field_map p (Λ.scaled_y0 X)) u ≤ fin_sum_inclusion u (w.field_map p (Λ.scaled_y0 (extend_family_by_positions w X pos W))) + orthogonal_pair_l →
      υ ≤ fin_sum_inclusion u (res_weighted_sum w p X pos t) →
      fin_sum_inclusion (w.field_map p (Λ.scaled_y0 X)) (res_weighted_sum w p X pos t) ≤
        ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ +
          r_val * √(2 * orthogonal_pair_l + sc.T ^ (-10 : ℤ)) + sc.T ^ (-10 : ℤ) := by
  obtain ⟨c₁, h₁⟩ := field_structure_main_convergence.lattice_point_approximation_main hH
  obtain ⟨c₂, h₂⟩ := field_structure_main_convergence.main_convergence_theorem_field_structure_main_convergence hH
  obtain ⟨c₃, h₃⟩ := field_structure_main_convergence.field_automorphism_bound (L := L)
  refine ⟨max 1000 (max c₁ (max c₂ c₃)), le_max_left _ _, ?_⟩
  intro c hc cF hcF w sc g r_val σ p κ _ _ K ν _ _ algebraic_closure_Q_in_C _ a delta_mul_preserves_relation Λ h_special_eigvec_2 h_theta_param hν X hX hΦ pos hinj hpos ω _ W h_ratio_le primrec_snd_property
    h_gamma_cond u hu t ht orthogonal_pair_l υ h_basic_proj h_y_le_u_sq ratio_eq_first_third
  have hG : field_structure_main_convergence.field_structure_predicates K algebraic_closure_Q_in_C a Λ X pos ω W := ⟨h_special_eigvec_2, h_theta_param, hν, hX, hΦ, hinj, h_ratio_le, primrec_snd_property, h_gamma_cond⟩
  obtain ⟨k, fast_growth_property, global_growth_estimate, hk, local_witness, hBX, h_wronskian_vanish, h_remaining_hyp, h_galois_stab⟩ := field_structure_main_convergence.existence_of_structured_family_field_structure_main_convergence hG
  obtain ⟨primitive_recursive_primitive_recursive_approximation_3, h_nonzero_7, hdy, aeval_eqns_zero, h_dist, h_c_exists_2⟩ :=
    h₁ c (by omega) cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X pos ω W hG k fast_growth_property global_growth_estimate hk local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab
  obtain ⟨huF, huf_bound, hdu, huX, h_cont_diff_6, h_product_bound_7⟩ :=
    h₂ c (by omega) cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X pos ω W hG k fast_growth_property global_growth_estimate hk local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab hpos u hu
  obtain ⟨hFn, han, he, third_component_5⟩ :=
    h₃ c (by omega) cF hcF w sc g r_val σ p κ K ν algebraic_closure_Q_in_C a delta_mul_preserves_relation Λ X pos ω W hG global_growth_estimate h_wronskian_vanish t ht
  obtain ⟨squared_polynomial_bound, scaled_height, C, index_membership_2, hC, hκ, h_orthogonal_scaled, h_height_bound_14, term_mrdlpp, hFa⟩ := field_structure_main_convergence.main_height_bound_with_decomposition hG hk local_witness hBX h_wronskian_vanish h_remaining_hyp h_galois_stab t ht
  have hg : Isometry (fun z : (w.A.res p.1.P).M.F => k • z) := isometry_smul _ k
  have height_product_bound_height_invariance_and_dependence : ∀ x x' : (w.A.res p.1.P).M.F, k • (x ⊞₂ x') = k • x ⊞₂ k • x' := fun x x' => by
    simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action _ k x x'
  have h0 : k • (0 : (w.A.res p.1.P).M.F) = 0 := by
    simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact admissible_structure_entropy_decomposition_determinant.action_fixes_zero _ k
  have h_top_bounded := field_structure_main_convergence.top_is_bounded (w.A.res p.1.P) global_growth_estimate
  have top_is_bounded_2 := field_structure_main_convergence.top_is_bounded (w.A.res p.1.P) fast_growth_property
  have h_height_bound_35 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate (global_growth_estimate.top (w.A.res p.1.P)) (global_growth_estimate.neg_2 (w.A.res p.1.P)) 0 := by
    rw [h_top_bounded.bilinear_form_tau_equivalence]; simp
  have orthogonal_pair : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (0 : (w.A.res p.1.P).M.F) 0 := by unfold step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair; simp
  have h_action_2 : fin_sum_inclusion (w.field_map p (Λ.scaled_y0 X)) u ≤ fin_sum_inclusion u (k • w.field_map p (Λ.scaled_y0 X)) + orthogonal_pair_l := by rw [aeval_eqns_zero]; exact h_y_le_u_sq
  have hdist := main_existence_theorem.isometry_distance_bound (fun z => k • z) hg height_product_bound_height_invariance_and_dependence h0 h_top_bounded primitive_recursive_primitive_recursive_approximation_3 huF squared_polynomial_bound h_nonzero_7 huf_bound hdy hdu h_action_2
  have h_orthogonal_all_levels_2 := field_structure_main_convergence.bounded_set_closed_under_addition _ fast_growth_property (field_structure_main_convergence.bounded_set_closed_under_addition _ fast_growth_property h_dist huX) h_height_bound_14
  have hC' : scaled_height ⊞₂ C = 0 ⊞₂ global_growth_estimate.top (w.A.res p.1.P) := by rw [midpoint_zero_left]; exact hC
  have hcap := main_existence_theorem.isometry_inner_product_bound (fun z => k • z) hg height_product_bound_height_invariance_and_dependence h0 (H := 0) (υ := υ) h_top_bounded primitive_recursive_primitive_recursive_approximation_3 huF squared_polynomial_bound top_is_bounded_2 h_orthogonal_all_levels_2 h_orthogonal_scaled
    term_mrdlpp hC' h_height_bound_35 orthogonal_pair hFa (h_c_exists_2 C index_membership_2) (h_cont_diff_6 C index_membership_2) (by simp) (by simp) h_nonzero_7.le huf_bound.le hκ (by simp) ratio_eq_first_third
  have h_hundred_le : (0 : ℝ) ≤ r_val := by linarith [K.h_lower_bound_17]
  have h_recursion_snd : p_adic_norm_formula (w.field_map p (Λ.scaled_y0 X)) ≤ r_val ^ 3 := by
    rw [(w.map_preserves_lattice_configuration_box_element_3 p (Λ.scaled_y0 X)).2]
    have k_nonneg : 0 ≤ p_adic_norm_formula (Λ.scaled_y0 X) := by simp [p_adic_norm_formula]
    exact (pow_le_pow_iff_left₀ k_nonneg (by positivity) two_ne_zero).1 (by rw [← pow_mul]; simpa using hΦ)
  have nb : ∀ x y : (w.A.res p.1.P).M.F, p_adic_norm_formula (x ⊞₂ y) ≤ p_adic_norm_formula x + p_adic_norm_formula y := fun x y => by
    have h := dist_triangle (x ⊞₂ y) x 0
    rw [dist_comm (x ⊞₂ y) x, dist_op_right] at h
    have e1 : p_adic_norm_formula (x ⊞₂ y) = dist (x ⊞₂ y) 0 := rfl
    have e2 : p_adic_norm_formula x = dist x 0 := rfl
    linarith
  have hP1 := nb (w.field_map p (Λ.scaled_y0 X) ⊞₂ u) (global_growth_estimate.top (w.A.res p.1.P))
  have hP2 := nb (w.field_map p (Λ.scaled_y0 X)) u
  have he0 : 0 ≤ sc.e := by linarith [dist_nonneg.trans hdy]
  have weight_nonneg_x : 0 ≤ (Fintype.card κ : ℝ) * (2 * mutual_info_fano_fintype (sc.τ / 4) sc.T) := by unfold mutual_info_fano_fintype; positivity
  have h_norm_nonneg_4 : 0 ≤ p_adic_norm_formula u := by simp [p_adic_norm_formula]
  exact main_inequality_bound_main_existence_theorem dist_nonneg hdist hcap he0 (by nlinarith) (by nlinarith) han (by simp [p_adic_norm_formula]) he third_component_5 weight_nonneg_x

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
