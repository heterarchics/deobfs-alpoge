module

public import Proofs.bracket_norm_bounds
public import Proofs.pushforward_divergence_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting.independent_local_vanishing

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space

variable (A : matroid_structure_entropy_decomposition_determinant_3) {Γ Δ Θ tiling_type : Type}

private theorem indep_local_vanishing {Z : product_finite_type → Γ} {Z' : product_finite_type → Δ} (h : Indep Z Z') (hZ' : Loc Z') {y : A.M.F}
    (hy : y.step_mean = 0) (hfix : stabilizer_of_coloring Z y) : inner_product_form y (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant Z') = 0 := by
  have valuation_bound_submodule_2 : is_nonpositive_on_special_set (0 : A.M.F) := fun p _ => by simp
  have h' := (pythagorean_indep_families h (zero_norm_implies_special_property hy) valuation_bound_submodule_2 (by rw [op_zero_right]; exact zero_norm_implies_special_property hy) hfix (fixed_set_of_cocycle_nonempty_closed Z).1.zero
    (fixed_set_of_cocycle_nonempty_closed Z').1.zero (W_Z_satisfies_predicate (W := A.toadmissible_structure_entropy_decomposition_determinant) hZ')).2.1
  rw [op_zero_right, midpoint_zero_left, inner_zero_right_normed_cone_structure_3, zero_cone_shift_subtraction_properties, add_zero] at h'
  exact h'

theorem main_distance_bound_independent_local_vanishing {X₀ : product_finite_type → Γ} {D : product_finite_type → Δ} {B' : product_finite_type → Θ} {B'' : product_finite_type → tiling_type}
    (h_x_nonneg : Loc X₀) (hD : Loc D) (hB' : Loc B') (h_support_condition : Loc B'')
    (hi₁ : Indep (shifted_pair X₀ D) B') (hi₂ : Indep X₀ (shifted_pair B'' D))
    (hf₁ : measurable_wrt (shifted_pair B'' X₀) (shifted_pair B' X₀)) (hf₂ : measurable_wrt (shifted_pair B' X₀) (shifted_pair B'' X₀))
    {H₀ : ℝ} (h_mem_ideal : H X₀ ≤ H₀) (hH₁ : H B' ≤ H₀) (hH₂ : H B'' ≤ H₀)
    {x f : A.M.F} (hx₀ : x.step_mean = 0) (h_alpha_coord_eq : is_nonpositive_on_special_set x) (hx : stabilizer_of_coloring (shifted_pair X₀ D) x)
    (hf₀ : f.step_mean = 0) (hf : stabilizer_of_coloring (shifted_pair B'' D) f)
    {e₁ e' Λ : ℝ} (he₁ : 0 ≤ e₁) (coroot_commutes_with_other_e : 0 ≤ e') (hΛ : 1 ≤ Λ)
    (hd : dist (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ≤ e₁)
    (hfB : inner_product_form f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') ≤ e') :
    ∀ u : A.M.F, u.step_mean = 0 → stabilizer_of_coloring X₀ u →
      inner_product_form x u ≤ (e₁ + Real.sqrt (2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) +
        2 * e₁ * Real.sqrt H₀)) * norm_from_origin u := by
  intro u h_u0_le_u hu
  have h_h0_nonneg : 0 ≤ H₀ := le_trans (entropy_nonneg_of_random_variable X₀) h_mem_ideal
  have h_sqrt_pos : 0 ≤ Real.sqrt H₀ := Real.sqrt_nonneg _
  have hXD : Loc (shifted_pair X₀ D) := modular_update_probability.loc_pair_fst_snd h_x_nonneg hD Prod.mk
  have h_indep_34 : Indep X₀ B' := Indep.mono hi₁ (indep_left X₀ D) (indep_self B')
  have indep_b_double_prime : Indep B'' X₀ := Indep.mono (Indep.symm hi₂) (indep_left B'' D) (indep_self X₀)
  have hB'X : Indep B' X₀ := Indep.symm h_indep_34
  have shifted_pair_indep_6 : Indep (shifted_pair (shifted_pair X₀ D) X₀) B' :=
    Indep.mono hi₁ (fun ω ω' h => by simp only [shifted_pair, Prod.mk.injEq] at h ⊢; tauto) (indep_self B')
  have valuation_bound_submodule_2 : is_nonpositive_on_special_set (0 : A.M.F) := fun p _ => by simp
  have hPN : is_nonpositive_on_special_set (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) := loc_implies_of_construction h_x_nonneg
  have nonpos_on_special_set_3 : is_nonpositive_on_special_set (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') := loc_implies_of_construction h_support_condition
  have h_agreement : stabilizer_of_coloring (shifted_pair X₀ D) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) := stabilizer_of_coloring.mono (W_Z_satisfies_predicate h_x_nonneg) (indep_left X₀ D)
  have stabilizer_shifted_pair_2 : stabilizer_of_coloring (shifted_pair B'' D) (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') := stabilizer_of_coloring.mono (W_Z_satisfies_predicate h_support_condition) (indep_left B'' D)
  have hfN : is_nonpositive_on_special_set f := zero_norm_implies_special_property hf₀
  have h_nonpositive_conv : is_nonpositive_on_special_set (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') := zero_norm_implies_special_property (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, hf₀, nonpos_on_special_set_3.step_mean, add_zero])
  have h_mean_zero : is_nonpositive_on_special_set (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) := zero_norm_implies_special_property (by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, h_alpha_coord_eq.step_mean, hPN.step_mean, add_zero])
  have hfP : inner_product_form f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) = 0 := indep_local_vanishing A (Indep.symm hi₂) h_x_nonneg hf₀ hf
  have h_f_eq_enreal : kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' X₀) = kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'' ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀ := by
    rw [W_eq_of_mutual_equiv (W := A.toadmissible_structure_entropy_decomposition_determinant) hf₂ hf₁]; exact (indep_pair_map_add_and_orthogonal indep_b_double_prime).1
  have hswap : kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair X₀ B') = kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair B' X₀) :=
    W_eq_of_mutual_equiv (fun ω ω' h => by simp only [shifted_pair, Prod.mk.injEq] at h ⊢; tauto)
      (fun ω ω' h => by simp only [shifted_pair, Prod.mk.injEq] at h ⊢; tauto)
  have h_pythagorean := pythagorean_indep_families (Indep.symm hi₂) hfN nonpos_on_special_set_3 h_nonpositive_conv hf stabilizer_shifted_pair_2 (fixed_set_of_cocycle_nonempty_closed X₀).1.zero
    (W_Z_satisfies_predicate (W := A.toadmissible_structure_entropy_decomposition_determinant) h_x_nonneg)
  have h_lift_preserves_pair : inner_product_form f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant (shifted_pair X₀ B')) ≤ e' := by
    rw [hswap, h_f_eq_enreal]
    have h := h_pythagorean.2.1
    rw [op_zero_right, zero_cone_shift_subtraction_properties, add_zero] at h
    rw [h]; exact hfB
  have ideal_restriction_norm_bound : 0 ≤ inner_product_form f (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) + e' := by rw [hfP]; linarith
  have commutator_in_r := main_inequality_three_families A.toadmissible_structure_entropy_decomposition_determinant h_x_nonneg hB' hXD h_indep_34 shifted_pair_indep_6 hf₀ h_alpha_coord_eq hx hΛ coroot_commutes_with_other_e h_mem_ideal hH₁
    ((dist_comm _ _).trans_le hd) h_lift_preserves_pair ideal_restriction_norm_bound
  have h_pythagorean_independent := pythagorean_indep_families hi₁ h_alpha_coord_eq hPN h_mean_zero hx h_agreement (W_Z_satisfies_predicate (W := A.toadmissible_structure_entropy_decomposition_determinant) hB') (fixed_set_of_cocycle_nonempty_closed B').1.zero
  have h_y_exists_4 : inner_product_form (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) = inner_product_form x (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) := by
    have h := h_pythagorean_independent.2.1
    rw [op_zero_right, inner_zero_right_normed_cone_structure_3, add_zero] at h
    exact h
  have h_remaining_assumption : norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) ≤ Real.sqrt H₀ :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt (by rw [norm_sq_W_eq_H h_x_nonneg]; exact h_mem_ideal))
  have integer_primitive : inner_product_form (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) ≤ (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + e₁ * Real.sqrt H₀ := by
    have h1 := inner_lipschitz_in_second_arg (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
    have h2 : norm_from_origin (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) * dist (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ≤ Real.sqrt H₀ * e₁ :=
      mul_le_mul h_remaining_assumption ((dist_comm _ _).trans_le hd) dist_nonneg h_sqrt_pos
    have c1 := inner_symm_normed_cone_structure (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀)
    have c2 := inner_symm_normed_cone_structure (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀)
    linarith
  have h_final_property_2 : f ⊞₂ (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'' ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) = (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀ := by
    have h := h_pythagorean.2.2
    rw [op_zero_right, midpoint_zero_left] at h
    exact h
  have h_re_diff_le_norm := pushforward_distance_error_bounds.indep_pushforward_dist_bound A hB'X f
  rw [h_f_eq_enreal, h_final_property_2, hfP] at h_re_diff_le_norm
  have h_sq_le_mq_bound : dist ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) ^ 2 ≤ 2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + 2 * e₁ * Real.sqrt H₀ := by
    linarith
  have hdist : dist ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) ≤ Real.sqrt (2 * (2 * Λ * e' + H₀ / (2 * Λ) + e₁ * (1 + Λ) * Real.sqrt H₀) + 2 * e₁ * Real.sqrt H₀) :=
    le_trans (le_abs_self _) (Real.abs_le_sqrt h_sq_le_mq_bound)
  have prod_univ_four_inst := pythagorean_indep_families (Indep.symm hi₂) h_nonpositive_conv valuation_bound_submodule_2 (by rw [op_zero_right]; exact h_nonpositive_conv)
    ((fixed_set_of_cocycle_nonempty_closed (shifted_pair B'' D)).1.box _ hf _ stabilizer_shifted_pair_2) (fixed_set_of_cocycle_nonempty_closed (shifted_pair B'' D)).1.zero
    (W_Z_satisfies_predicate (W := A.toadmissible_structure_entropy_decomposition_determinant) h_x_nonneg) hu
  have hfu : inner_product_form ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) u = inner_product_form (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) u := by
    have h := prod_univ_four_inst.2.1
    rw [midpoint_zero_left, inner_zero_right_normed_cone_structure_3, zero_add] at h
    exact h
  have h_unipotent_radical_subgroup : inner_product_form u (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') = 0 := indep_local_vanishing A h_indep_34 hB' h_u0_le_u hu
  have c1 := additive_pairing u x (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B')
  have c2 := additive_pairing u (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀)
  have matrix_divisibility_implies_subspace_preservation := inner_lipschitz_in_second_arg u ((x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀)
  have avg_point_eq : dist ((x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) ≤ e₁ := by
    have h := op_lipschitz (x ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) (f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀)
    rw [dist_self, add_zero] at h
    linarith
  have four_element_fin_vector := inner_lipschitz_in_second_arg u ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀)
  have norm_sq_eq_3 := norm_nonneg_normed_cone_structure_3 u
  have linear_bound_coefficient := mul_le_mul_of_nonneg_left avg_point_eq norm_sq_eq_3
  have main_result_9 := mul_le_mul_of_nonneg_left hdist norm_sq_eq_3
  have main_classification_result := inner_symm_normed_cone_structure x u
  have secondary_classification_result := inner_symm_normed_cone_structure ((f ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant B'') ⊞₂ kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) u
  have combined_symplectic_specialization_result := inner_symm_normed_cone_structure (kernel_quotient_path_construction A.toadmissible_structure_entropy_decomposition_determinant X₀) u
  rw [add_mul]
  linarith

end spectral_character_approximation.jacobian_chart_compatibility_lifting.independent_local_vanishing
