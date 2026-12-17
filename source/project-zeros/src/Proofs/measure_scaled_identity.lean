module

public import Proofs.weight_function_defs

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

open scoped NNReal BigOperators
open MeasureTheory

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_construction_property_preservation

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem divisor_measure_support : ∀ᵐ μ ∂(inverse_measure_on_Ico p), μ ∈ Set.Ico (1 : ℝ) p := by
  unfold inverse_measure_on_Ico
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ico)

private theorem integrable_product_sign_function {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ B) (hgB : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ B) :
    Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ : ℝ)) (inverse_measure_on_Ico p) := by
  obtain ⟨cross_coefficient_bilinear_form, hBf⟩ := hfB
  obtain ⟨derivation_wronskian_galois_invariance, hBg⟩ := hgB
  have coeff_lift_surjective : Measurable (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) := hf.indicator additive_combinatorics_sieve.Cone.cone_set_is_measurable
  have entropy_bound_m : Measurable (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) := hg.indicator additive_combinatorics_sieve.Cone.cone_set_is_measurable
  refine Integrable.of_bound (coeff_lift_surjective.coe_nnreal_real.mul entropy_bound_m.coe_nnreal_real).aestronglyMeasurable
    ((cross_coefficient_bilinear_form : ℝ) * derivation_wronskian_galois_invariance) ?_
  filter_upwards [divisor_measure_support (p := p)] with μ hμ
  have h1 : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ ≤ cross_coefficient_bilinear_form := by
    unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
    exact (Set.indicator_le_self _ _ μ).trans (hBf μ hμ)
  have h2 : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g μ ≤ derivation_wronskian_galois_invariance := by
    unfold additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps
    exact (Set.indicator_le_self _ _ μ).trans (hBg μ hμ)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact_mod_cast mul_le_mul' h1 h2

private theorem sum_E_formula (r : ℕ) : ∑ i : Fin (r + 1), cone_evaluation_bounds.density_x r i = 0 := by
  have h2 : (∑ i : Fin (r + 1), ((i : ℕ) : ℝ)) * 2 = ((r : ℝ) + 1) * r := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)) (r + 1)]
    have h := Finset.sum_range_id_mul_two (r + 1)
    rw [Nat.add_sub_cancel] at h
    have h' := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at h'
    linarith
  simp only [cone_evaluation_bounds.density_x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  linarith

theorem triple_scaled_identity {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0}
    (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b) (hc : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ open_interval_one_to_p p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) :
    3 * cone_pairing_sum p n (a • weight_function_linear r b c) ((3 * a) • weight_function_adjusted r a b c) - weighted_cone_sum_cone_evaluation_bounds_3 p n ((3 * a) • weight_function_adjusted r a b c) =
      cone_pairing_sum p n ((3 * a) • weight_function_adjusted r a b c) ((3 * a) • weight_function_adjusted r a b c) := by
  set K := a • weight_function_linear r b c with hK
  set modular_forms_units_bounds := (3 * a) • weight_function_adjusted r a b c with remainder_containment
  obtain ⟨main_result_assembled_ultrametric_germ_davenport, ⟨q_expansion_image_ball, h_extra_bound_3⟩, -, -⟩ := hb
  obtain ⟨preservation, ⟨centralizer_extension, hBc⟩, -, -⟩ := hc
  set t : Fin (r + 1) → ℝ → ℝ≥0 := fun i μ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * cone_evaluation_bounds.density_x r i).toNNReal with ht
  have k_expand_eq : ∀ i j μ, K i j μ = a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ) := fun _ _ _ => rfl
  have modular_units_formula : ∀ i j μ, modular_forms_units_bounds i j μ = 3 * a * (c j μ + t i μ * b j μ) := fun _ _ _ => rfl
  have tm : ∀ i, Continuous (t i) := fun i => by simp only [ht]; fun_prop
  have auxiliary_expr_a23 : ∀ i, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, t i μ ≤ B := fun i => by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := (p : ℝ))).bddAbove_image (tm i).continuousOn
    exact ⟨B, fun μ hμ => hB ⟨μ, Set.Ico_subset_Icc_self hμ, rfl⟩⟩
  have scaled_map_function : ∀ i j, Measurable (K i j) := fun i j => by
    have e : K i j = fun μ => a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ) := funext (k_expand_eq i j)
    rw [e]
    exact measurable_const.mul ((measurable_const.mul (main_result_assembled_ultrametric_germ_davenport j)).add (preservation j))
  have zero_count_bound_zero_count_main : ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, K i j μ ≤ B := fun i j =>
    ⟨a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * q_expansion_image_ball + centralizer_extension), fun μ _ => by
      rw [k_expand_eq]
      gcongr
      · exact h_extra_bound_3 j μ
      · exact hBc j μ⟩
  have h_measurable_units : ∀ i j, Measurable (modular_forms_units_bounds i j) := fun i j => by
    have e : modular_forms_units_bounds i j = fun μ => 3 * a * (c j μ + t i μ * b j μ) := funext (modular_units_formula i j)
    rw [e]
    exact measurable_const.mul ((preservation j).add ((tm i).measurable.mul (main_result_assembled_ultrametric_germ_davenport j)))
  have h_modular_bound : ∀ i j, ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, modular_forms_units_bounds i j μ ≤ B := fun i j => by
    obtain ⟨nested_bool_fin_sum_type, hBt⟩ := auxiliary_expr_a23 i
    exact ⟨3 * a * (centralizer_extension + nested_bool_fin_sum_type * q_expansion_image_ball), fun μ hμ => by
      rw [modular_units_formula]
      gcongr
      · exact hBc j μ
      · exact hBt μ hμ
      · exact h_extra_bound_3 j μ⟩
  have equiv_gamma_in_lie_algebra : Measurable fun μ : ℝ => μ.toNNReal := measurable_real_toNNReal
  have h_spec_map_eq : ∃ B : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, (fun μ : ℝ => μ.toNNReal) μ ≤ B :=
    ⟨(p : ℝ).toNNReal, fun μ hμ => Real.toNNReal_le_toNNReal hμ.2.le⟩
  have h_integrable_12 : ∀ i j, Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j) μ : ℝ)) (inverse_measure_on_Ico p) :=
    fun i j => integrable_product_sign_function (scaled_map_function i j) (h_measurable_units i j) (zero_count_bound_zero_count_main i j) (h_modular_bound i j)
  have integrable_step : ∀ i j, Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j) μ : ℝ) *
      (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => μ.toNNReal) μ : ℝ)) (inverse_measure_on_Ico p) :=
    fun i j => integrable_product_sign_function (h_measurable_units i j) equiv_gamma_in_lie_algebra (h_modular_bound i j) h_spec_map_eq
  have h_integrable_sq_2 : ∀ i j, Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j) μ : ℝ)) (inverse_measure_on_Ico p) :=
    fun i j => integrable_product_sign_function (h_measurable_units i j) (h_measurable_units i j) (h_modular_bound i j) (h_modular_bound i j)
  have existence_special_eigenvector : ∀ j μ, ∑ i : Fin (r + 1), (3 * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j) μ : ℝ)) -
      2 * (cone_evaluation_bounds.density_x r i * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) =
      ∑ i : Fin (r + 1), (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j) μ : ℝ) := by
    intro j μ
    by_cases hm : μ ∈ open_interval_one_to_p p
    swap
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hm]
    simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hm]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    rcases hb01 j μ with h0 | h1
    · rw [Finset.sum_congr rfl (g := fun i => (-(6 * (a : ℝ) * (c j μ : ℝ) * ((μ.toNNReal : ℝ≥0) : ℝ))) * cone_evaluation_bounds.density_x r i)
        (fun i _ => by
          simp only [k_expand_eq, modular_units_formula, h0, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat,
            NNReal.coe_zero]
          ring), ← Finset.mul_sum, sum_E_formula, mul_zero]
    · obtain ⟨-, h_valuation_eq_2, mu_factor⟩ := hbs j μ (by rw [h1]; exact one_ne_zero)
      have ha' : (0 : ℝ) < a := NNReal.coe_pos.2 ha
      have hμ0 : 0 ≤ μ := ha'.le.trans h_valuation_eq_2
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.1 i.2
      have hic : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast hi
      have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      have rho_cont_diff : -((r : ℝ) / 2) ≤ cone_evaluation_bounds.density_x r i := by simp only [cone_evaluation_bounds.density_x]; linarith
      have transition_matrix_existence : 0 ≤ 1 - 2 * μ / (3 * a) := by
        rw [sub_nonneg, div_le_one (by positivity)]
        linarith
      have from_membership : 1 - 2 * μ / (3 * a) ≤ 1 := by
        have : 0 ≤ 2 * μ / (3 * a) := by positivity
        linarith
      have hnn : 0 ≤ (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * cone_evaluation_bounds.density_x r i := by
        nlinarith [mul_nonneg transition_matrix_existence (show 0 ≤ cone_evaluation_bounds.density_x r i + (r : ℝ) / 2 by linarith),
          mul_nonneg (sub_nonneg.2 from_membership) (show (0 : ℝ) ≤ r by positivity)]
      have hk : 3 * (a : ℝ) * (1 - 2 * μ / (3 * a)) = 3 * a - 2 * μ := by
        field_simp
      simp only [k_expand_eq, modular_units_formula, ht, h1, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_ofNat,
        NNReal.coe_one, Real.coe_toNNReal _ hnn, Real.coe_toNNReal _ hμ0, Nat.cast_sub hi]
      simp only [cone_evaluation_bounds.density_x] at hk ⊢
      linear_combination (-(3 * (a : ℝ) * ((c j μ : ℝ) + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) *
        ((r : ℝ) / 2 - ((i : ℕ) : ℝ))) * 1)) * ((r : ℝ) / 2 - ((i : ℕ) : ℝ))) * hk
  have hL : 3 * cone_pairing_sum p n K modular_forms_units_bounds - weighted_cone_sum_cone_evaluation_bounds_3 p n modular_forms_units_bounds = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (3 * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j) μ : ℝ)) -
      2 * (cone_evaluation_bounds.density_x r i * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂inverse_measure_on_Ico p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1),
        (3 * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j) μ : ℝ)) -
        2 * (cone_evaluation_bounds.density_x r i * ((additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ : ℝ => μ.toNNReal) μ : ℝ)))) ∂inverse_measure_on_Ico p =
        ∑ i : Fin (r + 1), (3 * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (K i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j)) -
          2 * (cone_evaluation_bounds.density_x r i * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ : ℝ => μ.toNNReal))) := fun j => by
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_sub ((h_integrable_12 i j).const_mul 3) (((integrable_step i j).const_mul (cone_evaluation_bounds.density_x r i)).const_mul 2),
          integral_const_mul, integral_const_mul, integral_const_mul]
        rfl
      · intro i _
        exact ((h_integrable_12 i j).const_mul 3).sub (((integrable_step i j).const_mul (cone_evaluation_bounds.density_x r i)).const_mul 2)
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    unfold cone_pairing_sum weighted_cone_sum_cone_evaluation_bounds_3 additive_combinatorics_sieve.Cone.cross_sum_p_adic
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
  have hR : cone_pairing_sum p n modular_forms_units_bounds modular_forms_units_bounds = ∑ j ∈ Finset.range n, ∫ μ, ∑ i : Fin (r + 1),
      (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j) μ : ℝ) ∂inverse_measure_on_Ico p := by
    have e : ∀ j, ∫ μ, ∑ i : Fin (r + 1), (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j) μ : ℝ) * (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j) μ : ℝ) ∂inverse_measure_on_Ico p =
        ∑ i : Fin (r + 1), inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (modular_forms_units_bounds i j)) := fun j => by
      rw [integral_finsetSum]
      · rfl
      · intro i _
        exact h_integrable_sq_2 i j
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
    rfl
  rw [hL, hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun μ => existence_special_eigenvector j μ)

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.scaled_construction_property_preservation
