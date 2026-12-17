module
public import Proofs.galois_field_major_prop
public import Proofs.field_sieve_reduction_map
public import Proofs.bounded_sum_collapse
public import Proofs.sieve_distance_bounds
public import Proofs.analytic_bound_rational
public import Proofs.rational_expression_bound
public import Proofs.additive_sieve_inequalities
public import Proofs.projection_module_properties
public import Proofs.rational_approximation_bound_2
public import Proofs.matrix_voja_tower_bounds
public import Proofs.measure_house_bounds
public import Proofs.rational_log_inequality
public import Proofs.matrix_family_counting_bound
public import Proofs.measure_lattice_good_pair
public import Proofs.energy_quadratic_form_bounds
public import Proofs.matrix_family_finite_step
public import Proofs.step_projection_volume
public import Proofs.diophantine_approx_matrices
public import Proofs.step_function_lipschitz_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

set_option maxHeartbeats 800000 in
theorem field_galois_rat_approximation (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (S G AuxiliaryDataStructure l B e R₀ : ℝ) (k q₀ q' Q : ℕ)
    [NeZero q₀] [NeZero q'] (f : ℝ → ℝ≥0) (X : saturation_set → uniform_ball w.D q₀) (Y : saturation_set → uniform_ball w.D q') (y : w.W.M.F)
    (f₀ : Nat.Primes → ℝ),
    w.ultrafilter_growth_data ω S G → w.supported_by_K_only ≤ AuxiliaryDataStructure → 2 ≤ AuxiliaryDataStructure → AuxiliaryDataStructure ^ c ≤ S → Real.log S ≤ AuxiliaryDataStructure → (∀ P ∈ ω.S, Real.log P ≤ AuxiliaryDataStructure) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ AuxiliaryDataStructure ^ 2 → 1 ≤ Q → Real.log Q ≤ S ^ (1 / 4 : ℝ) →
    B ≤ l * S → e ≤ 2 * S ^ (-(1 / 2) : ℝ) →
    proper_analytic_action_data (pair_height_add X Y) → w.IsRat y R₀ B → R₀ ≤ 100 * AuxiliaryDataStructure ^ 2 → (∀ P, 0 ≤ f₀ P) → ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e →
    (∀ P ∈ ω.S, ∀ E : saturation_set → ZMod ((P : ℕ) ^ 1), w.good_reduction_condition_field_sieve_construction P 1 (delta_i S) E (w.twisted_module_map β X) →
      dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.convolution_decomposition_under_partition P (fun μ => f μ / l.toNNReal) (distribution_concentration_property (P : ℕ) 0 ∘ E)) ≤ f₀ P) →
    (∀ P ∈ ω.S, ∃ E E₀ : saturation_set → ZMod ((P : ℕ) ^ 1), proper_analytic_action_data (pair_height_add E E₀) ∧
      ∀ v : ℕ, v < k → w.good_reduction_condition_field_sieve_construction P 1 (delta_i S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (w.twisted_module_map β (w.elementary_row_map β X fun o => -(v : 𝓞 L) * w.twisted_module_map β Y o))) →
    ∃ (u : w.W.M.F) (g : Nat.Primes → ℝ),
      w.IsRat u (S ^ 7)
        (B + Real.log Q * (2 * (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * AuxiliaryDataStructure ^ c) ∧
      (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e + 7 / S ∧
      ω.weight_exception_sum_bound (S ^ 9)⁻¹ fun P => ∀ E E₀ : saturation_set → ZMod ((P : ℕ) ^ 1), proper_analytic_action_data (pair_height_add E E₀) →
        (∀ v : ℕ, v < k → w.good_reduction_condition_field_sieve_construction P 1 (delta_i S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
          (w.twisted_module_map β (w.elementary_row_map β X fun o => -(v : 𝓞 L) * w.twisted_module_map β Y o))) →
        dist (w.truncated_composition_in_kernel P u) (w.omega_is_good.convolution_decomposition_under_partition P (fun μ => upper_bound_function_additive_combinatorics_sieve k f μ / l.toNNReal) (distribution_concentration_property (P : ℕ) 0 ∘ E) ⊞₂
          w.omega_is_good.convolution_decomposition_under_partition P (fun μ => (f μ - upper_bound_function_additive_combinatorics_sieve k f μ) / l.toNNReal) (distribution_concentration_property (P : ℕ) 0 ∘ E₀)) ≤ g P + (S ^ 2)⁻¹ := by
  refine ⟨42, ?_⟩
  intro w ω β S G AuxiliaryDataStructure l B e R₀ k q₀ q' Q _ _ f X Y y f₀ hreg supported_by_k_3 hL2 hLc h_log_le_4 log_witness_bound h_tower_2 linear_le_tower hfm hfl hfμ bilinear_form_sub_left hPl
    k_at_least_three algebra_map_mem_2 h_q_plus_one_bound h_log_eq hB he hXY hy hR₀ hf₀ h_rat_bound_3 h_rat_bound_2 h_lift_preserves_pair
  have h_upper_tail_sup_2 : additive_combinatorics_sieve.ultrafilter_growth_data ω S G := hreg.1
  have hω : w.monotone_predicate_le ω := hreg.2.1
  have hS : 100 ≤ S := h_upper_tail_sup_2.1
  have h_s_upper_bound : S ^ 50 ≤ G := h_upper_tail_sup_2.2.1
  have hΛ : G ^ 1000 ≤ ω.Λ := h_upper_tail_sup_2.2.2.2
  have h_support_bound_3 : w.supported_by_K_only ^ 10 ≤ S := hreg.2.2
  have h_pow_le_s_5 : AuxiliaryDataStructure ^ 40 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hLc
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_ge_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have kernel_nonzero : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.gaussian_sum_one_dim_bound
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := kernel_nonzero
  have l_ne_one : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) h_tower_2
  have h_last_bound_4 : 0 < l := by linarith
  have h_log_le_self : Real.log l ≤ AuxiliaryDataStructure := by
    have h1 := hPl P₀ hP₀
    have h2 := log_witness_bound P₀ hP₀
    have h3 : l ≤ (P₀ : ℝ) := by nlinarith
    have := Real.log_le_log h_last_bound_4 h3
    linarith
  have from_membership : 1 ≤ k := by omega
  have h_k_le_d : (3 : ℝ) ≤ k := by exact_mod_cast k_at_least_three
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast h_q_plus_one_bound
  obtain ⟨z, N, h_approx_10, hzint, hN, h_unit_cond, h_fixed_point, h_extra_45⟩ := approximate_rational_scalar_multiple w hy l_ne_one
  set R : ℕ := N + 1 with r_def
  have h_coord_2 : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R := by
    refine ⟨hzint.1, ?_, ?_⟩
    · apply top_unique
      rw [← hzint.2.1]
      exact z.anti (by simp only [r_def]; push_cast; linarith)
    · apply le_antisymm _ bot_le
      rw [← hzint.2.2]
      exact z.anti (by simp only [r_def]; push_cast; linarith)
  have hR1 : (1 : ℝ) ≤ R := by simp [r_def]
  have h_eventually_bound : (R : ℝ) ≤ 100 * l * AuxiliaryDataStructure ^ 2 + 4 := by
    have : (R : ℝ) = N + 1 := by simp [r_def]
    nlinarith
  choose g h_g_le_x h_fiberwise_renaming using fun v : Fin k => exists_g_transforming_X (w.ext_galois_basis β) hXY ((v : ℕ) : 𝓞 L)
  have hfin : ∀ v, w.finite_step_range_condition (g v • z) := fun v => by
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact w.admissible_under_W_action _ h_approx_10
  have hint : ∀ v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (g v • z) R := fun v => by
    rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact entropy_decomposition_determinant.measure_minkowski_constructions.asymptotic_bounds_and_scaling.group_action_preserves_bounded h_coord_2 _
  obtain ⟨E, he_apply, h_eval_factorization, h_taylor_eq, hH⟩ : ∃ E : w.matrix_family_structure k, (∀ v, E.z v = g v • z) ∧
      (∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) ∧ (∀ v, E.R v = R) ∧ E.H = k :=
    ⟨matrix_family_counting_bound.construct_matrix_family_matrix_family_counting_bound w from_membership (fun v => g v • z) R hfin hint, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  have h_matrix_eq : (E.is_real_vector : ℝ) = k * R := by
    simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.is_real_vector, h_taylor_eq]
  have hDz : ∀ v, w.conductor_sum (E.z v) = w.conductor_sum z := fun v => by
    rw [he_apply, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, w.functional_invariant_under_W _ h_approx_10]
  set B' : ℝ := max B 0 with abs_value_witness
  have b_nonneg : 0 ≤ B' := le_max_right _ _
  have hBB' : B ≤ B' := le_max_left _ _
  have h_max_le : B' ≤ l * S := max_le hB (by positivity)
  set M₀ : ℝ := 2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
    (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) with h_continuous_bound
  have log_nonneg_11 : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have h_log_nonneg_3 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  have hnb : w.error_budget_field_ext_reduction_map w.supported_by_K_only E (Q + k) ≤ w.supported_by_K_only / 1000 * M₀ :=
    matrix_family_counting_bound.counting_upper_bound_matrix_family_counting_bound w E from_membership h_q_plus_one_bound h_matrix_eq hH hDz (h_fixed_point.trans (mul_le_mul_of_nonneg_left hBB' h_last_bound_4.le))
      (mul_nonneg h_last_bound_4.le b_nonneg) (by linarith)
  have cone_satisfaction := local_distance_bound w ω hω E Q hnb
  have h_log_cubed_eq_3 : ((k : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (4 * ((E.is_real_vector : ℝ) + 1) * (w.supported_by_K_only / 1000 * M₀)) / ω.Λ) ≤
      (S ^ 9)⁻¹ := by
    rw [h_matrix_eq]
    exact complex_rational_inequalities.complex_rational_inequality hS h_s_upper_bound hΛ h_pow_le_s_5 hL2 (by linarith) algebra_map_mem_2 hR1 h_eventually_bound l_ne_one linear_le_tower h_max_le hQR h_log_eq
      (by linarith) hdc h_support_bound_3
  have h_inv_bound : (S ^ 9)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ S ^ 9 := le_trans hS (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hf₀ P)) h_rat_bound_3
  obtain ⟨P₁, hP₁, deriv_bound, h_below_average⟩ := prime_weight_structure.weight_exception_sum_bound.witness_bound ω cone_satisfaction (by linarith) f₀ hf₀ h_rat_bound_3
  have f0_le_two_e : f₀ P₁ ≤ 2 * e := by
    refine le_trans h_below_average ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hX : Loc X := (indep_pair_iff_probabilistic_independence_bounds_3.1 hXY).1.1
  have hY : Loc Y := (indep_pair_iff_probabilistic_independence_bounds_3.1 hXY).2.1.1
  have h_log_house_bound_6 : ∀ P ∈ ω.S, (k : ℝ) ≤ (P : ℕ) ∧ 2 * l < (P : ℕ) ∧
      4 * k * l * √(Real.log (P : ℕ)) / (P : ℕ) ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * AuxiliaryDataStructure ^ 2 + 6 ≤ S ^ 7 :=
    fun P hP => chain_of_inequalities_additive_combinatorics_sieve hS hL2 h_pow_le_s_5 h_tower_2 (hPl P hP) (log_witness_bound P hP) h_k_le_d algebra_map_mem_2
  obtain ⟨h_fund_domain_finite, integrable_on_prod, step_mean_bound_2⟩ := matrix_family_counting_bound.matrix_eval_properties w E h_eval_factorization h_q_plus_one_bound
  have h_ring : step_function_threshold_probabilistic_independence_bounds (E.box_sum_over_finite_set ((Q : L), 1)) E.is_real_vector := additive_combinatorics_sieve.integrality_transfer integrable_on_prod
  have obtain_decomp : ∀ v, (E.z v).step_mean = z.step_mean := fun v => by
    rw [he_apply, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_2]
  have h_measurable_3 : |(E.box_sum_over_finite_set ((Q : L), 1)).step_mean| ≤ 2 * k := by
    rw [step_mean_bound_2, Finset.sum_congr rfl (fun v _ => obtain_decomp v),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left h_unit_cond (Nat.cast_nonneg _)
  have log_height_rational_bound := Ext.IsRat.smul (Ext.IsRat.is_rat_of h_fund_domain_finite h_ring) (((k : ℝ≥0) * l.toNNReal)⁻¹)
  rw [← step_function_structure_entropy_decomposition_determinant.norm_smul_orthogonal_pair_lattice_steps] at log_height_rational_bound
  have hc : ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) = 1 / ((k : ℝ) * l) := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ h_last_bound_4.le, one_div]
  rw [hc] at log_height_rational_bound
  have exists_compatible_beta : (0 : ℝ) < k * l := by positivity
  obtain ⟨E₁, E₂, h_decomposition_9, split_pair_snd⟩ := h_lift_preserves_pair P₁ hP₁
  have p_in_mult_submult : P₁ ∈ w.multiplicative_submultiplicative := hω hP₁
  have hsz₁ := h_log_house_bound_6 P₁ hP₁
  have integer_primitive : ∀ v : Fin k, loc_action (g v) X = w.elementary_row_map β X fun o => -((v : ℕ) : 𝓞 L) * w.twisted_module_map β Y o := h_g_le_x
  have ring_hom_on_subring : ∀ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (w.A.res P₁).M k, E.matrix_family_local_compat (w.prime_index_pair P₁ p_in_mult_submult) E' →
      dist (w.truncated_composition_in_kernel P₁ ((E.h w.W.mass).box_sum_over_finite_set (((Q : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P₁).mass).box_sum_over_finite_set (((Q : ℤ) : algebraic_closure_zmod P₁), ((1 : ℤ) : algebraic_closure_zmod P₁))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.truncated_composition_in_kernel P₁ ((E.h w.W.mass).box_sum_over_finite_set (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P₁).mass).box_sum_over_finite_set (((-((v : ℕ) : ℤ) : ℤ) : algebraic_closure_zmod P₁), ((1 : ℤ) : algebraic_closure_zmod P₁))) ≤ 1 :=
    by
      intro E' h_k_exists_3
      obtain ⟨h1, h2⟩ := deriv_bound p_in_mult_submult E' h_k_exists_3
      exact ⟨h1, fun v => by simpa only [Int.cast_neg] using h2 v⟩
  have hy₁ : ∀ E : saturation_set → ZMod ((P₁ : ℕ) ^ 1), w.good_reduction_condition_field_sieve_construction P₁ 1 (delta_i S) E (w.twisted_module_map β X) →
      dist (w.truncated_composition_in_kernel P₁ y) (w.omega_is_good.convolution_decomposition_under_partition P₁ (fun μ => f μ / l.toNNReal) (distribution_concentration_property (P₁ : ℕ) 0 ∘ E)) ≤ f₀ P₁ := h_rat_bound_2 P₁ hP₁
  have k_le_p_one : k ≤ (P₁ : ℕ) := by exact_mod_cast hsz₁.1
  have hp₁ := (main_inequality_with_energy_bound w p_in_mult_submult k_at_least_three k_le_p_one hfm l_ne_one hfl hfμ bilinear_form_sub_left hsz₁.2.1 hsz₁.2.2.1 hX hY
    (hf₀ P₁) hy₁ h_extra_45 g integer_primitive E he_apply h_eval_factorization h_taylor_eq h_q_plus_one_bound ring_hom_on_subring h_decomposition_9 split_pair_snd).2
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_one] at hp₁
  have frame_condition := w.entropy_admissible.h_supported_by_k E from_membership (by omega : 1 ≤ R) h_q_plus_one_bound h_taylor_eq hH h_eval_factorization
  have h_sum_eq_9 : ∑ v, w.conductor_sum (E.z v) ≤ k * (l * B) := by
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left h_fixed_point (by positivity)
  have ha : f₀ P₁ ≤ 4 * S ^ (-(1 / 2) : ℝ) := by linarith
  have h_sum_bound_4 := complex_rational_inequalities.second_parameter_inequality hS hL2 hLc h_tower_2 h_log_le_self (hf₀ P₁) ha h_log_nonneg_3 h_log_eq h_k_le_d algebra_map_mem_2 hR1 h_eventually_bound moller_column_decomposition hdc supported_by_k_3
  rw [div_le_iff₀ exists_compatible_beta] at h_sum_bound_4
  refine ⟨_, f₀, log_height_rational_bound.mono ?_ ?_, hf₀, ?_, prime_weight_structure.weight_exception_sum_bound.mono ω cone_satisfaction h_log_cubed_eq_3 fun P hP h_deg_le E₁ E₂ hE apply_extension => ?_⟩
  · rw [h_matrix_eq, div_mul_eq_mul_div, one_mul, div_le_iff₀ exists_compatible_beta]
    have h1 : (k : ℝ) * R + |(E.box_sum_over_finite_set ((Q : L), 1)).step_mean| ≤ k * (100 * l * AuxiliaryDataStructure ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left h_eventually_bound (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      linarith
    have h2 : (k : ℝ) * (100 * l * AuxiliaryDataStructure ^ 2 + 6) ≤ k * l * (100 * AuxiliaryDataStructure ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left l_ne_one (by positivity : (0 : ℝ) ≤ 6 * k)
      linarith
    have h3 : (k : ℝ) * l * (100 * AuxiliaryDataStructure ^ 2 + 6) ≤ k * l * S ^ 7 :=
      mul_le_mul_of_nonneg_left hsz₁.2.2.2.2 exists_compatible_beta.le
    linarith
  · generalize hI1 : (∫ μ, (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ)) = full_sum_bounds_and_degree_inequality at hp₁ ⊢
    generalize hI2 : (∫ μ, (f μ : ℝ)) = doubled_fin at hp₁ ⊢
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ exists_compatible_beta]
    have hm := mul_le_mul_of_nonneg_left hp₁ h_log_nonneg_3
    have hmid : Real.log Q * (2 * full_sum_bounds_and_degree_inequality / l - doubled_fin / l) * (k * l) = Real.log Q * (k * (2 * full_sum_bounds_and_degree_inequality - doubled_fin)) := by
      field_simp
    have exp_nilpotent_intertiner : (B + Real.log Q * (2 * full_sum_bounds_and_degree_inequality / l - doubled_fin / l) + l * AuxiliaryDataStructure ^ 42) * (k * l) =
        B * (k * l) + Real.log Q * (2 * full_sum_bounds_and_degree_inequality / l - doubled_fin / l) * (k * l) + l * AuxiliaryDataStructure ^ 42 * (k * l) := by ring
    rw [exp_nilpotent_intertiner, hmid]
    linarith
  · have : 0 ≤ 7 / S := by positivity
    linarith
  · have h_weighted_homog_sum : P ∈ w.multiplicative_submultiplicative := hω hP
    have log_height_upper_bound_height_bounds_and_monotonicity := h_log_house_bound_6 P hP
    have ring_hom_on_valuation : ∀ E' : matrix_step_filtration_foundations.matrix_step_function_data_structure (w.A.res P).M k, E.matrix_family_local_compat (w.prime_index_pair P h_weighted_homog_sum) E' →
        dist (w.truncated_composition_in_kernel P ((E.h w.W.mass).box_sum_over_finite_set (((Q : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).box_sum_over_finite_set (((Q : ℤ) : algebraic_closure_zmod P), ((1 : ℤ) : algebraic_closure_zmod P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.truncated_composition_in_kernel P ((E.h w.W.mass).box_sum_over_finite_set (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).box_sum_over_finite_set (((-((v : ℕ) : ℤ) : ℤ) : algebraic_closure_zmod P), ((1 : ℤ) : algebraic_closure_zmod P))) ≤ 1 := by
      intro E' h_k_exists_3
      obtain ⟨h1, h2⟩ := h_deg_le h_weighted_homog_sum E' h_k_exists_3
      exact ⟨h1, fun v => by simpa only [Int.cast_neg] using h2 v⟩
    have h_y_exists_6 : ∀ E : saturation_set → ZMod ((P : ℕ) ^ 1), w.good_reduction_condition_field_sieve_construction P 1 (delta_i S) E (w.twisted_module_map β X) →
        dist (w.truncated_composition_in_kernel P y) (w.omega_is_good.convolution_decomposition_under_partition P (fun μ => f μ / l.toNNReal) (distribution_concentration_property (P : ℕ) 0 ∘ E)) ≤ f₀ P := h_rat_bound_2 P hP
    have build_W_prime_M_F_from_E : k ≤ (P : ℕ) := by exact_mod_cast log_height_upper_bound_height_bounds_and_monotonicity.1
    have := (main_inequality_with_energy_bound w h_weighted_homog_sum k_at_least_three build_W_prime_M_F_from_E hfm l_ne_one hfl hfμ bilinear_form_sub_left log_height_upper_bound_height_bounds_and_monotonicity.2.1 log_height_upper_bound_height_bounds_and_monotonicity.2.2.1 hX hY
      (hf₀ P) h_y_exists_6 h_extra_45 g integer_primitive E he_apply h_eval_factorization h_taylor_eq h_q_plus_one_bound ring_hom_on_valuation hE apply_extension).1
    simp only [Int.cast_natCast, Int.cast_one] at this
    linarith [log_height_upper_bound_height_bounds_and_monotonicity.2.2.2.1]

end additive_combinatorics_sieve.Field.field_galois_approximation
