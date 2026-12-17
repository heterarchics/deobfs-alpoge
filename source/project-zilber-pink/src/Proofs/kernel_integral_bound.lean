module
public import Proofs.galois_field_major_prop
public import Proofs.galois_sieve_inequality_2
public import Proofs.truncated_sequence_regularity
public import Proofs.field_galois_approximation_transfer
public import Proofs.approximation_truncation
public import Proofs.field_ext_decoding_bound
public import Proofs.smoothed_kernel_sum
public import Proofs.smooth_window_approx
public import Proofs.sieve_weight_transfer
public import Proofs.bump_function_approximation
public import Proofs.bounded_coefficient_cond
public import Proofs.p_adic_cone_construction
public import Proofs.entropy_mutual_info_bound_2
public import Proofs.exponential_sum_residuals
public import Proofs.galois_valuation_bounds
public import Proofs.projection_module_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field

private theorem bounded_measurable_function_integrable {γ : ℝ → ℝ≥0} (hγ : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) :
    decreasing_truncated_sequence_prop 1 (zero_or_gamma_selector γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold zero_or_gamma_selector
    split_ifs
    · exact hγ
    · exact measurable_const
  · unfold zero_or_gamma_selector
    split_ifs
    · exact hB μ
    · simp
  · unfold zero_or_gamma_selector
    split_ifs <;> simp_all
  · unfold zero_or_gamma_selector
    simp [show m ≠ 0 by omega]

private theorem bounded_log_product_bound (ω : prime_weight_structure) {S : ℝ} (hS : 1 ≤ S) {γ : ℝ → ℝ≥0} (hγ : Measurable γ)
    {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) (hBS : (B : ℝ) ≤ S) (nonvanishing_log_representation : ∀ P ∈ ω.S, Real.log P ≤ S) :
    bounded_coefficient_condition_additive_combinatorics_sieve ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector γ) := by
  refine ⟨fun P _ => ⟨fun _ => bounded_measurable_function_integrable hγ hB, fun _ m μ => ?_⟩, by simpa using hS,
    fun P hP => by simpa using nonvanishing_log_representation P hP⟩
  dsimp only [zero_or_gamma_selector]
  split_ifs
  · exact (NNReal.coe_le_coe.2 (hB μ)).trans hBS
  · simp only [Pi.zero_apply, NNReal.coe_zero]
    linarith

private theorem sum_scalar_product_commute (s : Finset ℤ) (c : ℝ≥0) (γ : ℤ → ℝ → ℝ≥0) :
    (∑ j ∈ s, c • fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector (γ j)) =
      fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => ∑ j ∈ s, c * γ j μ := by
  funext P α m μ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, zero_or_gamma_selector]
  split_ifs <;> simp

private theorem integral_bound_one {e : ℝ → ℝ} {η : ℝ} (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η)
    (eta_bound : η ≤ 1 / 5) : ∫ x, e x ≤ 1 := by
  have hle : ∀ x, e x ≤ (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 / 2 : ℝ)) x := by
    intro x
    by_cases hx : e x = 0
    · rw [hx]
      exact Set.indicator_nonneg (fun _ _ => by norm_num) x
    · have hm := he.supp x hx
      rw [Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 2 from ⟨by linarith [hm.1], by linarith [hm.2]⟩)]
      exact he.bump_bounded_by_half x
  calc ∫ x, e x ≤ ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 / 2 : ℝ)) x :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall he.nonneg)
          ((continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc)
          (Filter.Eventually.of_forall hle)
    _ = 1 := by
      rw [integral_indicator_const _ measurableSet_Icc]
      simp

private theorem kernel_nonneg_field_galois_approximation {e : ℝ → ℝ} {η h β : ℝ} (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (j₁ j₂ : ℤ) (μ : ℝ) : 0 ≤ weighted_average_with_threshold e η h β j₁ j₂ μ := by
  unfold weighted_average_with_threshold
  split_ifs
  · exact (smoothed_sum_in_unit_interval he hη eta_bound hh hh' _ _ _).1
  · exact le_rfl

private theorem kernel_le_one {e : ℝ → ℝ} {η h β : ℝ} (he : bump_function_properties_additive_combinatorics_sieve η e) (hη : 0 < η) (eta_bound : η ≤ 1 / 5)
    (hh : 0 < h) (hh' : h ≤ η ^ 2 / 100) (j₁ j₂ : ℤ) (μ : ℝ) : weighted_average_with_threshold e η h β j₁ j₂ μ ≤ 1 := by
  unfold weighted_average_with_threshold
  split_ifs
  · exact (smoothed_sum_in_unit_interval he hη eta_bound hh hh' _ _ _).2
  · norm_num

private theorem kernel_measurable (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) :
    Measurable (weighted_average_with_threshold e η h β j₁ j₂) := by
  unfold weighted_average_with_threshold
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact (measurable_from_top (f := fun t : ℤ => normalized_partial_sum e η h j₁ j₂ t)).comp
    (Int.measurable_floor.comp ((Real.measurable_log.comp (measurable_id.div_const β)).div_const h))

private theorem algebraic_inequality_main_field_galois_approximation (c₁ : ℕ) {lq z Φ span_of_bilinear_pair span_of_pair A h η L S : ℝ} (hL : 100 ≤ L) (h_poly_coeff_nonneg : 0 < A)
    (hqz : lq ≤ z) (norm_nonneg_z : 0 ≤ z) (hX1 : 0 ≤ span_of_bilinear_pair) (h1 : span_of_bilinear_pair ≤ Φ + 500 * A * h / η ^ 2) (h2 : span_of_pair ≤ 100 * A / η)
    (t_inv_sq_le : 1 / η ≤ L) (h_self_pow : S ^ 30 ≤ A) :
    lq * span_of_bilinear_pair + L ^ c₁ * span_of_pair + S ^ 30 ≤ z * Φ + A * (500 * z * h / η ^ 2 + L ^ (c₁ + 70)) := by
  have l_pos : 0 < L := by linarith
  have mixed_sub := mul_le_mul hqz h1 hX1 norm_nonneg_z
  have matrix_inverse_approximation := mul_le_mul_of_nonneg_left h2 (pow_nonneg l_pos.le c₁)
  have step3 : 100 * A / η ≤ 100 * A * L := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left t_inv_sq_le (by linarith)
  have step4 := mul_le_mul_of_nonneg_left step3 (pow_nonneg l_pos.le c₁)
  have e1 : 100 * L ^ (c₁ + 1) ≤ L ^ (c₁ + 2) := by
    rw [pow_succ L (c₁ + 1)]
    exact mul_le_mul_of_nonneg_left hL (pow_nonneg l_pos.le _) |>.trans_eq' (by ring)
  have e2 : 1 ≤ L ^ (c₁ + 2) := one_le_pow₀ (by linarith)
  have g_inverse_lipschitz : 2 * L ^ (c₁ + 2) ≤ L ^ (c₁ + 3) := by
    rw [pow_succ L (c₁ + 2)]
    have h_pow_le_n : (2 : ℝ) ≤ L := by linarith
    exact mul_le_mul_of_nonneg_left h_pow_le_n (pow_nonneg l_pos.le _) |>.trans_eq' (by ring)
  have eventually_property_c_at_top : L ^ (c₁ + 3) ≤ L ^ (c₁ + 70) := pow_le_pow_right₀ (by linarith) (by omega)
  have h_poly_bound_8 : 100 * L ^ (c₁ + 1) + 1 ≤ L ^ (c₁ + 70) := by linarith
  have step5 := mul_le_mul_of_nonneg_left h_poly_bound_8 h_poly_coeff_nonneg.le
  have house_pow_le_pow_house : L ^ c₁ * (100 * A * L) = A * (100 * L ^ (c₁ + 1)) := by ring
  have h_valuation_bound_3 : z * (Φ + 500 * A * h / η ^ 2) = z * Φ + A * (500 * z * h / η ^ 2) := by ring
  have hfin : A * (500 * z * h / η ^ 2 + L ^ (c₁ + 70)) = A * (500 * z * h / η ^ 2) + A * L ^ (c₁ + 70) := by
    ring
  have h_minkowski_growth : A * (100 * L ^ (c₁ + 1) + 1) = A * (100 * L ^ (c₁ + 1)) + A := by ring
  rw [hfin]
  linarith only [mixed_sub, matrix_inverse_approximation, step4, house_pow_le_pow_house, h_valuation_bound_3, step5, h_self_pow, h_minkowski_growth]

private theorem algebraic_inequality_secondary (c₁ : ℕ) {K c S L h η s : ℝ} (hL : 100 ≤ L) (hS0 : 0 < S) (hK1 : 1 ≤ K)
    (hc1 : c ≤ 1) (hh : 0 ≤ h) (hη : 0 < η) (hs : 0 ≤ s) :
    K * (c * (L ^ c₁ / S)) + 1 / S + 550 * h / η * s ≤ L ^ (c₁ + 70) * (K / S + h / η * s) := by
  have l_pos : 0 < L := by linarith
  have complexification_tensor_lift_2 : 1 ≤ L := by linarith
  have div_pow_nonneg : 0 ≤ L ^ c₁ / S := div_nonneg (pow_nonneg l_pos.le _) hS0.le
  have f1 : K * (c * (L ^ c₁ / S)) ≤ K * (L ^ c₁ / S) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have f2 : 1 / S ≤ K * (L ^ c₁ / S) := by
    have : 1 / S ≤ L ^ c₁ / S := div_le_div_of_nonneg_right (one_le_pow₀ complexification_tensor_lift_2) hS0.le
    have := mul_le_mul_of_nonneg_right hK1 div_pow_nonneg
    linarith
  have h_pow_le_n : 2 * L ^ c₁ ≤ L ^ (c₁ + 70) := by
    have h1 := pow_le_pow_right₀ complexification_tensor_lift_2 (by omega : c₁ + 1 ≤ c₁ + 70)
    rw [pow_succ] at h1
    have h_l_lower_bound : (2 : ℝ) ≤ L := by linarith
    have := mul_le_mul_of_nonneg_left h_l_lower_bound (pow_nonneg l_pos.le c₁)
    linarith
  have h_lower_bound_l_2 : 550 ≤ L ^ (c₁ + 70) := by
    have h1 := pow_le_pow_right₀ complexification_tensor_lift_2 (by omega : 2 ≤ c₁ + 70)
    nlinarith
  have l_fixes_vector_c : 2 * (K * (L ^ c₁ / S)) ≤ L ^ (c₁ + 70) * (K / S) := by
    calc 2 * (K * (L ^ c₁ / S)) = K / S * (2 * L ^ c₁) := by ring
      _ ≤ K / S * L ^ (c₁ + 70) := mul_le_mul_of_nonneg_left h_pow_le_n (div_nonneg (by linarith) hS0.le)
      _ = L ^ (c₁ + 70) * (K / S) := by ring
  have bracket_mul_vec_commute_phi : 550 * h / η * s ≤ L ^ (c₁ + 70) * (h / η * s) := by
    calc 550 * h / η * s = 550 * (h / η * s) := by ring
      _ ≤ L ^ (c₁ + 70) * (h / η * s) := mul_le_mul_of_nonneg_right h_lower_bound_l_2 (mul_nonneg (div_nonneg hh hη.le) hs)
  have : L ^ (c₁ + 70) * (K / S + h / η * s) = L ^ (c₁ + 70) * (K / S) + L ^ (c₁ + 70) * (h / η * s) := by ring
  rw [this]
  linarith

theorem main_galois_result (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : galois_field_major_prop L) :
    ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (S G AuxiliaryDataStructure η h l z : ℝ)
    (Y b q : ℕ) [NeZero b] [NeZero q] (j₁ j₂ : ℤ),
    w.ultrafilter_growth_data ω S G → w.supported_by_K_only ≤ AuxiliaryDataStructure → 100 ≤ AuxiliaryDataStructure → Real.log S ≤ AuxiliaryDataStructure → Real.log G ≤ AuxiliaryDataStructure → AuxiliaryDataStructure ^ c ≤ S ^ (1 / 4 : ℝ) →
    0 < η → η ≤ 1 / 5 → 1 / η ≤ AuxiliaryDataStructure → 0 < h → h ≤ η ^ 2 / 100 →
    j₁ < j₂ → (((j₂ - j₁ : ℤ) : ℝ)) ≤ √S → 0 < l → S ^ c ≤ l * Real.exp (j₁ * h) →
    (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) ^ c ≤ Y → (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) ^ 4 ≤ G →
    ω.bounded_support_step ((l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) ^ c) (Real.exp AuxiliaryDataStructure) → w.field_approximation_condition_field_sieve_construction ω Y (S ^ c)⁻¹ →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * AuxiliaryDataStructure →
    w.parameter_size_constraints_complexity_degree_bounds ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ z → z ≤ S ^ (1 / 4 : ℝ) →
    w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => (weighted_average_with_threshold (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) η h l j₁ j₂ μ).toNNReal) β (fun _ => q)
      (z * (∫ μ, weighted_average_with_threshold (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) η h l j₁ j₂ μ) + (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) * (500 * z * h / η ^ 2 + AuxiliaryDataStructure ^ c))
      (AuxiliaryDataStructure ^ c * ((((j₂ - j₁ : ℤ) : ℝ)) / S + h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1))) := by
  obtain ⟨c₁, hc₁⟩ := galois_valuation_construction.main_galois_existence L hP
  refine ⟨c₁ + 70, ?_⟩
  intro w ω β S G AuxiliaryDataStructure η h l z Y b q corollary_Q zero_character_bounded_denominator j₁ j₂ hreg supported_by_k_3 hL h_large_prime rat_smul_apply hLc hη eta_bound h_auxiliary_2 hh hh' hj hK h_lam_pos h_smooth_number_bound hY hG hW hT hb
    hlb h_good_regime hbq hqz hz
  have he : bump_function_properties_additive_combinatorics_sieve η (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) := property_of_composition hη eta_bound (by linarith)
  have hS : 100 ≤ S := hreg.1.1
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  have complexification_tensor_lift_2 : 1 ≤ AuxiliaryDataStructure := by linarith
  have l_pos : 0 < AuxiliaryDataStructure := by linarith
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have h_log_pos_5 : 0 ≤ Real.log q := Real.log_nonneg integral_valued_implies_bounded_denominator
  have norm_nonneg_z : 0 ≤ z := h_log_pos_5.trans hqz
  have h_poly_coeff_nonneg : 0 < (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) := mul_pos h_lam_pos (Real.exp_pos _)
  have hK1 : (1 : ℝ) ≤ (((j₂ - j₁ : ℤ) : ℝ)) := by exact_mod_cast (by omega : (1 : ℤ) ≤ j₂ - j₁)
  have hcard : ((Finset.Ico j₁ j₂).card : ℝ) = (((j₂ - j₁ : ℤ) : ℝ)) := by
    have : ((Finset.Ico j₁ j₂).card : ℤ) = j₂ - j₁ := by
      rw [Int.card_Ico]; exact Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have sqrt_le_self_2 : √S ≤ S := Real.sqrt_le_iff.mpr ⟨hS0.le, by nlinarith⟩
  have k_subset_s : (((j₂ - j₁ : ℤ) : ℝ)) ≤ S := hK.trans sqrt_le_self_2
  have alg_dep_matroid_closure : S ^ (1 / 4 : ℝ) ≤ S := by
    calc S ^ (1 / 4 : ℝ) ≤ S ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = S := Real.rpow_one S
  have h_finrank_le_s : AuxiliaryDataStructure ≤ S := ((le_self_pow₀ complexification_tensor_lift_2 (by omega : c₁ + 70 ≠ 0)).trans hLc).trans alg_dep_matroid_closure
  have h_pow_le_s_2 : AuxiliaryDataStructure ^ c₁ ≤ S := ((pow_le_pow_right₀ complexification_tensor_lift_2 (by omega : c₁ ≤ c₁ + 70)).trans hLc).trans alg_dep_matroid_closure
  have h_log_q_le_s : Real.log q ≤ S := (main_construction_data_additive_combinatorics_sieve.parameter_size_constraints_complexity_degree_bounds.omega_is_good w h_good_regime ()).1
  have log_witness_bound : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP =>
    ((Real.log_le_log (by exact_mod_cast P.2.pos) (hW P hP).2).trans (Real.log_exp AuxiliaryDataStructure).le).trans h_finrank_le_s
  have h_pair_7 : S ^ (c₁ + 70) ≤ (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) := h_smooth_number_bound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (by
      have : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj.le
      linarith [(Nat.cast_nonneg (ceil_eta_over_h η h) : (0 : ℝ) ≤ ceil_eta_over_h η h)]) hh.le)) h_lam_pos.le)
  have imaginary_part_inequality : 1 ≤ (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) := (one_le_pow₀ hS1).trans h_pair_7
  have h_self_pow : S ^ 30 ≤ (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) := (pow_le_pow_right₀ hS1 (by omega)).trans h_pair_7
  have h_exp_bound_8 : 2 * S ^ 2 ≤ (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) := by
    have h3 : 2 * S ^ 2 ≤ S ^ 3 := by
      have : S ^ 3 = S * S ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg S]
    exact h3.trans ((pow_le_pow_right₀ hS1 (by omega)).trans h_pair_7)
  have haG : (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) ^ 2 ≤ G := (pow_le_pow_right₀ imaginary_part_inequality (by norm_num)).trans hG
  have hl : ∀ j ∈ Finset.Ico j₁ j₂, S ^ (c₁ + 70) ≤ l * Real.exp ((j : ℝ) * h) ∧
      l * Real.exp ((j : ℝ) * h) ≤ (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) := by
    intro j hjm
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hjm
    have h_coeff_eq_15 : (j₁ : ℝ) ≤ j := by exact_mod_cast h1
    have h2' : (j : ℝ) ≤ j₂ := by exact_mod_cast h2.le
    exact ⟨h_smooth_number_bound.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_right h_coeff_eq_15 hh.le)) h_lam_pos.le),
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by linarith [(Nat.cast_nonneg (ceil_eta_over_h η h) : (0 : ℝ) ≤ ceil_eta_over_h η h)]) hh.le)) h_lam_pos.le⟩
  have pure_shimura_hypothesis := normalizing_factor_lower_bound he hη eta_bound hh hh'
  have scaled_lambda_le_2 : 50 * h ≤ η := by nlinarith
  have h_composite_bound : 1 ≤ (geometric_sum (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) η h) := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) pure_shimura_hypothesis
  have sum_log_nonneg_2 : 0 < (geometric_sum (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) η h) := by linarith
  obtain ⟨c0, h_wd_decomp⟩ : ∃ c0 : ℝ≥0, c0 = (1 / (geometric_sum (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) η h)).toNNReal := ⟨_, rfl⟩
  have hc0 : (c0 : ℝ) = 1 / (geometric_sum (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) η h) := by rw [h_wd_decomp]; exact Real.coe_toNNReal _ (by positivity)
  have c0_norm_bound : c0 ≤ 1 := by
    rw [← NNReal.coe_le_coe, hc0, NNReal.coe_one]; exact (div_le_one sum_log_nonneg_2).2 h_composite_bound
  have h_c0_le_one : (c0 : ℝ) ≤ 1 := by exact_mod_cast c0_norm_bound
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ → ℝ → ℝ≥0,
      γ = fun (j : ℤ) (μ : ℝ) => iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) (μ / (l * Real.exp ((j : ℝ) * h))) := ⟨_, rfl⟩
  have h_card_sum_2 : ∀ j, Measurable (γ j) := fun j => by
    rw [hγ]; exact (composed_measurable η AuxiliaryDataStructure).comp (measurable_id.div_const _)
  have h_gamma_bound_6 : ∀ j μ, γ j μ ≤ 1 := fun j μ => by
    rw [hγ, ← NNReal.coe_le_coe]
    have := he.bump_bounded_by_half (μ / (l * Real.exp ((j : ℝ) * h)))
    show (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) (μ / (l * Real.exp ((j : ℝ) * h))) : ℝ) ≤ ((1 : ℝ≥0) : ℝ)
    rw [NNReal.coe_one]
    linarith
  have hI0 : 0 ≤ (∫ x, (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) := integral_nonneg fun x => he.nonneg x
  have hI1 : (∫ x, (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) ≤ 1 := integral_bound_one he hη eta_bound
  have h_pos_zero_two : ∀ j ∈ Finset.Ico j₁ j₂, w.compatibility_condition_extension_data_boundedness ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector (γ j)) β
      (fun _ => q) (l * Real.exp ((j : ℝ) * h) * (∫ x, (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * AuxiliaryDataStructure ^ c₁) (AuxiliaryDataStructure ^ c₁ / S) := by
    intro j hjm
    rw [hγ]
    exact hc₁ (c₁ + 70) (by omega) w ω β S G AuxiliaryDataStructure η _ (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) Y b q hreg supported_by_k_3 hL h_large_prime rat_smul_apply hLc hη eta_bound h_auxiliary_2 (hl j hjm).1
      (hl j hjm).2 hY hG hW hT hb hlb h_good_regime hbq (hqz.trans hz)
  have h_diag_eq_pow : ∀ j ∈ Finset.Ico j₁ j₂, 0 ≤ (l * Real.exp ((j : ℝ) * h) * (∫ x, (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * AuxiliaryDataStructure ^ c₁) ∧ (l * Real.exp ((j : ℝ) * h) * (∫ x, (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * AuxiliaryDataStructure ^ c₁) ≤ 2 * (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) * S := by
    intro j hjm
    have h_last_bound_4 : 0 ≤ l * Real.exp ((j : ℝ) * h) := mul_nonneg h_lam_pos.le (Real.exp_pos _).le
    have hla := (hl j hjm).2
    refine ⟨add_nonneg (mul_nonneg (mul_nonneg h_last_bound_4 hI0) h_log_pos_5) (mul_nonneg h_last_bound_4 (pow_nonneg l_pos.le _)), ?_⟩
    have e1 : l * Real.exp ((j : ℝ) * h) * (∫ x, (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) ≤ (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) * 1 := mul_le_mul hla hI1 hI0 (by linarith)
    have e2 := mul_le_mul e1 h_log_q_le_s h_log_pos_5 (by linarith)
    have g_inverse_lipschitz := mul_le_mul hla h_pow_le_s_2 (pow_nonneg l_pos.le _) (by linarith)
    linarith
  intro X hX
  have hA : ∀ j ∈ Finset.Ico j₁ j₂, w.approximation_with_fixed_radius ω S 1 (c0 • fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector (γ j))
      (fun α o => inv_apply_2 (w.ext_galois_basis β) (X α o)) ((c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * AuxiliaryDataStructure ^ c₁)) ((c0 : ℝ) * (AuxiliaryDataStructure ^ c₁ / S)) := fun j hjm =>
    (h_pos_zero_two j hjm X hX).smul_unit hS0.le hreg.2.1 (fun P _ _ => bounded_measurable_function_integrable (h_card_sum_2 j) (h_gamma_bound_6 j)) c0_norm_bound
  have h_cong_lift : ∀ j ∈ Finset.Ico j₁ j₂, w.chain_and_tails_property ω S 1 (c0 • fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector (γ j))
      (fun α o => inv_apply_2 (w.ext_galois_basis β) (X α o)) := by
    intro j _
    have : (c0 • fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector (γ j)) =
        fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector fun μ => c0 * γ j μ := by
      simpa using sum_scalar_product_commute {j} c0 γ
    rw [this]
    exact field_ext_transfer_bound w hS1 hreg.2.1 (bounded_log_product_bound ω hS1 ((h_card_sum_2 j).const_mul c0)
      (fun μ => mul_le_one' c0_norm_bound (h_gamma_bound_6 j μ)) (by simpa using hS1) log_witness_bound) h_good_regime hX
  have hgm : Measurable fun μ => ∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ :=
    Finset.measurable_sum _ fun j _ => (h_card_sum_2 j).const_mul c0
  have h_valuation_bound : ∀ μ, ∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ ≤ ((Finset.Ico j₁ j₂).card : ℝ≥0) := fun μ => by
    simpa using Finset.sum_le_card_nsmul (Finset.Ico j₁ j₂) (fun j => c0 * γ j μ) 1
      (fun j _ => mul_le_one' c0_norm_bound (h_gamma_bound_6 j μ))
  have h_bound_instance : (((Finset.Ico j₁ j₂).card : ℝ≥0) : ℝ) ≤ S := by
    rw [NNReal.coe_natCast, hcard]; exact k_subset_s
  have h_bounded_log_bound := bounded_log_product_bound ω hS1 hgm h_valuation_bound h_bound_instance log_witness_bound
  have h_chain_tails : w.chain_and_tails_property ω S 1 (∑ j ∈ Finset.Ico j₁ j₂, c0 • fun (_ : Nat.Primes) (_ : Unit) => zero_or_gamma_selector (γ j))
      (fun α o => inv_apply_2 (w.ext_galois_basis β) (X α o)) := by
    rw [sum_scalar_product_commute]
    exact field_ext_transfer_bound w hS1 hreg.2.1 h_bounded_log_bound h_good_regime hX
  have s_le_s_sq : 2 * S ≤ 2 * S ^ 2 := by
    have := mul_le_mul_of_nonneg_left hS1 hS0.le
    rw [mul_one] at this
    rw [sq]
    linarith
  have h_iter_le : 2 * S ≤ (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) := s_le_s_sq.trans h_exp_bound_8
  have h_exp_ineq_3 : 2 * (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) * S ≤ (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) ^ 2 := by
    calc 2 * (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) * S = (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) * (2 * S) := by ring
      _ ≤ (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) * (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) := mul_le_mul_of_nonneg_left h_iter_le h_poly_coeff_nonneg.le
      _ = (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) ^ 2 := by ring
  have h_bound_ge : ∀ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * AuxiliaryDataStructure ^ c₁) ≤ G := fun j hjm =>
    ((mul_le_of_le_one_left (h_diag_eq_pow j hjm).1 h_c0_le_one).trans (h_diag_eq_pow j hjm).2).trans (h_exp_ineq_3.trans haG)
  have sum_exp_log_bound : ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * AuxiliaryDataStructure ^ c₁) ≤ G := by
    calc ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * AuxiliaryDataStructure ^ c₁) ≤ ∑ j ∈ Finset.Ico j₁ j₂, 2 * (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) * S :=
          Finset.sum_le_sum fun j hjm => (mul_le_of_le_one_left (h_diag_eq_pow j hjm).1 h_c0_le_one).trans (h_diag_eq_pow j hjm).2
      _ = ((Finset.Ico j₁ j₂).card : ℝ) * (2 * (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) * S) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ S * (2 * (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) * S) := mul_le_mul_of_nonneg_right (hcard ▸ k_subset_s)
          (mul_nonneg (mul_nonneg (by norm_num) h_poly_coeff_nonneg.le) hS0.le)
      _ = (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) * (2 * S ^ 2) := by ring
      _ ≤ (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) * (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) := mul_le_mul_of_nonneg_left h_exp_bound_8 h_poly_coeff_nonneg.le
      _ ≤ G := by rw [← sq]; exact haG
  have fourier_parity : ∀ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (AuxiliaryDataStructure ^ c₁ / S) ≤ 1 := fun j _ =>
    (mul_le_of_le_one_left (div_nonneg (pow_nonneg l_pos.le _) hS0.le) h_c0_le_one).trans ((div_le_one hS0).2 h_pow_le_s_2)
  have hsum := additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.height_sum_le_bounded_arithmetic_instances_3 hreg (Finset.Ico j₁ j₂) (hcard ▸ k_subset_s) h_cong_lift h_chain_tails h_bound_ge sum_exp_log_bound fourier_parity hA
  rw [sum_scalar_product_commute] at hsum
  have complex_sign_to_zmod2 : ∀ μ, ((∑ j ∈ Finset.Ico j₁ j₂, c0 * γ j μ : ℝ≥0) : ℝ) =
      ∑ j ∈ Finset.Ico j₁ j₂, (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) (μ / (l * Real.exp ((j : ℝ) * h))) / (geometric_sum (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) η h) := by
    intro μ
    rw [NNReal.coe_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [NNReal.coe_mul, hc0, hγ]
    ring
  have h_z_eval : ∀ μ, ((weighted_average_with_threshold (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) η h l j₁ j₂ μ).toNNReal : ℝ) = weighted_average_with_threshold (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) η h l j₁ j₂ μ :=
    fun μ => Real.coe_toNNReal _ (kernel_nonneg_field_galois_approximation he hη eta_bound hh hh' j₁ j₂ μ)
  have h_product_nonneg_5 : 0 ≤ (((j₂ - j₁ : ℤ) : ℝ)) * h + 1 := add_nonneg (mul_nonneg (by linarith) hh.le) zero_le_one
  have h_lift_solution : η ^ 2 ≤ 1 / 25 := by
    have := mul_le_mul eta_bound eta_bound hη.le (by norm_num)
    rw [sq]; linarith
  have h_main_hyp : (ceil_eta_over_h η h : ℝ) * h ≤ η + h := by
    have h1 : (ceil_eta_over_h η h : ℝ) < η / h + 1 := Nat.ceil_lt_add_one (div_nonneg hη.le hh.le)
    have h2 : (η / h + 1) * h = η + h := by field_simp
    have h3 := mul_lt_mul_of_pos_right h1 hh
    rw [h2] at h3
    exact h3.le
  have h_log_ratio_bound : Real.log ((l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) / (l * Real.exp (((j₁ : ℝ) - ceil_eta_over_h η h) * h))) ≤ (((j₂ - j₁ : ℤ) : ℝ)) * h + 1 := by
    rw [mul_div_mul_left _ _ h_lam_pos.ne', ← Real.exp_sub, Real.log_exp]
    push_cast
    linarith
  have hAB : (l * Real.exp (((j₁ : ℝ) - ceil_eta_over_h η h) * h)) ≤ (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by
      have : (j₁ : ℝ) ≤ j₂ := by exact_mod_cast hj.le
      linarith [(Nat.cast_nonneg (ceil_eta_over_h η h) : (0 : ℝ) ≤ ceil_eta_over_h η h)]) hh.le)) h_lam_pos.le
  have hδ : 0 ≤ 550 * h / η := div_nonneg (by linarith) hη.le
  have hr : 0 ≤ (550 * h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1)) := mul_nonneg hδ (Real.sqrt_nonneg _)
  have h_log_product_bound_3 := bounded_log_product_bound ω hS1 (kernel_measurable (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) η h l j₁ j₂).real_toNNReal (B := 1)
    (fun μ => Real.toNNReal_le_one.2 (kernel_le_one he hη eta_bound hh hh' j₁ j₂ μ)) (by simpa using hS1) log_witness_bound
  have h_frobenius_prop := hsum.approx_weight_increase h_bounded_log_bound h_log_product_bound_3 hr (by
    intro P _
    simp only [Finset.univ_unique, Finset.sum_singleton, Cone.defect_log, Finset.range_one, zero_or_gamma_selector, ↓reduceIte]
    calc _ ≤ (550 * h / η) ^ 2 * Real.log ((l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) / (l * Real.exp (((j₁ : ℝ) - ceil_eta_over_h η h) * h))) :=
          galois_valuation_construction.p_mutual_info_bound (mul_pos h_lam_pos (Real.exp_pos _)) hAB hδ (fun μ => by
            rw [complex_sign_to_zmod2, h_z_eval]
            exact galois_valuation_construction.normalized_sum_approximation_bound he hη eta_bound hh hh' h_lam_pos j₁ j₂ μ) (fun μ kernel_nonzero => by
            refine galois_valuation_construction.mu_in_interval_if_sum_differs he hη eta_bound hh hh' h_lam_pos j₁ j₂ μ fun heq => kernel_nonzero ?_
            apply NNReal.coe_injective
            rw [complex_sign_to_zmod2, h_z_eval]
            exact heq)
      _ ≤ (550 * h / η) ^ 2 * ((((j₂ - j₁ : ℤ) : ℝ)) * h + 1) := mul_le_mul_of_nonneg_left h_log_ratio_bound (sq_nonneg _)
      _ = (550 * h / η * √((((j₂ - j₁ : ℤ) : ℝ)) * h + 1)) ^ 2 := by rw [mul_pow, Real.sq_sqrt h_product_nonneg_5])
  have hsplit : ∑ j ∈ Finset.Ico j₁ j₂, (c0 : ℝ) * (l * Real.exp ((j : ℝ) * h) * (∫ x, (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) * Real.log q + l * Real.exp ((j : ℝ) * h) * AuxiliaryDataStructure ^ c₁) =
      Real.log q * ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) / (geometric_sum (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) η h) +
        AuxiliaryDataStructure ^ c₁ * ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) / (geometric_sum (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) η h) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc0]
    ring
  have h1 : ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) / (geometric_sum (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) η h) ≤
      (∫ μ, weighted_average_with_threshold (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) η h l j₁ j₂ μ) + 500 * (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) * h / η ^ 2 := weighted_sum_integral_upper_bound he hη eta_bound hh hh' h_lam_pos j₁ j₂
  have h2 : ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) / (geometric_sum (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) η h) ≤ 100 * (l * Real.exp (((j₂ : ℝ) + ceil_eta_over_h η h) * h)) / η :=
    geometric_sum_upper_bound_additive_combinatorics_sieve he hη eta_bound hh hh' h_lam_pos j₁ j₂
  have hX1 : 0 ≤ ∑ j ∈ Finset.Ico j₁ j₂, l * Real.exp ((j : ℝ) * h) * (∫ x, (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) / (geometric_sum (fun x => (iterate_operator AuxiliaryDataStructure (nonneg_bump_function η) x : ℝ)) η h) :=
    Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (mul_nonneg h_lam_pos.le (Real.exp_pos _).le) hI0) sum_log_nonneg_2.le
  refine h_frobenius_prop.mono ?_ ?_
  · rw [hsplit]
    exact algebraic_inequality_main_field_galois_approximation c₁ hL h_poly_coeff_nonneg hqz norm_nonneg_z hX1 h1 h2 h_auxiliary_2 h_self_pow
  · rw [Finset.sum_const, nsmul_eq_mul, hcard]
    exact algebraic_inequality_secondary c₁ hL hS0 hK1 h_c0_le_one hh.le hη (Real.sqrt_nonneg _)

end additive_combinatorics_sieve.Field.field_galois_approximation
