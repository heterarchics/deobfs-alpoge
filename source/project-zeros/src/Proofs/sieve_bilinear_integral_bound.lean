module

public import Proofs.spectral_frame_parameters
public import Proofs.weighted_integral_cone
public import Proofs.bilinear_integral_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.entropy_partition_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

private theorem product_over_mu_indicator_bound {g : Parameters} {a b : ℕ → ℝ → ℝ≥0} (ht : g.consistent_weighting a)
    (h1 : ∀ m μ, a m μ ≤ 1) (h_coeff_eq_5 : ∀ m μ, b m μ ≤ 1) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    |(a m μ : ℝ) * b m μ / μ| ≤
      (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun μ : ℝ => μ⁻¹) μ := by
  by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hI]
    have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
    have k_nonneg : (0 : ℝ) ≤ b m μ := (b m μ).2
    have imaginary_part_inequality : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
    have hb1 : (b m μ : ℝ) ≤ 1 := by exact_mod_cast h_coeff_eq_5 m μ
    rw [abs_of_nonneg (by positivity), div_eq_mul_inv]
    have : (a m μ : ℝ) * b m μ ≤ 1 := by nlinarith
    have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
    nlinarith
  · rw [Set.indicator_of_notMem hI, g.a_vanishes_outside_support_interval ht m hI]
    simp

private theorem indicator_one_over_mu_integral (g : Parameters) :
    IntegrableOn ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ : ℝ => μ⁻¹) (Set.Ioi 0) ∧
      ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun μ : ℝ => μ⁻¹) μ =
        g.K * g.η := by
  set B := g.β * Real.exp (g.K * g.η) with hB
  have hβ := g.beta_pos_x
  have h_card_le_iterate : g.β ≤ B := le_mul_of_one_le_right hβ.le (Real.one_le_exp (by have := g.h_eta_pos_4; positivity))
  have hon : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β B) := by
    have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β B) :=
      continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine ⟨(hon.integrable_indicator measurableSet_Ioc).integrableOn, ?_⟩
  calc ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β B).indicator (fun μ : ℝ => μ⁻¹) μ
      = ∫ μ in Set.Ioc g.β B, μ⁻¹ := by
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
        congr 1
        rw [Set.inter_eq_left.mpr]
        exact fun x hx => lt_trans hβ hx.1
    _ = Real.log (B / g.β) := by
        rw [← intervalIntegral.integral_of_le h_card_le_iterate, integral_inv_of_pos hβ (lt_of_lt_of_le hβ h_card_le_iterate)]
    _ = g.K * g.η := by
        rw [hB, mul_div_cancel_left₀ _ (ne_of_gt hβ), Real.log_exp]

private theorem product_over_mu_integrable {g : Parameters} {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (hb : ∀ m, Measurable (b m)) (ht : g.consistent_weighting a) (h1 : ∀ m μ, a m μ ≤ 1) (h_coeff_eq_5 : ∀ m μ, b m μ ≤ 1)
    (m : ℕ) : IntegrableOn (fun μ : ℝ => (a m μ : ℝ) * b m μ / μ) (Set.Ioi 0) := by
  have hmeas : Measurable fun μ : ℝ => (a m μ : ℝ) * b m μ / μ := by
    have := ha m
    have := hb m
    fun_prop
  refine Integrable.mono' (indicator_one_over_mu_integral g).1 hmeas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
  rw [Real.norm_eq_abs]
  exact product_over_mu_indicator_bound ht h1 h_coeff_eq_5 m hμ

private theorem bilinear_integral_difference_bound {g : Parameters} {a a' : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (ha' : ∀ m, Measurable (a' m)) (ht : g.consistent_weighting a) (ht' : g.consistent_weighting a') (h1 : ∀ m μ, a m μ ≤ 1)
    (h_coeff_eq_5 : ∀ m μ, a' m μ ≤ 1) {δ : ℝ} (hδ : ∀ m μ, |(a m μ : ℝ) - a' m μ| ≤ δ) (m : ℕ) :
    (∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ) + (∫ μ in Set.Ioi (0 : ℝ), (a' m μ : ℝ) * a' m μ / μ) -
        2 * ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a' m μ / μ ≤ g.K * g.η * δ ^ 2 := by
  set u := (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ : ℝ => μ⁻¹ with hu
  have i_two_ge_one := product_over_mu_integrable ha ha ht h1 h1 m
  have alpha_plus_three_le_two_pow_i_two := product_over_mu_integrable ha' ha' ht' h_coeff_eq_5 h_coeff_eq_5 m
  have index_type_d_lower_bound_one := product_over_mu_integrable ha ha' ht h1 h_coeff_eq_5 m
  obtain ⟨valuation_prime_not_dvd, u_expression⟩ := indicator_one_over_mu_integral g
  have y2_lower_bound_by_one : IntegrableOn (fun μ : ℝ => (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ) (Set.Ioi 0) :=
    i_two_ge_one.add alpha_plus_three_le_two_pow_i_two
  rw [← integral_add i_two_ge_one alpha_plus_three_le_two_pow_i_two, ← integral_const_mul, ← integral_sub y2_lower_bound_by_one (index_type_d_lower_bound_one.const_mul 2)]
  have hbound : ∀ μ ∈ Set.Ioi (0 : ℝ),
      (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ) ≤ δ ^ 2 * u μ := by
    intro μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    have heq : (a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ) =
        ((a m μ : ℝ) - a' m μ) ^ 2 / μ := by
      field_simp
      ring
    rw [heq]
    by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [hu, Set.indicator_of_mem hI, ← div_eq_mul_inv]
      have hd := hδ m μ
      have hsq : ((a m μ : ℝ) - a' m μ) ^ 2 ≤ δ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hd 2
      exact div_le_div_of_nonneg_right hsq hμ0.le
    · rw [hu, Set.indicator_of_notMem hI, g.a_vanishes_outside_support_interval ht m hI,
        g.a_vanishes_outside_support_interval ht' m hI]
      simp
  calc ∫ μ in Set.Ioi (0 : ℝ),
        ((a m μ : ℝ) * a m μ / μ + (a' m μ : ℝ) * a' m μ / μ - 2 * ((a m μ : ℝ) * a' m μ / μ))
      ≤ ∫ μ in Set.Ioi (0 : ℝ), δ ^ 2 * u μ :=
        setIntegral_mono_on (y2_lower_bound_by_one.sub (index_type_d_lower_bound_one.const_mul 2)) (valuation_prime_not_dvd.const_mul _) measurableSet_Ioi hbound
    _ = g.K * g.η * δ ^ 2 := by
        rw [integral_const_mul, u_expression]
        ring

theorem summed_bilinear_integral_difference_bound {g : Parameters} {n : ℕ} {a a' : ℕ → ℝ → ℝ≥0} (ha : ∀ m, Measurable (a m))
    (ha' : ∀ m, Measurable (a' m)) (ht : g.consistent_weighting a) (ht' : g.consistent_weighting a') (h1 : ∀ m μ, a m μ ≤ 1)
    (h_coeff_eq_5 : ∀ m μ, a' m μ ≤ 1) {δ : ℝ} (hδ : ∀ m μ, |(a m μ : ℝ) - a' m μ| ≤ δ) :
    weighted_integral_sum_additive_combinatorics_sieve n a a + weighted_integral_sum_additive_combinatorics_sieve n a' a' - 2 * weighted_integral_sum_additive_combinatorics_sieve n a a' ≤ n * g.K * g.η * δ ^ 2 := by
  unfold weighted_integral_sum_additive_combinatorics_sieve
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  calc ∑ m ∈ Finset.range n, ((∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a m μ / μ) +
          (∫ μ in Set.Ioi (0 : ℝ), (a' m μ : ℝ) * a' m μ / μ) -
          2 * ∫ μ in Set.Ioi (0 : ℝ), (a m μ : ℝ) * a' m μ / μ)
      ≤ ∑ _m ∈ Finset.range n, (g.K * g.η * δ ^ 2 : ℝ) :=
        Finset.sum_le_sum fun m _ => bilinear_integral_difference_bound ha ha' ht ht' h1 h_coeff_eq_5 hδ m
    _ = n * g.K * g.η * δ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

theorem squared_distance_of_two_sieve_outputs (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (J : w.field_sieve_data sc q a)
    (J' : w.field_sieve_data sc q a') {X : product_finite_type → ZMod q} (hX : uniform_random_variable X) :
    dist (J.Y X) (J'.Y X) ^ 2 ≤
      weighted_integral_sum_additive_combinatorics_sieve sc.n a a + weighted_integral_sum_additive_combinatorics_sieve sc.n a' a' - 2 * weighted_integral_sum_additive_combinatorics_sieve sc.n a a' + 400 * sc.e * sc.T := by
  rw [normed_smul_metric_space.dist_sq_expansion_normed_cone_structure]
  have h1 := abs_le.1 (J.squared_norm_approx_error_bound w hX)
  have h2 := abs_le.1 (J'.squared_norm_approx_error_bound w hX)
  have h3 := abs_le.1 (J.cross_inner_product_approx w J' hX)
  have he := sc.chain_edge_lengths_positive
  have hT := sc.sc_T_lower_bound
  nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end spectral_character_approximation.entropy_partition_approximation

end
