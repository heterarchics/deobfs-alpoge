module

public import Proofs.p_adic_sieve_approximation
public import Proofs.cone_sum_interleaving
import Proofs.add_circle_log_map
import Proofs.p_adic_grid_measure

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.cone_correction_entropy_inequality
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

section bounded_coefficient_condition_additive_combinatorics_sieve

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

theorem cone_correction_pointwise_bounds (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (sieve_nonzero_cond : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ)
    (m : ℕ) (μ : ℝ) :
    (Cone.cone_correction_term k a c m μ : ℝ) + c m μ ≤ a m μ ∧ (Cone.cone_correction_term k a c m μ : ℝ) ≤ hi / k ∧
      (Cone.cone_correction_term k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hhi : 0 ≤ hi / k := div_nonneg (hlo.le.trans hlh) hk'.le
  by_cases h : a m μ = c m μ
  · exact ⟨by simp [Cone.cone_correction_term, h], by simpa [Cone.cone_correction_term, h] using hhi, by simp [Cone.cone_correction_term, h]⟩
  · have hd : (a m μ : ℝ) - c m μ ≠ 0 := by
      intro h0
      exact h (NNReal.coe_injective (by linarith))
    obtain ⟨⟨twelve_sum_le_mu, obtain_component⟩, h2, -⟩ := sieve_nonzero_cond m μ hd
    have hμ : 0 < μ := hlo.trans_le twelve_sum_le_mu
    have ht : (Cone.cone_correction_term k a c m μ : ℝ) = μ / k := by
      simp only [Cone.cone_correction_term, h, ite_false, NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
    rw [ht]
    refine ⟨?_, div_le_div_of_nonneg_right obtain_component hk'.le, rfl⟩
    have : μ / k ≤ 2 * μ / k := div_le_div_of_nonneg_right (by linarith) hk'.le
    linarith

theorem cone_splitting_preserves (hk : 0 < k) (hlo : 0 < lo) (hlh : lo ≤ hi) (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n c)
    (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (sieve_nonzero_cond : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    decreasing_truncated_sequence_prop n (a - Cone.cone_correction_term k a c) ∧ decreasing_truncated_sequence_prop n (c + Cone.cone_correction_term k a c) := by
  have htc : ∀ m μ, Cone.cone_correction_term k a c m μ + c m μ ≤ a m μ := fun m μ => by
    have := (cone_correction_pointwise_bounds hk hlo hlh sieve_nonzero_cond m μ).1
    exact_mod_cast this
  have height_one_spectrum_of_maximal : ∀ m, Measurable (Cone.cone_correction_term k a c m) := fun m => by
    unfold Cone.cone_correction_term
    exact Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ m, n ≤ m → Cone.cone_correction_term k a c m = 0 := fun m hm => by
    funext μ
    simp [Cone.cone_correction_term, ha.2.2.2 m hm, hc.2.2.2 m hm]
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨⟨fun m => (ha.1 m).sub (height_one_spectrum_of_maximal m), ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => (hc.1 m).add (height_one_spectrum_of_maximal m), ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩⟩
  · exact (tsub_le_self).trans (hB m μ)
  · simp only [Pi.sub_apply]
    calc a (m + 1) μ - Cone.cone_correction_term k a c (m + 1) μ ≤ a (m + 1) μ := tsub_le_self
      _ ≤ c m μ := (hac m μ).2
      _ ≤ a m μ - Cone.cone_correction_term k a c m μ := le_tsub_of_add_le_left (htc m μ)
  · funext μ
    simp [ha.2.2.2 m hm, house_zero_eq_zero_house_function_and_theta_polynomials m hm]
  · simp only [Pi.add_apply]
    rw [add_comm]
    exact (htc m μ).trans (hB m μ)
  · simp only [Pi.add_apply]
    calc c (m + 1) μ + Cone.cone_correction_term k a c (m + 1) μ ≤ a (m + 1) μ := by rw [add_comm]; exact htc (m + 1) μ
      _ ≤ c m μ := (hac m μ).2
      _ ≤ c m μ + Cone.cone_correction_term k a c m μ := le_self_add
  · funext μ
    simp [hc.2.2.2 m hm, house_zero_eq_zero_house_function_and_theta_polynomials m hm]

end bounded_coefficient_condition_additive_combinatorics_sieve


section Integrals

open MeasureTheory

private theorem integral_over_Ico_one_to_p {p : ℕ} (g : ℝ → ℝ) :
    ∫ μ, g μ ∂probabilistic_independence_bounds.inverse_measure_on_Ico p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
  have hm : probabilistic_independence_bounds.inverse_measure_on_Ico p = (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
      (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
  rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
    (measurable_real_toNNReal.comp measurable_inv)]
  refine setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
  have hμ0 : 0 ≤ μ⁻¹ := inv_nonneg.2 (zero_le_one.trans hμ.1)
  simp [NNReal.smul_def, Real.coe_toNNReal _ hμ0]

private theorem bounded_measurable_implies_integrable_cone_correction_entropy_inequality {p : ℕ} {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ μ, |f μ| ≤ C) : Integrable f (probabilistic_independence_bounds.inverse_measure_on_Ico p) := by
  have := entropy_decomposition_determinant.module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.cone_measure_is_finite (p := p)
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun μ => by simpa [Real.norm_eq_abs] using h μ)

private theorem indicator_product_integrable_cone_correction_entropy_inequality {p : ℕ} {I : Set ℝ} (hI : MeasurableSet I) {h : ℝ → ℝ≥0}
    (hh : Measurable h) {B : ℝ≥0} (hB : ∀ μ, h μ ≤ B) :
    Integrable (fun μ => ((I.indicator h μ : ℝ≥0) : ℝ) * (I.indicator h μ)) (probabilistic_independence_bounds.inverse_measure_on_Ico p) := by
  have hm : Measurable (I.indicator h) := hh.indicator hI
  refine bounded_measurable_implies_integrable_cone_correction_entropy_inequality (hm.coe_nnreal_real.mul hm.coe_nnreal_real) (B * B) fun μ => ?_
  have h1 : I.indicator h μ ≤ B := by
    by_cases hμ : μ ∈ I
    · rw [Set.indicator_of_mem hμ]; exact hB μ
    · rw [Set.indicator_of_notMem hμ]; exact bot_le
  have h2 : ((I.indicator h μ : ℝ≥0) : ℝ) ≤ B := by exact_mod_cast h1
  have h0 := (I.indicator h μ).2
  have hB0 := B.2
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

end Integrals

section bounded_coefficient_condition_additive_combinatorics_sieve

variable {p : ℕ} [Fact p.Prime] {n k : ℕ} {lo hi : ℝ} {a c : ℕ → ℝ → ℝ≥0}

open MeasureTheory

private theorem entropy_inequality_with_cone_correction (complex_structure_sq : entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p = Set.Ioo 1 (p : ℝ)) (hk : 0 < k)
    {f g t : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (ht : Measurable t) {B : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (htf : ∀ μ, (t μ : ℝ) + g μ ≤ f μ)
    (htd : ∀ μ, (t μ : ℝ) * ((f μ : ℝ) - g μ) = μ / k * ((f μ : ℝ) - g μ)) :
    entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) + entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) -
        2 / k * ∫ μ in entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, ((f μ : ℝ) - g μ) ≤
      entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f - t)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f - t)) +
        entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (g + t)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (g + t)) := by
  set I : Set ℝ := Set.Ioo 1 (p : ℝ) with hI
  have hIm : MeasurableSet I := measurableSet_Ioo
  have h_k_g_snd : ∀ h : ℝ → ℝ≥0, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p h = I.indicator h := fun h => by simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, complex_structure_sq, hI]
  have h_div_le_self_3 : ∀ μ, t μ ≤ f μ := fun μ => by
    have := htf μ; have := (g μ).2; exact_mod_cast (by linarith : (t μ : ℝ) ≤ f μ)
  have h_valuation_bound : ∀ μ, g μ ≤ f μ := fun μ => by
    have := htf μ; have := (t μ).2; exact_mod_cast (by linarith : (g μ : ℝ) ≤ f μ)
  set q : ℝ → ℝ := I.indicator fun μ => (t μ : ℝ) * ((f μ : ℝ) - g μ) with hq
  have h_integral_eq_2 : ∫ μ, q μ ∂probabilistic_independence_bounds.inverse_measure_on_Ico p = 1 / k * ∫ μ in entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, ((f μ : ℝ) - g μ) := by
    rw [integral_over_Ico_one_to_p, complex_structure_sq, ← integral_const_mul]
    have h1 : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ⁻¹ * q μ = I.indicator (fun μ => 1 / k * ((f μ : ℝ) - g μ)) μ := by
      intro μ hμ
      have hμ0 : μ ≠ 0 := (lt_of_lt_of_le zero_lt_one hμ.1).ne'
      by_cases h_mu_plus_i_ne_zero : μ ∈ I
      · rw [hq, Set.indicator_of_mem h_mu_plus_i_ne_zero, Set.indicator_of_mem h_mu_plus_i_ne_zero, htd μ]
        field_simp
      · rw [hq, Set.indicator_of_notMem h_mu_plus_i_ne_zero, Set.indicator_of_notMem h_mu_plus_i_ne_zero, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ico h1, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.2 Set.Ioo_subset_Ico_self]
  have iq : Integrable q (probabilistic_independence_bounds.inverse_measure_on_Ico p) := by
    refine bounded_measurable_implies_integrable_cone_correction_entropy_inequality ((ht.coe_nnreal_real.mul
      (hf.coe_nnreal_real.sub hg.coe_nnreal_real)).indicator hIm) (B * B) fun μ => ?_
    by_cases hμ : μ ∈ I
    · simp only [hq, Set.indicator_of_mem hμ]
      have h1 : (t μ : ℝ) ≤ B := by exact_mod_cast (h_div_le_self_3 μ).trans (hfB μ)
      have h2 : (f μ : ℝ) ≤ B := by exact_mod_cast hfB μ
      have h3 : (g μ : ℝ) ≤ f μ := by exact_mod_cast h_valuation_bound μ
      have h4 := (t μ).2
      have h5 := (g μ).2
      have hB0 := B.2
      exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
    · simp only [hq, Set.indicator_of_notMem hμ, abs_zero]; positivity
  have residue_field_alg_inst := indicator_product_integrable_cone_correction_entropy_inequality (p := p) hIm hf hfB
  have h_frame_closure := indicator_product_integrable_cone_correction_entropy_inequality (p := p) hIm hg fun μ => (h_valuation_bound μ).trans (hfB μ)
  have h_entropy_ineq := indicator_product_integrable_cone_correction_entropy_inequality (p := p) hIm (hf.sub ht) fun μ => tsub_le_self.trans (hfB μ)
  have h_cone_correction := indicator_product_integrable_cone_correction_entropy_inequality (p := p) hIm (hg.add ht) (B := B) fun μ => by
    have := htf μ
    have h2 : ((g μ + t μ : ℝ≥0) : ℝ) ≤ f μ := by push_cast; linarith
    exact (by exact_mod_cast h2 : g μ + t μ ≤ f μ).trans (hfB μ)
  have e1 : 2 / (k : ℝ) * ∫ μ in entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, ((f μ : ℝ) - g μ) = 2 * ∫ μ, q μ ∂probabilistic_independence_bounds.inverse_measure_on_Ico p := by
    rw [h_integral_eq_2]; ring
  have hsub := integral_sub (μ := probabilistic_independence_bounds.inverse_measure_on_Ico p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ) + ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ))
    (g := fun μ => 2 * q μ) (residue_field_alg_inst.add h_frame_closure) (iq.const_mul 2)
  have bound_add_diophantine_approximation_bounds_7 := integral_add (μ := probabilistic_independence_bounds.inverse_measure_on_Ico p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ))
    (g := fun μ => ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ)) residue_field_alg_inst h_frame_closure
  have additive := integral_add (μ := probabilistic_independence_bounds.inverse_measure_on_Ico p)
    (f := fun μ => ((I.indicator (f - t) μ : ℝ≥0) : ℝ) * (I.indicator (f - t) μ))
    (g := fun μ => ((I.indicator (g + t) μ : ℝ≥0) : ℝ) * (I.indicator (g + t) μ)) h_entropy_ineq h_cone_correction
  have norm_inv_two_complex_le_one := integral_const_mul (μ := probabilistic_independence_bounds.inverse_measure_on_Ico p) (2 : ℝ) q
  have hmono := integral_mono (μ := probabilistic_independence_bounds.inverse_measure_on_Ico p)
    (f := fun μ => ((I.indicator f μ : ℝ≥0) : ℝ) * (I.indicator f μ) +
      ((I.indicator g μ : ℝ≥0) : ℝ) * (I.indicator g μ) - 2 * q μ)
    (g := fun μ => ((I.indicator (f - t) μ : ℝ≥0) : ℝ) * (I.indicator (f - t) μ) +
      ((I.indicator (g + t) μ : ℝ≥0) : ℝ) * (I.indicator (g + t) μ))
    ((residue_field_alg_inst.add h_frame_closure).sub (iq.const_mul 2)) (h_entropy_ineq.add h_cone_correction) (fun μ => ?_)
  · unfold entropy_decomposition_determinant.module_map_teichmuller.inner_product_module_map_teichmuller
    simp only [h_k_g_snd]
    rw [e1]
    linarith
  dsimp only
  by_cases hμ : μ ∈ I
  · rw [hq]
    simp only [Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
    rw [NNReal.coe_sub (h_div_le_self_3 μ), NNReal.coe_add]
    nlinarith [sq_nonneg (t μ : ℝ)]
  · rw [hq]
    simp [Set.indicator_of_notMem hμ]

theorem cone_entropy_inequality (hW : prime_interval_and_condition_prop) (hk : 0 < k) (hlo : 0 < lo) (ha : decreasing_truncated_sequence_prop n a)
    (hc : decreasing_truncated_sequence_prop n c) (hac : ∀ m μ, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
    (sieve_nonzero_cond : ∀ m μ, (a m μ : ℝ) - c m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ) :
    Cone.cross_sum_p_adic p n a a + Cone.cross_sum_p_adic p n c c - 2 / k * sum_range_truncated_energy p n a c ≤
      Cone.cross_sum_p_adic p n (a - Cone.cone_correction_term k a c) (a - Cone.cone_correction_term k a c) +
        Cone.cross_sum_p_adic p n (c + Cone.cone_correction_term k a c) (c + Cone.cone_correction_term k a c) := by
  obtain ⟨B, hB⟩ := ha.2.1
  have h_k_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have diff_on_ball : ∀ m μ, (Cone.cone_correction_term k a c m μ : ℝ) + c m μ ≤ a m μ ∧
      (Cone.cone_correction_term k a c m μ : ℝ) * ((a m μ : ℝ) - c m μ) = μ / k * ((a m μ : ℝ) - c m μ) := by
    intro m μ
    by_cases he : a m μ = c m μ
    · have coroot_commutes_with_other_e : (a m μ : ℝ) - c m μ = 0 := by rw [he]; ring
      have height_of_finite_family_nonneg : Cone.cone_correction_term k a c m μ = 0 :=  by simp [Cone.cone_correction_term, he]
      rw [height_of_finite_family_nonneg, coroot_commutes_with_other_e, NNReal.coe_zero, zero_add, mul_zero, mul_zero]
      exact ⟨by exact_mod_cast (hac m μ).1, rfl⟩
    · have kernel_nonzero_2 : (a m μ : ℝ) - c m μ ≠ 0 := fun h0 => he (NNReal.coe_injective (by linarith))
      obtain ⟨⟨twelve_sum_le_mu, -⟩, h2, -⟩ := sieve_nonzero_cond m μ kernel_nonzero_2
      have hμ : 0 < μ := lt_of_lt_of_le hlo twelve_sum_le_mu
      have ht : (Cone.cone_correction_term k a c m μ : ℝ) = μ / k := by
        have height_eq_one_when_in_ring : Cone.cone_correction_term k a c m μ = μ.toNNReal / k := by simp [Cone.cone_correction_term, he]
        rw [height_eq_one_when_in_ring, NNReal.coe_div, Real.coe_toNNReal _ hμ.le, NNReal.coe_natCast]
      rw [ht]
      refine ⟨?_, rfl⟩
      have : μ / k ≤ 2 * μ / k := div_le_div_of_nonneg_right (by linarith) h_k_pos.le
      linarith
  have hmeas : ∀ m, Measurable (Cone.cone_correction_term k a c m) := fun m =>
    Measurable.ite (measurableSet_eq_fun (ha.1 m) (hc.1 m)) measurable_const
      (measurable_real_toNNReal.div_const _)
  unfold Cone.cross_sum_p_adic sum_range_truncated_energy
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => entropy_inequality_with_cone_correction (hW.1 p) hk (ha.1 m) (hc.1 m) (hmeas m) (hB m)
    (fun μ => (diff_on_ball m μ).1) (fun μ => (diff_on_ball m μ).2)

end bounded_coefficient_condition_additive_combinatorics_sieve


private theorem measure_of_univ_eq_log {p : ℕ} [Fact p.Prime] : (inverse_measure_on_Ico p).real Set.univ = Real.log p := by
  have h1 : (inverse_measure_on_Ico p).real Set.univ = ((inverse_measure_on_Ico p).map Real.log).real Set.univ := by
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
      MeasureTheory.Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  have nonvanishing_log_representation : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [h1, embedding_homomorphism_construction.log_pushforward_of_Ico, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero,
    ENNReal.toReal_ofReal nonvanishing_log_representation]

theorem bound_by_measure {p n : ℕ} [Fact p.Prime] {f g : ℕ → ℝ → ℝ≥0} {C : ℝ}
    (h : ∀ m μ, |(f m μ : ℝ) - g m μ| ≤ C) :
    Cone.defect_log p n f g ≤ n * (C ^ 2 * Real.log p) := by
  have := entropy_decomposition_determinant.module_map_teichmuller.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.cone_measure_is_finite (p := p)
  have hi : ∀ i, module_map_teichmuller.l2_distance_squared p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (g i)) ≤ C ^ 2 * Real.log p := by
    intro i
    have hc : ∫ _μ, (C ^ 2) ∂inverse_measure_on_Ico p = C ^ 2 * Real.log p := by
      simp only [MeasureTheory.integral_const, smul_eq_mul, measure_of_univ_eq_log]
      ring
    rw [← hc]
    refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
      (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
    have hb : |(additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f i) μ : ℝ) - additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (g i) μ| ≤ C := by
      by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
      · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
        exact h i μ
      · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, sub_self, abs_zero, NNReal.coe_zero]
        exact (abs_nonneg _).trans (h i μ)
    dsimp only
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  calc Cone.defect_log p n f g ≤ ∑ _i ∈ Finset.range n, C ^ 2 * Real.log p := Finset.sum_le_sum fun i _ => hi i
    _ = n * (C ^ 2 * Real.log p) := by simp

end additive_combinatorics_sieve.cone_correction_entropy_inequality
