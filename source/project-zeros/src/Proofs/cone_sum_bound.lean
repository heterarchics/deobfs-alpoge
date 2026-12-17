module

public import Proofs.cone_error_bound_2
public import Proofs.cone_decomposition_validity
public import Proofs.cone_entropy_shift_identity

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime]

theorem cone_sum_bound_additive_combinatorics_sieve (hW : prime_interval_and_condition_prop) {n : ℕ} {T homogeneous_approximation lo hi : ℝ} (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ β, decreasing_truncated_sequence_prop n (A β)) {α γ : σ} (hαγ : α ≠ γ) {k : ℕ} (hk : 3 ≤ k) (hhi : hi ≤ homogeneous_approximation)
    (hac : ∀ i, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p, A γ i μ ≤ A α i μ ∧ A α (i + 1) μ ≤ A γ i μ)
    (sieve_nonzero_cond : ∀ m μ, (A α m μ : ℝ) - A γ m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ (A α m μ : ℝ) - A γ m μ ∧
      (A α m μ : ℝ) - A γ m μ ≤ μ) (hlo : 0 < lo) (hlh : lo ≤ hi) :
    (k : ℝ) * √(∑ β, Cone.defect_log p n ((Function.update (Function.update A α (A α - Cone.cone_correction_term k (A α) (A γ))) γ
        (A γ + Cone.cone_correction_term k (A α) (A γ))) β) (A β)) ≤ 2 * homogeneous_approximation * T := by
  set s := Cone.cone_correction_term k (A α) (A γ) with h_s_def
  set A' := Function.update (Function.update A α (A α - s)) γ (A γ + s) with h_adjoin_def
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h_ratio_nonneg : 0 < hi := lt_of_lt_of_le hlo hlh
  have b_le_approximation : 0 < homogeneous_approximation := lt_of_lt_of_le h_ratio_nonneg hhi
  set cc : ℝ := hi / (k : ℝ) ^ 2 with h_cc_def_2
  have h_const_rank : 0 ≤ cc := div_nonneg h_ratio_nonneg.le (sq_nonneg _)
  have existence_special_eigenvector : ∀ i μ, (s i μ : ℝ) ≠ 0 → lo ≤ μ ∧ μ ≤ hi ∧ (s i μ : ℝ) = μ / k := by
    intro i μ h
    have kernel_nonzero_2 : A α i μ ≠ A γ i μ := by
      intro he; apply h; simp [h_s_def, Cone.cone_correction_term, he]
    have hg : (A α i μ : ℝ) - A γ i μ ≠ 0 := sub_ne_zero.mpr (NNReal.coe_injective.ne kernel_nonzero_2)
    obtain ⟨⟨h1, h2⟩, -, -⟩ := sieve_nonzero_cond i μ hg
    refine ⟨h1, h2, ?_⟩
    simp only [h_s_def, Cone.cone_correction_term, if_neg kernel_nonzero_2, NNReal.coe_div,
      Real.coe_toNNReal _ (hlo.le.trans h1), NNReal.coe_natCast]
  have hw : ∀ i μ (x : ℝ), 0 ≤ x → x ≤ s i μ → μ⁻¹ * x ^ 2 ≤ (Set.Icc lo hi).indicator (fun _ => cc) μ := by
    intro i μ x hx0 hxs
    by_cases h : (s i μ : ℝ) = 0
    · have hx : x = 0 := le_antisymm (h ▸ hxs) hx0
      rw [hx]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      exact Set.indicator_nonneg (fun _ _ => h_const_rank) μ
    · obtain ⟨h1, h2, h3⟩ := existence_special_eigenvector i μ h
      have hμ : 0 < μ := hlo.trans_le h1
      rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨h1, h2⟩)]
      have hxk : x ≤ μ / k := h3 ▸ hxs
      calc μ⁻¹ * x ^ 2 ≤ μ⁻¹ * (μ / k) ^ 2 := by gcongr
        _ = μ / (k : ℝ) ^ 2 := by field_simp
        _ ≤ cc := by rw [h_cc_def_2]; gcongr
  have hconv : ∀ g : ℝ → ℝ, ∫ μ, g μ ∂inverse_measure_on_Ico p = ∫ μ in Set.Ico (1 : ℝ) p, μ⁻¹ * g μ := by
    intro g
    have hm : inverse_measure_on_Ico p = (MeasureTheory.volume.restrict (Set.Ico (1 : ℝ) p)).withDensity
        (fun μ => ((Real.toNNReal μ⁻¹ : ℝ≥0) : ENNReal)) := rfl
    rw [hm, integral_withDensity_eq_integral_smul (f := fun μ : ℝ => Real.toNNReal μ⁻¹)
      (measurable_real_toNNReal.comp measurable_inv)]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun μ hμ => ?_
    simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (inv_nonneg.mpr (zero_le_one.trans hμ.1))]
  set J : ℝ := ∫ μ in Set.Ico (1 : ℝ) p, (Set.Icc lo hi).indicator (fun _ => cc) μ with hj_def
  have hD : ∀ (f g : ℝ → ℝ≥0) (i : ℕ), (∀ μ, |(f μ : ℝ) - g μ| ≤ s i μ) → entropy_decomposition_determinant.module_map_teichmuller.l2_distance_squared p f g ≤ J := by
    intro f g i hfg
    show ∫ μ, ((f μ : ℝ) - g μ) ^ 2 ∂inverse_measure_on_Ico p ≤ J
    rw [hconv, hj_def]
    refine MeasureTheory.integral_mono_of_nonneg ?_
      ((MeasureTheory.integrable_const cc).indicator measurableSet_Icc) ?_
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ico] with μ hμ
      exact mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hμ.1)) (sq_nonneg _)
    · filter_upwards with μ
      rw [← sq_abs]
      exact hw i μ _ (abs_nonneg _) (hfg μ)
  have left_kernel_of_one_minus_eps : J ≤ hi ^ 2 / (k : ℝ) ^ 2 := by
    rw [hj_def, MeasureTheory.integral_indicator_const _ measurableSet_Icc, smul_eq_mul,
      MeasureTheory.measureReal_restrict_apply measurableSet_Icc]
    calc MeasureTheory.volume.real (Set.Icc lo hi ∩ Set.Ico 1 (p : ℝ)) * cc ≤ (hi - lo) * cc := by
          gcongr
          calc _ ≤ MeasureTheory.volume.real (Set.Icc lo hi) := MeasureTheory.measureReal_mono Set.inter_subset_left measure_Icc_lt_top.ne
            _ = hi - lo := Real.volume_real_Icc_of_le hlh
      _ ≤ hi * cc := by gcongr; linarith
      _ = hi ^ 2 / (k : ℝ) ^ 2 := by rw [h_cc_def_2]; ring
  have update_eq_add : A' γ = A γ + s := by rw [h_adjoin_def, Function.update_self]
  have h_a_prime_eq : A' α = A α - s := by rw [h_adjoin_def, Function.update_of_ne hαγ, Function.update_self]
  have a_prime_eq_a : ∀ β, β ≠ α → β ≠ γ → A' β = A β := by
    intro β hβα h_beta_eq_gamma; rw [h_adjoin_def, Function.update_of_ne h_beta_eq_gamma, Function.update_of_ne hβα]
  have step_diff_bound : ∀ i μ, |(additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((A α - s) i) μ : ℝ) - additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A α i) μ| ≤ s i μ := by
    intro i μ
    by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, Pi.sub_apply]
      have h1 : ((A α i μ - s i μ : ℝ≥0) : ℝ) ≤ A α i μ := NNReal.coe_le_coe.mpr tsub_le_self
      have h2 : (A α i μ : ℝ) ≤ ((A α i μ - s i μ : ℝ≥0) : ℝ) + s i μ := by exact_mod_cast le_tsub_add
      exact abs_le.mpr ⟨by linarith, by linarith [NNReal.coe_nonneg (s i μ)]⟩
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
  have h_step_bound_3 : ∀ i μ, |(additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p ((A γ + s) i) μ : ℝ) - additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A γ i) μ| ≤ s i μ := by
    intro i μ
    by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, Pi.add_apply]
      rw [NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg _)]
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
  have hsum : ∑ β, Cone.defect_log p n (A' β) (A β) ≤ 2 * (n * J) := by
    calc ∑ β, Cone.defect_log p n (A' β) (A β)
        ≤ ∑ β, ((if β = α then (n : ℝ) * J else 0) + (if β = γ then (n : ℝ) * J else 0)) := by
          refine Finset.sum_le_sum fun β _ => ?_
          by_cases h_beta_eq_gamma : β = γ
          · rw [h_beta_eq_gamma, if_neg (Ne.symm hαγ), if_pos rfl, zero_add, update_eq_add]
            calc Cone.defect_log p n (A γ + s) (A γ) ≤ ∑ _i ∈ Finset.range n, J :=
                  Finset.sum_le_sum fun i _ => hD _ _ i (h_step_bound_3 i)
              _ = n * J := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          by_cases hβα : β = α
          · rw [hβα, if_pos rfl, if_neg hαγ, add_zero, h_a_prime_eq]
            calc Cone.defect_log p n (A α - s) (A α) ≤ ∑ _i ∈ Finset.range n, J :=
                  Finset.sum_le_sum fun i _ => hD _ _ i (step_diff_bound i)
              _ = n * J := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          · rw [if_neg hβα, if_neg h_beta_eq_gamma, add_zero, a_prime_eq_a β hβα h_beta_eq_gamma]
            exact le_of_eq (by simp [Cone.defect_log, entropy_decomposition_determinant.module_map_teichmuller.l2_distance_squared])
      _ = 2 * (n * J) := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have h_log_le_pj : 1 / 2 ≤ Real.log p :=
    (by linarith [Real.log_two_gt_d9] : (1 : ℝ) / 2 ≤ Real.log 2).trans (Real.log_le_log (by norm_num) hp2)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn2 : (n : ℝ) ≤ 2 * T ^ 2 := by nlinarith
  have hX : 0 ≤ 2 * homogeneous_approximation * T / k := div_nonneg (by nlinarith) transition_matrix_existence.le
  have hfin : ∑ β, Cone.defect_log p n (A' β) (A β) ≤ (2 * homogeneous_approximation * T / k) ^ 2 := by
    have card_bound_11 : hi ^ 2 ≤ homogeneous_approximation ^ 2 := pow_le_pow_left₀ h_ratio_nonneg.le hhi 2
    have hnB : 2 * (n : ℝ) * homogeneous_approximation ^ 2 ≤ 2 ^ 2 * homogeneous_approximation ^ 2 * T ^ 2 := by
      have := mul_le_mul_of_nonneg_left hn2 (sq_nonneg homogeneous_approximation); nlinarith
    calc ∑ β, Cone.defect_log p n (A' β) (A β) ≤ 2 * (n * J) := hsum
      _ ≤ 2 * (n * (hi ^ 2 / (k : ℝ) ^ 2)) := by gcongr
      _ ≤ 2 * (n * (homogeneous_approximation ^ 2 / (k : ℝ) ^ 2)) := by gcongr
      _ = (2 * (n : ℝ) * homogeneous_approximation ^ 2) / (k : ℝ) ^ 2 := by ring
      _ ≤ (2 ^ 2 * homogeneous_approximation ^ 2 * T ^ 2) / (k : ℝ) ^ 2 := by gcongr
      _ = (2 * homogeneous_approximation * T / k) ^ 2 := by rw [div_pow]; ring
  calc (k : ℝ) * √(∑ β, Cone.defect_log p n (A' β) (A β)) ≤ k * √((2 * homogeneous_approximation * T / k) ^ 2) := by gcongr
    _ = k * (2 * homogeneous_approximation * T / k) := by rw [Real.sqrt_sq hX]
    _ = 2 * homogeneous_approximation * T := by field_simp

end additive_combinatorics_sieve
