module
public import Proofs.main_construction_data
public import Proofs.lattice_point_sum_bound
public import Proofs.bilinear_integral_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.orthogonality_scaled_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace integrability_scaled_function

theorem integrable_on_divided_b {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
    {N : ℕ} [NeZero N] {reindexed_Q : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (reindexed_Q γ)] (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q)
    (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (theta_automorphic_forms.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.beta_pos_x
  set C : ℝ := (theta_automorphic_forms.scaled_power_matrix.toNNReal : ℝ) with hC
  have valuation_compat_3 : 0 ≤ C := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => C / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (theta_automorphic_forms.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((theta_automorphic_forms.iterative_join i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have hb_exists : (theta_automorphic_forms.b i m μ : ℝ) = C * theta_automorphic_forms.a i m μ := by simp [structured_data.b, hC]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, hb_exists]
    have imaginary_part_inequality : (theta_automorphic_forms.a i m μ : ℝ) ≤ 1 := by exact_mod_cast theta_automorphic_forms.le_one i m μ
    have ha0 : (0 : ℝ) ≤ theta_automorphic_forms.a i m μ := NNReal.coe_nonneg _
    have h1 : (theta_automorphic_forms.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul imaginary_part_inequality hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 valuation_compat_3]
  · have h0 : theta_automorphic_forms.a i m μ = 0 := g.a_vanishes_outside_support_interval (theta_automorphic_forms.consistent_weighting_4 i) m hμ
    rw [hb_exists, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg valuation_compat_3 hβ.le) _

end integrability_scaled_function

theorem upper_bound_for_scaled_b {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
    {N : ℕ} [NeZero N] {reindexed_Q : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (reindexed_Q γ)] (theta_automorphic_forms : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N reindexed_Q)
    (h_key_result_3 : 0 < theta_automorphic_forms.scaled_power_matrix) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (h_ball_bound_2 : theta_automorphic_forms.parameter_conditions lo hi) :
    hi * sum_additive_combinatorics_sieve_3 sc.n theta_automorphic_forms.b ≤
      theta_automorphic_forms.step_infimum_submodule hi ((Finset.univ.erase theta_automorphic_forms.j).map Function.Embedding.inr) - theta_automorphic_forms.D₁ +
        hi / lo * theta_automorphic_forms.step_infimum_submodule lo (Finset.univ.map Function.Embedding.inl) := by
  classical
  have h_ceil_bound_13 : ∀ i m μ, (theta_automorphic_forms.b i m μ : ℝ) = (theta_automorphic_forms.scaled_power_matrix.toNNReal : ℝ) * theta_automorphic_forms.a i m μ := fun i m μ => by
    simp [structured_data.b]
  have hd : ∀ m μ, ((theta_automorphic_forms.b (none, theta_automorphic_forms.τ) m μ : ℝ) - theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) m μ) ≠ 0 →
      lo ≤ μ ∧ μ ≤ hi := by
    intro m μ h
    refine h_ball_bound_2 m μ fun h' => h ?_
    rw [h_ceil_bound_13, h_ceil_bound_13, ← mul_sub, h', mul_zero]
  have hint := fun i m => integrability_scaled_function.integrable_on_divided_b theta_automorphic_forms i m
  have h_sum_integral : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((theta_automorphic_forms.b (none, theta_automorphic_forms.τ) m μ : ℝ) - theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) m μ) * min hi μ / μ) = theta_automorphic_forms.D₁ := by
    unfold structured_data.D₁ integrated_difference_real
    refine Finset.sum_congr rfl fun m _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : ((theta_automorphic_forms.b (none, theta_automorphic_forms.τ) m μ : ℝ) - theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div]
    · rw [min_eq_right (hd m μ h).2, mul_div_assoc, div_self hμ0.ne', mul_one]
  have sum_range_integral : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((theta_automorphic_forms.b (none, theta_automorphic_forms.τ) m μ : ℝ) - theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) m μ) * min lo μ / μ) =
      lo * (single_weight_integral_sum sc.n (theta_automorphic_forms.b (none, theta_automorphic_forms.τ)) - single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ))) := by
    unfold single_weight_integral_sum
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    rw [← sub_div]
    by_cases h : ((theta_automorphic_forms.b (none, theta_automorphic_forms.τ) m μ : ℝ) - theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h).1]
      ring
  have h_step_infimum_2 : theta_automorphic_forms.step_infimum_submodule hi ((Finset.univ.erase theta_automorphic_forms.j).map Function.Embedding.inr) - theta_automorphic_forms.D₁ =
      hi * ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), τ')) +
        hi * ∑ b' ∈ Finset.univ.erase theta_automorphic_forms.j, ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr b'), τ')) := by
    unfold structured_data.step_infimum_submodule
    rw [h_sum_integral, Finset.sum_map]
    simp only [Function.Embedding.inr_apply]
    ring
  have hq : hi / lo * lo = hi := div_mul_cancel₀ hi hlo.ne'
  have h_step_infimum : hi / lo * theta_automorphic_forms.step_infimum_submodule lo (Finset.univ.map Function.Embedding.inl) =
      hi * ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), τ')) +
        hi * (single_weight_integral_sum sc.n (theta_automorphic_forms.b (none, theta_automorphic_forms.τ)) - single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ))) +
        hi * ∑ a', ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inl a'), τ')) := by
    unfold structured_data.step_infimum_submodule
    rw [sum_range_integral, Finset.sum_map]
    simp only [Function.Embedding.inl_apply]
    linear_combination (∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), τ')) +
        (single_weight_integral_sum sc.n (theta_automorphic_forms.b (none, theta_automorphic_forms.τ)) - single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ))) +
        ∑ a', ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inl a'), τ'))) * hq
  have hsplit : ∑ b', ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr b'), τ')) =
      ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), τ')) +
        ∑ b' ∈ Finset.univ.erase theta_automorphic_forms.j, ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr b'), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun b' => ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr b'), τ')))
      (Finset.mem_univ theta_automorphic_forms.j)).symm
  have top_val_eq : sum_additive_combinatorics_sieve_3 sc.n theta_automorphic_forms.b =
      ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (none, τ')) + ∑ a', ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inl a'), τ')) +
        (∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), τ')) +
          ∑ b' ∈ Finset.univ.erase theta_automorphic_forms.j, ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr b'), τ'))) := by
    unfold sum_additive_combinatorics_sieve_3
    simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
    linarith [hsplit]
  have norm_from_origin_bound_4 : ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (none, τ')) = single_weight_integral_sum sc.n (theta_automorphic_forms.b (none, theta_automorphic_forms.τ)) +
      ∑ τ' ∈ Finset.univ.erase theta_automorphic_forms.τ, single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => single_weight_integral_sum sc.n (theta_automorphic_forms.b (none, τ')))
      (Finset.mem_univ theta_automorphic_forms.τ)]
    congr 1
    refine Finset.sum_congr rfl fun τ' hτ' => ?_
    have h := theta_automorphic_forms.eq τ' (Finset.ne_of_mem_erase hτ')
    have hb : theta_automorphic_forms.b (none, τ') = theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), τ') := by
      funext m μ
      show theta_automorphic_forms.scaled_power_matrix.toNNReal * theta_automorphic_forms.a (none, τ') m μ = theta_automorphic_forms.scaled_power_matrix.toNNReal * theta_automorphic_forms.a (some (.inr theta_automorphic_forms.j), τ') m μ
      rw [h]
    exact congrArg (single_weight_integral_sum sc.n) hb
  have sum_eq_target : ∑ τ', single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), τ')) =
      single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), theta_automorphic_forms.τ)) +
        ∑ τ' ∈ Finset.univ.erase theta_automorphic_forms.τ, single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => single_weight_integral_sum sc.n (theta_automorphic_forms.b (some (.inr theta_automorphic_forms.j), τ')))
      (Finset.mem_univ theta_automorphic_forms.τ)).symm
  refine le_of_eq ?_
  linear_combination hi * top_val_eq - h_step_infimum_2 - h_step_infimum + hi * norm_from_origin_bound_4 - hi * sum_eq_target

end additive_combinatorics_sieve.Field.field_galois_approximation.orthogonality_scaled_bound
