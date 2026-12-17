module
public import Proofs.field_galois_weight_data
public import Proofs.lattice_point_sum_bound
public import Proofs.bilinear_form_integral_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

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
    {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C)
    (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (signed_divisors.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.beta_pos_x
  set C : ℝ := (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal : ℝ) with hC
  have valuation_compat_2 : 0 ≤ C := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => C / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (signed_divisors.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((signed_divisors.iterative_join i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have hb_exists : (signed_divisors.b i m μ : ℝ) = C * signed_divisors.a i m μ := by simp [structured_data.b, hC]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, hb_exists]
    have imaginary_part_inequality : (signed_divisors.a i m μ : ℝ) ≤ 1 := by exact_mod_cast signed_divisors.le_one i m μ
    have ha0 : (0 : ℝ) ≤ signed_divisors.a i m μ := NNReal.coe_nonneg _
    have h1 : (signed_divisors.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul imaginary_part_inequality hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 valuation_compat_2]
  · have h0 : signed_divisors.a i m μ = 0 := g.a_vanishes_outside_support_interval (signed_divisors.consistent_weighting_4 i) m hμ
    rw [hb_exists, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg valuation_compat_2 hβ.le) _

end integrability_scaled_function

theorem upper_bound_for_scaled_b {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp]
    {N : ℕ} [NeZero N] {algebraic_closure_Q_in_C : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] (signed_divisors : structured_data w sc g c σ₀ σ₁ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C)
    (h_key_result_3 : 0 < signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function) {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (h_ball_bound_2 : signed_divisors.parameter_conditions lo hi) :
    hi * sum_additive_combinatorics_sieve_3 sc.n signed_divisors.b ≤
      signed_divisors.atom_collection hi ((Finset.univ.erase signed_divisors.j).map Function.Embedding.inr) - signed_divisors.D₁ +
        hi / lo * signed_divisors.atom_collection lo (Finset.univ.map Function.Embedding.inl) := by
  classical
  have h_ceil_bound_4 : ∀ i m μ, (signed_divisors.b i m μ : ℝ) = (signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal : ℝ) * signed_divisors.a i m μ := fun i m μ => by
    simp [structured_data.b]
  have hd : ∀ m μ, ((signed_divisors.b (none, signed_divisors.τ) m μ : ℝ) - signed_divisors.b (some (.inr signed_divisors.j), signed_divisors.τ) m μ) ≠ 0 →
      lo ≤ μ ∧ μ ≤ hi := by
    intro m μ h
    refine h_ball_bound_2 m μ fun h' => h ?_
    rw [h_ceil_bound_4, h_ceil_bound_4, ← mul_sub, h', mul_zero]
  have hint := fun i m => integrability_scaled_function.integrable_on_divided_b signed_divisors i m
  have h_sum_integral : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((signed_divisors.b (none, signed_divisors.τ) m μ : ℝ) - signed_divisors.b (some (.inr signed_divisors.j), signed_divisors.τ) m μ) * min hi μ / μ) = signed_divisors.D₁ := by
    unfold structured_data.D₁ integrated_difference_real
    refine Finset.sum_congr rfl fun m _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : ((signed_divisors.b (none, signed_divisors.τ) m μ : ℝ) - signed_divisors.b (some (.inr signed_divisors.j), signed_divisors.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div]
    · rw [min_eq_right (hd m μ h).2, mul_div_assoc, div_self hμ0.ne', mul_one]
  have sum_range_integral : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((signed_divisors.b (none, signed_divisors.τ) m μ : ℝ) - signed_divisors.b (some (.inr signed_divisors.j), signed_divisors.τ) m μ) * min lo μ / μ) =
      lo * (single_weight_integral_sum sc.n (signed_divisors.b (none, signed_divisors.τ)) - single_weight_integral_sum sc.n (signed_divisors.b (some (.inr signed_divisors.j), signed_divisors.τ))) := by
    unfold single_weight_integral_sum
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    rw [← sub_div]
    by_cases h : ((signed_divisors.b (none, signed_divisors.τ) m μ : ℝ) - signed_divisors.b (some (.inr signed_divisors.j), signed_divisors.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h).1]
      ring
  have h_step_infimum_2 : signed_divisors.atom_collection hi ((Finset.univ.erase signed_divisors.j).map Function.Embedding.inr) - signed_divisors.D₁ =
      hi * ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some (.inr signed_divisors.j), τ')) +
        hi * ∑ b' ∈ Finset.univ.erase signed_divisors.j, ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some (.inr b'), τ')) := by
    unfold structured_data.atom_collection
    rw [h_sum_integral, Finset.sum_map]
    simp only [Function.Embedding.inr_apply]
    ring
  have hq : hi / lo * lo = hi := div_mul_cancel₀ hi hlo.ne'
  have h_step_infimum : hi / lo * signed_divisors.atom_collection lo (Finset.univ.map Function.Embedding.inl) =
      hi * ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some (.inr signed_divisors.j), τ')) +
        hi * (single_weight_integral_sum sc.n (signed_divisors.b (none, signed_divisors.τ)) - single_weight_integral_sum sc.n (signed_divisors.b (some (.inr signed_divisors.j), signed_divisors.τ))) +
        hi * ∑ a', ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some (.inl a'), τ')) := by
    unfold structured_data.atom_collection
    rw [sum_range_integral, Finset.sum_map]
    simp only [Function.Embedding.inl_apply]
    linear_combination (∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some (.inr signed_divisors.j), τ')) +
        (single_weight_integral_sum sc.n (signed_divisors.b (none, signed_divisors.τ)) - single_weight_integral_sum sc.n (signed_divisors.b (some (.inr signed_divisors.j), signed_divisors.τ))) +
        ∑ a', ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some (.inl a'), τ'))) * hq
  have hsplit : ∑ b', ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some (.inr b'), τ')) =
      ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some (.inr signed_divisors.j), τ')) +
        ∑ b' ∈ Finset.univ.erase signed_divisors.j, ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some (.inr b'), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun b' => ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some (.inr b'), τ')))
      (Finset.mem_univ signed_divisors.j)).symm
  have top_val_eq : sum_additive_combinatorics_sieve_3 sc.n signed_divisors.b =
      ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (none, τ')) + ∑ a', ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some (.inl a'), τ')) +
        (∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some (.inr signed_divisors.j), τ')) +
          ∑ b' ∈ Finset.univ.erase signed_divisors.j, ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some (.inr b'), τ'))) := by
    unfold sum_additive_combinatorics_sieve_3
    simp only [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
    linarith [hsplit]
  have norm_from_origin_bound : ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (none, τ')) = single_weight_integral_sum sc.n (signed_divisors.b (none, signed_divisors.τ)) +
      ∑ τ' ∈ Finset.univ.erase signed_divisors.τ, single_weight_integral_sum sc.n (signed_divisors.b (some (.inr signed_divisors.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => single_weight_integral_sum sc.n (signed_divisors.b (none, τ')))
      (Finset.mem_univ signed_divisors.τ)]
    congr 1
    refine Finset.sum_congr rfl fun τ' hτ' => ?_
    have h := signed_divisors.eq τ' (Finset.ne_of_mem_erase hτ')
    have hb : signed_divisors.b (none, τ') = signed_divisors.b (some (.inr signed_divisors.j), τ') := by
      funext m μ
      show signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal * signed_divisors.a (none, τ') m μ = signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal * signed_divisors.a (some (.inr signed_divisors.j), τ') m μ
      rw [h]
    exact congrArg (single_weight_integral_sum sc.n) hb
  have sum_eq_target : ∑ τ', single_weight_integral_sum sc.n (signed_divisors.b (some (.inr signed_divisors.j), τ')) =
      single_weight_integral_sum sc.n (signed_divisors.b (some (.inr signed_divisors.j), signed_divisors.τ)) +
        ∑ τ' ∈ Finset.univ.erase signed_divisors.τ, single_weight_integral_sum sc.n (signed_divisors.b (some (.inr signed_divisors.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => single_weight_integral_sum sc.n (signed_divisors.b (some (.inr signed_divisors.j), τ')))
      (Finset.mem_univ signed_divisors.τ)).symm
  refine le_of_eq ?_
  linear_combination hi * top_val_eq - h_step_infimum_2 - h_step_infimum + hi * norm_from_origin_bound - hi * sum_eq_target

end additive_combinatorics_sieve.Field.field_galois_approximation.orthogonality_scaled_bound
