module
public import Proofs.field_sieve_height_constructions
public import Proofs.bilinear_form_integral_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds.field_sieve_integrability_sum_decomposition

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C] {p : transcendental_witness L}
  (D : matrix_step_function_data_structure w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p)

theorem integrable_on_divided_b (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (D.signed_divisors.b i m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ : 0 < g.β := g.beta_pos_x
  set K : ℝ := (D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal : ℝ) with hK
  have hK0 : 0 ≤ K := NNReal.coe_nonneg _
  have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ : ℝ => K / g.β)) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hmeas : Measurable fun μ : ℝ => (D.signed_divisors.b i m μ : ℝ) / μ :=
    ((measurable_const.mul ((D.signed_divisors.iterative_join i).1 m)).coe_nnreal_real).div measurable_id
  refine (hg.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun μ => ?_)).integrableOn
  have hb_exists : (D.signed_divisors.b i m μ : ℝ) = K * D.signed_divisors.a i m μ := by simp [structured_data.b, hK]
  by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [Set.indicator_of_mem hμ, Real.norm_eq_abs, abs_div]
    have hμ0 : 0 < μ := lt_trans hβ hμ.1
    rw [abs_of_pos hμ0, abs_of_nonneg (NNReal.coe_nonneg _), div_le_div_iff₀ hμ0 hβ, hb_exists]
    have imaginary_part_inequality : (D.signed_divisors.a i m μ : ℝ) ≤ 1 := by exact_mod_cast D.signed_divisors.le_one i m μ
    have ha0 : (0 : ℝ) ≤ D.signed_divisors.a i m μ := NNReal.coe_nonneg _
    have h1 : (D.signed_divisors.a i m μ : ℝ) * g.β ≤ 1 * μ := mul_le_mul imaginary_part_inequality hμ.1.le hβ.le zero_le_one
    nlinarith [mul_le_mul_of_nonneg_left h1 hK0]
  · have h0 : D.signed_divisors.a i m μ = 0 := g.a_vanishes_outside_support_interval (D.signed_divisors.consistent_weighting_4 i) m hμ
    rw [hb_exists, h0, NNReal.coe_zero, mul_zero, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => div_nonneg hK0 hβ.le) _

theorem integral_b_equals_constant_times_a (i : Option (σ₀ ⊕ Unit) × (L ≃ₐ[ℚ] L)) :
    single_weight_integral_sum sc.n (D.signed_divisors.b i) = D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * single_weight_integral_sum sc.n (D.signed_divisors.a i) := by
  have h_sup_nonneg : 0 ≤ D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := le_trans g.beta_pos_x.le D.signed_divisors.beta_le_complexity
  unfold single_weight_integral_sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
  simp only [structured_data.b, NNReal.coe_mul, Real.coe_toNNReal _ h_sup_nonneg]
  ring

theorem sum_decomposition_none_some (A : Finset (σ₀ ⊕ Unit)) :
    D.signed_divisors.atom_collection D.lo A = D.lo * ∑ τ', single_weight_integral_sum sc.n (D.signed_divisors.b (none, τ')) +
      D.lo * ∑ γ ∈ A, ∑ τ', single_weight_integral_sum sc.n (D.signed_divisors.b (some γ, τ')) := by
  classical
  have hd : ∀ m μ, ((D.signed_divisors.b (none, D.signed_divisors.τ) m μ : ℝ) - D.signed_divisors.b (some (.inr D.signed_divisors.j), D.signed_divisors.τ) m μ) ≠ 0 →
      D.lo ≤ μ := by
    intro m μ h
    refine (D.holds_for_small_eta m μ fun h' => h ?_).1
    simp only [structured_data.b, NNReal.coe_mul]
    rw [← mul_sub, h', mul_zero]
  have h_k_g_snd : ∑ m ∈ Finset.range sc.n, (∫ μ in Set.Ioi (0 : ℝ),
      ((D.signed_divisors.b (none, D.signed_divisors.τ) m μ : ℝ) - D.signed_divisors.b (some (.inr D.signed_divisors.j), D.signed_divisors.τ) m μ) * min D.lo μ / μ) =
      D.lo * (single_weight_integral_sum sc.n (D.signed_divisors.b (none, D.signed_divisors.τ)) - single_weight_integral_sum sc.n (D.signed_divisors.b (some (.inr D.signed_divisors.j), D.signed_divisors.τ))) := by
    unfold single_weight_integral_sum
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_sub (integrable_on_divided_b D _ m) (integrable_on_divided_b D _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ _ => ?_
    rw [← sub_div]
    by_cases h : ((D.signed_divisors.b (none, D.signed_divisors.τ) m μ : ℝ) - D.signed_divisors.b (some (.inr D.signed_divisors.j), D.signed_divisors.τ) m μ) = 0
    · simp only [h, zero_mul, zero_div, mul_zero]
    · rw [min_eq_left (hd m μ h)]
      ring
  have hb : ∀ τ', τ' ≠ D.signed_divisors.τ → D.signed_divisors.b (none, τ') = D.signed_divisors.b (some (.inr D.signed_divisors.j), τ') := fun τ' h => by
    funext m μ
    show D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal * D.signed_divisors.a (none, τ') m μ = D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function.toNNReal * D.signed_divisors.a (some (.inr D.signed_divisors.j), τ') m μ
    rw [D.signed_divisors.eq τ' h]
  have norm_from_origin_bound : ∑ τ', single_weight_integral_sum sc.n (D.signed_divisors.b (none, τ')) = single_weight_integral_sum sc.n (D.signed_divisors.b (none, D.signed_divisors.τ)) +
      ∑ τ' ∈ Finset.univ.erase D.signed_divisors.τ, single_weight_integral_sum sc.n (D.signed_divisors.b (some (.inr D.signed_divisors.j), τ')) := by
    rw [← Finset.add_sum_erase Finset.univ (fun τ' => single_weight_integral_sum sc.n (D.signed_divisors.b (none, τ')))
      (Finset.mem_univ D.signed_divisors.τ)]
    congr 1
    exact Finset.sum_congr rfl fun τ' hτ' => by rw [hb τ' (Finset.ne_of_mem_erase hτ')]
  have sum_eq_target : ∑ τ', single_weight_integral_sum sc.n (D.signed_divisors.b (some (.inr D.signed_divisors.j), τ')) =
      single_weight_integral_sum sc.n (D.signed_divisors.b (some (.inr D.signed_divisors.j), D.signed_divisors.τ)) +
        ∑ τ' ∈ Finset.univ.erase D.signed_divisors.τ, single_weight_integral_sum sc.n (D.signed_divisors.b (some (.inr D.signed_divisors.j), τ')) :=
    (Finset.add_sum_erase Finset.univ (fun τ' => single_weight_integral_sum sc.n (D.signed_divisors.b (some (.inr D.signed_divisors.j), τ')))
      (Finset.mem_univ D.signed_divisors.τ)).symm
  unfold structured_data.atom_collection
  rw [h_k_g_snd]
  linear_combination D.lo * sum_eq_target - D.lo * norm_from_origin_bound

theorem sum_over_inl_univ : D.signed_divisors.atom_collection D.lo (Finset.univ.map Function.Embedding.inl) = D.lo * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * D.extended_sum_with_sigma := by
  rw [sum_decomposition_none_some, Finset.sum_map]
  simp only [Function.Embedding.inl_apply, integral_b_equals_constant_times_a, ← Finset.mul_sum]
  unfold matrix_step_function_data_structure.extended_sum_with_sigma matrix_step_function_data_structure.base_sum_none
  ring

theorem sum_over_empty : D.signed_divisors.atom_collection D.lo ∅ = D.lo * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * D.base_sum_none := by
  rw [sum_decomposition_none_some]
  simp only [Finset.sum_empty, mul_zero, add_zero, integral_b_equals_constant_times_a, ← Finset.mul_sum]
  unfold matrix_step_function_data_structure.base_sum_none
  ring

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.field_sieve_quadratic_bounds.field_sieve_integrability_sum_decomposition
