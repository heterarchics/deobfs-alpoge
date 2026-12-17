module
public import Proofs.height_bounds_constructions
public import Proofs.bilinear_form_integral_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.integrability_and_measure

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

theorem integrable_on_positive_reals_field_sieve_integrability_measure {g : Parameters} {a : ℕ → ℝ → ℝ≥0} (ht : g.consistent_weighting a)
    (h1 : ∀ m μ, a m μ ≤ 1) (hm : ∀ m, Measurable (a m)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (a m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ := g.beta_pos_x
  set u : ℝ → ℝ := (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ => μ⁻¹ with hu
  have hu_int : IntegrableOn u (Set.Ioi 0) := by
    have : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) := by
      have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β (g.β * Real.exp (g.K * g.η))) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (this.integrable_indicator measurableSet_Ioc).integrableOn
  have hf_meas : Measurable fun μ : ℝ => (a m μ : ℝ) / μ := by
    have := hm m
    fun_prop
  refine Integrable.mono' hu_int hf_meas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
  have hμ0 : (0 : ℝ) < μ := hμ
  have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 hμ0.le)]
  by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [hu, Set.indicator_of_mem hI]
    have h_coeff_eq_15 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
    rw [div_eq_mul_inv]
    have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ0.le
    nlinarith
  · rw [hu, Set.indicator_of_notMem hI, g.a_vanishes_outside_support_interval ht m hI]
    simp

theorem scalar_mul_field_sieve_integrability_measure (n : ℕ) {A : ℝ} (hA : 0 ≤ A) (a : ℕ → ℝ → ℝ≥0) :
    single_weight_integral_sum n (fun m μ => A.toNNReal * a m μ) = A * single_weight_integral_sum n a := by
  unfold single_weight_integral_sum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hA, mul_div_assoc]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {g : Parameters} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {witt_vector_root_data hp_decomp : Type} [Fintype witt_vector_root_data] [DecidableEq witt_vector_root_data] [Fintype hp_decomp] [DecidableEq hp_decomp] {N : ℕ} [NeZero N]
  {algebraic_closure_Q_in_C : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (algebraic_closure_Q_in_C γ)] {C : Type} [Fintype C] [DecidableEq C]
  {p : transcendental_witness L} (D : field_construction_data_main_existence_theorem_3 w sc g c σ₀ witt_vector_root_data hp_decomp N algebraic_closure_Q_in_C C p)

theorem sum_over_empty (t : ℝ) (height_of_finite_family_nonneg : 0 ≤ t) (ht : t ≤ D.lo) : D.signed_divisors.atom_collection t ∅ = t * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * D.base_sum_none := by
  have h_key_result_3 : 0 ≤ D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function := le_trans g.beta_pos_x.le D.signed_divisors.beta_le_complexity
  have hint : ∀ i m, IntegrableOn (fun μ : ℝ => (D.signed_divisors.a i m μ : ℝ) / μ) (Set.Ioi 0) := fun i m =>
    integrable_on_positive_reals_field_sieve_integrability_measure (D.signed_divisors.consistent_weighting_4 i) (D.signed_divisors.le_one i) (D.signed_divisors.iterative_join i).1 m
  have h_k_g_snd : ∀ m, (∫ μ in Set.Ioi (0 : ℝ),
      ((D.signed_divisors.b (none, D.signed_divisors.τ) m μ : ℝ) - D.signed_divisors.b (some (.inr D.signed_divisors.j), D.signed_divisors.τ) m μ) * min t μ / μ) =
      t * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * ((∫ μ in Set.Ioi (0 : ℝ), (D.signed_divisors.a (none, D.signed_divisors.τ) m μ : ℝ) / μ) -
        ∫ μ in Set.Ioi (0 : ℝ), (D.signed_divisors.a (some (.inr D.signed_divisors.j), D.signed_divisors.τ) m μ : ℝ) / μ) := by
    intro m
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    simp only [structured_data.b, NNReal.coe_mul, Real.coe_toNNReal _ h_key_result_3]
    by_cases hd : (D.signed_divisors.a (none, D.signed_divisors.τ) m μ : ℝ) - D.signed_divisors.a (some (.inr D.signed_divisors.j), D.signed_divisors.τ) m μ = 0
    · rw [sub_eq_zero.mp hd]
      ring
    · rw [min_eq_left (le_trans ht (D.holds_for_small_eta m μ hd).1)]
      ring
  have hsum : (∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ),
      ((D.signed_divisors.b (none, D.signed_divisors.τ) m μ : ℝ) - D.signed_divisors.b (some (.inr D.signed_divisors.j), D.signed_divisors.τ) m μ) * min t μ / μ) =
      t * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * (single_weight_integral_sum sc.n (D.signed_divisors.a (none, D.signed_divisors.τ)) -
        single_weight_integral_sum sc.n (D.signed_divisors.a (some (.inr D.signed_divisors.j), D.signed_divisors.τ))) := by
    rw [Finset.sum_congr rfl fun m _ => h_k_g_snd m, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rfl
  have hdiff : ∑ τ', (single_weight_integral_sum sc.n (D.signed_divisors.a (some (.inr D.signed_divisors.j), τ')) - single_weight_integral_sum sc.n (D.signed_divisors.a (none, τ'))) =
      single_weight_integral_sum sc.n (D.signed_divisors.a (some (.inr D.signed_divisors.j), D.signed_divisors.τ)) - single_weight_integral_sum sc.n (D.signed_divisors.a (none, D.signed_divisors.τ)) :=
    Finset.sum_eq_single D.signed_divisors.τ (fun τ' _ h => by simp [D.signed_divisors.eq τ' h])
      (fun h => absurd (Finset.mem_univ _) h)
  rw [Finset.sum_sub_distrib] at hdiff
  have top_val_eq : ∀ i, single_weight_integral_sum sc.n (D.signed_divisors.b i) = D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * single_weight_integral_sum sc.n (D.signed_divisors.a i) := fun i =>
    scalar_mul_field_sieve_integrability_measure sc.n h_key_result_3 (D.signed_divisors.a i)
  unfold structured_data.atom_collection field_construction_data_main_existence_theorem_3.base_sum_none
  rw [hsum, Finset.sum_empty, mul_zero, add_zero]
  simp only [top_val_eq]
  rw [← Finset.mul_sum]
  linear_combination t * D.signed_divisors.matrix_entrywise_analytic_analytic_matrix_implicit_function * hdiff

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.integrability_and_measure
