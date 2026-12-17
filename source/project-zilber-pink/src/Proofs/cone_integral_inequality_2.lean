module
public import Proofs.cone_partition_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem cone_integral_inequality_cone_partition_and_integral_bounds (hW : prime_interval_and_condition_prop) (hA : decreasing_truncated_sequence_prop n A) (hC : decreasing_truncated_sequence_prop n C)
    (hAC : ∀ m, ∀ μ ∈ support_interval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {integral_element_in_integral_closure_valuation_integral_closure_convergence : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence)
    {J : Type} [Fintype J] {ρ : J → ℕ → ℝ → ℝ≥0}
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ support_interval p, (ρ j m μ : ℝ) ≤ μ) {δ' : ℝ} (h_delta_prime_bound : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : good_partition_def p δ' (cone_indicator_function p n A C ρ) U) {m : ℕ} (hm : m < n) (j : J) {ε : ℝ} (hε0 : 0 ≤ ε)
    (epsilon_minus_one_mem : ε ≤ 1) :
    (1 - 4 * n * ε) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (ρ j m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m)) ≤
      ∑ i, (infimum_ratio_def n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller (U i)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) +
        δ' * (((1 + 4 * n) * (p ^ 2 + integral_element_in_integral_closure_valuation_integral_closure_convergence * p) + (2 * n + 3) * integral_element_in_integral_closure_valuation_integral_closure_convergence * p ^ 2) * (inverse_measure_on_Ico p).real Set.univ) := by
  classical
  obtain ⟨h_chi_mul_2, pairwise_disjoint_x, hUc, -, h_span_eq_2⟩ := hU
  have complex_structure_sq : support_interval p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have h_support_measurable : MeasurableSet (support_interval p) := by rw [complex_structure_sq]; exact measurableSet_Ioo
  have hUI : ∀ i, U i ⊆ support_interval p := fun i => (Set.subset_iUnion U i).trans hUc.le
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h_integral_nonneg : (0 : ℝ) ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence := integral_element_in_integral_closure_valuation_integral_closure_convergence.2
  set w : ι → ℝ := fun i => (infimum_ratio_def n U A C m i : ℝ) with hw
  set r : ι → ℝ := fun i => ((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) with hr
  set s : ℝ → ℝ := fun μ => ∑ i, w i * (r i * (indicator_nnreal_module_map_teichmuller (U i) μ : ℝ)) with hs
  set f : ℝ → ℝ := fun μ => (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (ρ j m) μ : ℝ) * (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m) μ : ℝ) with hf
  have hw0 : ∀ i, 0 ≤ w i := fun i => NNReal.coe_nonneg _
  have hr0 : ∀ i, 0 ≤ r i := fun i => NNReal.coe_nonneg _
  have existence_special_eigenvector : ∀ μ, 0 ≤ s μ ∧ s μ ≤ f μ ∧ f μ ≤ s μ + δ' * (p ^ 2 + integral_element_in_integral_closure_valuation_integral_closure_convergence) ∧ f μ ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence * p := by
    intro μ
    by_cases hμ : μ ∈ support_interval p
    · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := Set.mem_iUnion.1 (hUc ▸ hμ)
      have hμ' := hμ
      rw [complex_structure_sq] at hμ'
      have hμ0 : 0 < μ := by linarith [hμ'.1]
      have hsμ : s μ = w i * (r i * μ) := by
        simp only [hs]
        rw [Finset.sum_eq_single i]
        · simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_mem hi, Real.coe_toNNReal _ hμ0.le]
        · intro k _ hk
          have hk' : μ ∉ U k := fun h => Set.disjoint_left.1 (pairwise_disjoint_x hk) h hi
          simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hk', NNReal.coe_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      have hCA := (hAC m μ hμ).1
      have hfμ : f μ = (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) := by
        simp only [hf, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_mem hμ, Pi.sub_apply, NNReal.coe_sub hCA]
      have hw1 : w i * μ ≤ (A m μ : ℝ) - C m μ := by
        have h1 : infimum_ratio_def n U A C m i ≤ (A m μ - C m μ) / μ.toNNReal := by
          simp only [infimum_ratio_def, hm, ↓reduceIte]
          exact ciInf_le (OrderBot.bddBelow _) (⟨μ, hi⟩ : U i)
        have h2 : w i ≤ ((A m μ : ℝ) - C m μ) / μ := by
          have h3 := NNReal.coe_le_coe.2 h1
          rwa [NNReal.coe_div, NNReal.coe_sub hCA, Real.coe_toNNReal _ hμ0.le] at h3
        exact (le_div_iff₀ hμ0).1 h2
      have exists_lift_with_decomposition : (A m μ : ℝ) - C m μ ≤ (w i + δ') * μ := by
        have : ((A m μ : ℝ) - C m μ) / μ - δ' ≤ w i := by
          have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
          simp only [hw, infimum_ratio_def, hm, ↓reduceIte, NNReal.coe_iInf]
          refine le_ciInf fun x => ?_
          obtain ⟨x, hx⟩ := x
          have hxI := hUI i hx
          have hx' := hxI
          rw [complex_structure_sq] at hx'
          have hx0 : 0 < x := by linarith [hx'.1]
          have hac_first_component := (hAC m x hxI).1
          have ho := h_span_eq_2 (Sum.inl ⟨m, hm⟩) i μ hi x hx
          simp only [cone_indicator_function, Sum.elim_inl, Set.indicator_of_mem hμ,
            Set.indicator_of_mem hxI] at ho
          rw [NNReal.coe_div, NNReal.coe_sub hac_first_component, Real.coe_toNNReal _ hx0.le]
          linarith [(abs_le.1 ho).2]
        exact (div_le_iff₀ hμ0).1 (by linarith)
      have hr1 : r i ≤ ρ j m μ := NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hi⟩ : U i))
      have norm_inv_two_real_le_one : (ρ j m μ : ℝ) ≤ r i + δ' := by
        have : (ρ j m μ : ℝ) - δ' ≤ r i := by
          have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
          simp only [hr, NNReal.coe_iInf]
          refine le_ciInf fun x => ?_
          obtain ⟨x, hx⟩ := x
          have ho := h_span_eq_2 (Sum.inr (j, ⟨m, hm⟩)) i μ hi x hx
          simp only [cone_indicator_function, Sum.elim_inr, Set.indicator_of_mem hμ,
            Set.indicator_of_mem (hUI i hx)] at ho
          linarith [(abs_le.1 ho).2]
        linarith
      have h_rho_pow_pos : (ρ j m μ : ℝ) ≤ μ := (hρ j m).2 μ hμ
      have h_delta_bound_3 : (0 : ℝ) ≤ ρ j m μ := NNReal.coe_nonneg _
      have hAB : (A m μ : ℝ) - C m μ ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence := by
        have h1 : (A m μ : ℝ) ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence := by exact_mod_cast hBA m μ
        have h2 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
        linarith
      have h_a_minus_c_nonneg : (0 : ℝ) ≤ (A m μ : ℝ) - C m μ := by
        have := NNReal.coe_le_coe.2 hCA
        linarith
      have hμp : μ ≤ p := hμ'.2.le
      have wi_mu_nonneg : 0 ≤ w i * μ := mul_nonneg (hw0 i) hμ0.le
      rw [hsμ, hfμ]
      refine ⟨mul_nonneg (hw0 i) (mul_nonneg (hr0 i) hμ0.le), ?_, ?_, ?_⟩
      · calc w i * (r i * μ) = r i * (w i * μ) := by ring
          _ ≤ (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) := mul_le_mul hr1 hw1 wi_mu_nonneg h_delta_bound_3
      · have r_mu_bound : r i * μ ≤ p ^ 2 := by
          have := mul_le_mul (hr1.trans (h_rho_pow_pos.trans hμp)) hμp hμ0.le (by linarith)
          nlinarith
        calc (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) ≤ (r i + δ') * ((A m μ : ℝ) - C m μ) :=
              mul_le_mul_of_nonneg_right norm_inv_two_real_le_one h_a_minus_c_nonneg
          _ = r i * ((A m μ : ℝ) - C m μ) + δ' * ((A m μ : ℝ) - C m μ) := by ring
          _ ≤ r i * ((w i + δ') * μ) + δ' * integral_element_in_integral_closure_valuation_integral_closure_convergence :=
              add_le_add (mul_le_mul_of_nonneg_left exists_lift_with_decomposition (hr0 i)) (mul_le_mul_of_nonneg_left hAB h_delta_prime_bound)
          _ = w i * (r i * μ) + δ' * (r i * μ) + δ' * integral_element_in_integral_closure_valuation_integral_closure_convergence := by ring
          _ ≤ w i * (r i * μ) + δ' * p ^ 2 + δ' * integral_element_in_integral_closure_valuation_integral_closure_convergence := by
              linarith [mul_le_mul_of_nonneg_left r_mu_bound h_delta_prime_bound]
          _ = w i * (r i * μ) + δ' * (p ^ 2 + integral_element_in_integral_closure_valuation_integral_closure_convergence) := by ring
      · calc (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) ≤ p * integral_element_in_integral_closure_valuation_integral_closure_convergence :=
              mul_le_mul (h_rho_pow_pos.trans hμp) hAB h_a_minus_c_nonneg (by linarith)
          _ = integral_element_in_integral_closure_valuation_integral_closure_convergence * p := by ring
    · have rational_in_zmultiples_implies_zero : f μ = 0 := by simp only [hf, additive_combinatorics_sieve.predicate_monotone_in_radius_v2, Set.indicator_of_notMem hμ, NNReal.coe_zero, zero_mul]
      have hs0 : s μ = 0 := by
        simp only [hs]
        refine Finset.sum_eq_zero   fun i _ => ?_
        have hi : μ ∉ U i := fun    h => hμ (hUI i h)
        simp only [indicator_nnreal_module_map_teichmuller, Set.indicator_of_notMem hi, NNReal.coe_zero, mul_zero]
      rw [rational_in_zmultiples_implies_zero, hs0]
      refine ⟨le_rfl, le_rfl, ?_,   by positivity⟩
      simp only [zero_add]
      positivity
  have : IsFiniteMeasure (inverse_measure_on_Ico p) := by
    constructor
    unfold inverse_measure_on_Ico
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ μ in Set.Ico (1 : ℝ) p, ENNReal.ofReal μ⁻¹ ≤ ∫⁻ _μ in Set.Ico (1 : ℝ) p, 1 :=
          setLIntegral_mono measurable_const fun μ hμ => ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
      _ < ⊤ := by simp [Real.volume_Ico]
  have auxiliary_complex_matrix_G_result : Measurable f :=
    (((hρ j m).1.indicator h_support_measurable).coe_nnreal_real).mul
      (((show Measurable (A m - C m) from (hA.1 m).sub (hC.1 m)).indicator h_support_measurable).coe_nnreal_real)
  have mU : ∀ i, Measurable fun μ => (indicator_nnreal_module_map_teichmuller (U i) μ : ℝ) := fun i =>
    (measurable_real_toNNReal.indicator (h_chi_mul_2 i)).coe_nnreal_real
  have iU : ∀ i, Integrable (fun μ => (indicator_nnreal_module_map_teichmuller (U i) μ : ℝ)) (inverse_measure_on_Ico p) := by
    intro i
    refine (integrable_const (p : ℝ)).mono' (mU i).aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    unfold indicator_nnreal_module_map_teichmuller
    by_cases h : μ ∈ U i
    · rw [Set.indicator_of_mem h]
      have h' := hUI i h
      rw [complex_structure_sq] at h'
      rw [Real.coe_toNNReal _ (by linarith [h'.1])]
      exact h'.2.le
    · rw [Set.indicator_of_notMem h]
      simp
  have t_injective : ∀ i, Integrable (fun μ => w i * (r i * (indicator_nnreal_module_map_teichmuller (U i) μ : ℝ))) (inverse_measure_on_Ico p) :=
    fun i => ((iU i).const_mul _).const_mul _
  have algebra_map_to_quotient : Integrable s (inverse_measure_on_Ico p) := integrable_finsetSum _ fun i _ => t_injective i
  have residue_field_alg_inst : Integrable f (inverse_measure_on_Ico p) := by
    refine (integrable_const ((integral_element_in_integral_closure_valuation_integral_closure_convergence : ℝ) * p)).mono' auxiliary_complex_matrix_G_result.aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((existence_special_eigenvector μ).1.trans (existence_special_eigenvector μ).2.1)]
    exact (existence_special_eigenvector μ).2.2.2
  set M : ℝ := (inverse_measure_on_Ico p).real Set.univ with hM
  have omega1_relation : 0 ≤ M := measureReal_nonneg
  have hL : inner_product_module_map_teichmuller p (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (ρ j m)) (additive_combinatorics_sieve.predicate_monotone_in_radius_v2 p (A m - C m)) = ∫ μ, f μ ∂inverse_measure_on_Ico p := rfl
  have hS : ∫ μ, s μ ∂inverse_measure_on_Ico p = ∑ i, w i * (r i * integral_single p (indicator_nnreal_module_map_teichmuller (U i))) := by
    simp only [hs]
    rw [integral_finsetSum _ fun i _ => t_injective i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul]
    rfl
  have sl_condition : ∫ μ, s μ ∂inverse_measure_on_Ico p ≤ ∫ μ, f μ ∂inverse_measure_on_Ico p := integral_mono algebra_map_to_quotient residue_field_alg_inst fun μ => (existence_special_eigenvector μ).2.1
  have h_finrank_le_s : ∫ μ, f μ ∂inverse_measure_on_Ico p ≤ ∫ μ, s μ ∂inverse_measure_on_Ico p + δ' * (p ^ 2 + integral_element_in_integral_closure_valuation_integral_closure_convergence) * M := by
    have : ∫ μ, f μ ∂inverse_measure_on_Ico p ≤ ∫ μ, (s μ + δ' * (p ^ 2 + integral_element_in_integral_closure_valuation_integral_closure_convergence)) ∂inverse_measure_on_Ico p :=
      integral_mono residue_field_alg_inst (algebra_map_to_quotient.add (integrable_const (δ' * (p ^ 2 + integral_element_in_integral_closure_valuation_integral_closure_convergence)))) fun μ => (existence_special_eigenvector μ).2.2.1
    rw [integral_add algebra_map_to_quotient (integrable_const _), integral_const, smul_eq_mul] at this
    linarith
  have h_log_le_3 : ∫ μ, f μ ∂inverse_measure_on_Ico p ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence * p * M := by
    have := integral_mono residue_field_alg_inst (integrable_const ((integral_element_in_integral_closure_valuation_integral_closure_convergence : ℝ) * p)) fun μ => (existence_special_eigenvector μ).2.2.2
    rw [integral_const, smul_eq_mul] at this
    linarith
  have hS0 : 0 ≤ ∫ μ, s μ ∂inverse_measure_on_Ico p := integral_nonneg fun μ => (existence_special_eigenvector μ).1
  have hsum : ∑ i, (infimum_ratio_def n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * integral_single p (indicator_nnreal_module_map_teichmuller (U i)) *
      (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      (1 - (2 * n + 2) * ε - (2 * n + 3) * δ') * ∫ μ, s μ ∂inverse_measure_on_Ico p := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw, hr]
    ring
  rw [hL, hsum]
  set L := ∫ μ, f μ ∂inverse_measure_on_Ico p with hessian_def
  set S := ∫ μ, s μ ∂inverse_measure_on_Ico p with h_s_def_3
  have h1 : (1 - 4 * n * ε) * L ≤ (1 - 4 * n * ε) * S + (L - S) := by
    have : 0 ≤ 4 * n * ε * (L - S) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h2 : (1 - 4 * n * ε) * S ≤ (1 - (2 * n + 2) * ε) * S := by
    have : 0 ≤ (2 * n - 2) * ε * S := mul_nonneg (mul_nonneg (by linarith) hε0) hS0
    nlinarith
  have h3 : (2 * n + 3) * δ' * S ≤ (2 * n + 3) * integral_element_in_integral_closure_valuation_integral_closure_convergence * p ^ 2 * M * δ' := by
    have hSp : S ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence * p ^ 2 * M := by
      have : integral_element_in_integral_closure_valuation_integral_closure_convergence * p * M ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence * p ^ 2 * M := by
        have : (p : ℝ) ≤ p ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left this h_integral_nonneg
        exact mul_le_mul_of_nonneg_right this omega1_relation
      linarith
    have := mul_le_mul_of_nonneg_left hSp (show (0 : ℝ) ≤ (2 * n + 3) * δ' by positivity)
    nlinarith
  have h4 : δ' * (p ^ 2 + integral_element_in_integral_closure_valuation_integral_closure_convergence) * M ≤ (1 + 4 * n) * (p ^ 2 + integral_element_in_integral_closure_valuation_integral_closure_convergence * p) * M * δ' := by
    have hc : (p : ℝ) ^ 2 + integral_element_in_integral_closure_valuation_integral_closure_convergence ≤ (1 + 4 * n) * (p ^ 2 + integral_element_in_integral_closure_valuation_integral_closure_convergence * p) := by
      have : (integral_element_in_integral_closure_valuation_integral_closure_convergence : ℝ) ≤ integral_element_in_integral_closure_valuation_integral_closure_convergence * p := le_mul_of_one_le_right h_integral_nonneg hp1
      nlinarith
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg omega1_relation h_delta_prime_bound)
    nlinarith
  nlinarith

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
