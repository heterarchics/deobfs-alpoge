module

public import Proofs.lift_decomposition_bounds

import Proofs.piecewise_gamma_integral

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : divisibility_structure W j}
  [W.IsDense]

theorem valuation_lift_structure.lift_with_scaled_bound (O : valuation_lift_structure D η l G) (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
    {q : divisibility_structure W (j + 1)} (hq : O.Lift (eigendecomposition_data η l) (min_gap_nnreal η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • min_gap_nnreal η l)
      (meet_ladder W l.toNNReal fun E => ρ • q E) := by
  have hl : (0 : ℝ) < l := by linarith [h.height_one_inv_le_two]
  have hR : l ≤ (eigendecomposition_data η l : ℝ) := by
    rw [eigendecomposition_data, Real.coe_toNNReal _ (by unfold hi_expand; nlinarith [h.eta_pos, h.height_one_inv_le_two])]; unfold hi_expand
    nlinarith [h.eta_pos, h.height_one_inv_le_two]
  refine sc_butterfly_convolution.lift_construction_multilinear_form_constructions h hG (hq.smul h hG ρ) (by simpa using hl) ?_ (fun μ => ?_)
    (fun μ hμ => ?_)
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hl.le]
    nlinarith [(eigendecomposition_data η l).2, (show (1 : ℝ) ≤ ρ from hρ)]
  · rw [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (by rw [← NNReal.coe_le_coe]; nlinarith [(h.le_smul_product_mmf_pairing μ).1, h.eta_lt_quarter, h.eta_pos]) bot_le
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.le_smul_product_mmf_pairing μ).2.1 e)),
      smul_eq_mul, mul_zero]

theorem valuation_lift_structure.lift_approximation_existence (O : valuation_lift_structure D η l G) (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
    {q : divisibility_structure W (j + 1)} (hq : O.Lift (eigendecomposition_data η l) (min_gap_nnreal η l) q) :
    ∃ G', O.Lift 1 (interval_indicator_probabilistic_independence_bounds_3 η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, proper_analytic_action_data L →
      dist (meet_ladder W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : (0 : ℝ) < l := by linarith [h.height_one_inv_le_two]
  set φ : ℕ → ℝ → ℝ≥0 := fun n => (fun _ => l.toNNReal) ⊓ ((n : ℝ≥0) + 1) • min_gap_nnreal η l
  have lim : ∀ n : ℕ, O.Lift 1 (l.toNNReal⁻¹ • φ n)
      fun E => l.toNNReal⁻¹ • meet_ladder W l.toNNReal (fun E => ((n : ℝ≥0) + 1) • q E) E := fun n => by
    have := (O.lift_with_scaled_bound h hG hq (ρ := (n : ℝ≥0) + 1) (by simp)).smul h hG l.toNNReal⁻¹
    rwa [inv_mul_cancel₀ (by simpa using hl)] at this
  have e : Tendsto (fun n : ℕ => ∫ μ, (((l.toNNReal⁻¹ • φ n) μ : ℝ) - interval_indicator_probabilistic_independence_bounds_3 η l μ) ^ 2 ∂inverse_measure_on_Ico p)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have eq : ∀ μ, (((l.toNNReal⁻¹ • φ n) μ : ℝ) - interval_indicator_probabilistic_independence_bounds_3 η l μ) ^ 2 =
        l⁻¹ ^ 2 * ((φ n μ : ℝ) - (l.toNNReal • interval_indicator_probabilistic_independence_bounds_3 η l) μ) ^ 2 := fun μ => by
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_inv,
        Real.coe_toNNReal _ hl.le]; field_simp
    simp only [eq, integral_const_mul]
    calc _ ≤ l⁻¹ ^ 2 * (l ^ 2 / (((n : ℝ≥0) + 1 : ℝ≥0) : ℝ)) :=
          mul_le_mul_of_nonneg_left (sc_butterfly_convolution.integral_squared_bound_multilinear_form_constructions_3 h (by simp)) (by positivity)
      _ = 1 / ((n : ℝ) + 1) := by push_cast; field_simp
  obtain ⟨G', hG'⟩ := lift_existence_from_approximation h hG lim (indicator_measure_property η l) e
  exact ⟨G', hG', fun ρ hρ L hL => (sc_butterfly_convolution.lift_distance_formula h hG (O.lift_with_scaled_bound h hG hq hρ)
    (x' := fun E => l.toNNReal • G' E) (by simpa using hG'.smul h hG l.toNNReal) hL).le.trans
    (sc_butterfly_convolution.integral_squared_bound_multilinear_form_constructions_3 h hρ)⟩

theorem valuation_lift_structure.Lift.lift_preserves_property_probabilistic_independence_bounds {O : valuation_lift_structure D η l G} (h : valid_params_probabilistic_independence_bounds p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G)
    {G' : divisibility_structure W (j + 1)} (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_3 η l) G') : good_function_structure_probabilistic_independence_bounds D η l (j + 1) G' := by
  refine ⟨hG'.Z_is_equivalence, fun β E hE => hG'.lift_mul_invariance h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl,
    fun E hE => ?_, fun E hE => ?_, ?_⟩
  · have e : digit_weighted_with_piecewise_gamma D η l j 1 (interval_indicator_probabilistic_independence_bounds_3 η l) E = constant_gamma_eta D η l (j + 1) E := by
      refine finite_sum_congruence_scaled_grid_lattice_3 fun i hi => congrArg (D.convolution_decomposition_under_partition · _) ?_
      have := Finset.mem_range.1 hi
      funext μ
      rw [sc_butterfly_convolution.piecewise_gamma_evaluation (γ := interval_indicator_probabilistic_independence_bounds_3 η l) (fun μ hμ => Set.indicator_of_notMem hμ _)]
      split_ifs <;> first | omega | rfl | simp
    exact e ▸ hG'.Z_satisfies_relation E hE
  · rw [hG'.lift_sum_formula h hG hE, h.integral_of_weighted_indicator_equals_sqrt_two_pow_j_inv.1]; push_cast; ring
  · exact hG.lifted_gauss_sum_bound h hG'.Z_is_equivalence (by simpa using hG'.le)
      (by simpa using (lift_zero_scalar h hG O 1).mono h hG hG' le_rfl fun _ _ => bot_le)
      (hG'.mono h hG (lift_one_one O h hG) le_rfl fun μ _ => Set.indicator_le (fun _ _ => le_rfl) μ)

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
