module

public import Proofs.lift_measure_construction
import Proofs.step_function_integral_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {j : ℕ} {D : dense_data_structure W} {η l : ℝ} {G : reduction_structure_residue_map_module_structure W j} [W.IsDense]

theorem valuation_lift_structure.lift_scaling_bound_probabilistic_independence_bounds_2 (O : valuation_lift_structure D η l G) (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {q : reduction_structure_residue_map_module_structure W (j + 1)}
    (hq : O.Lift (residue_field_of_W η l) (teichmuller_product η l) q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    O.Lift l.toNNReal ((fun _ => l.toNNReal) ⊓ ρ • teichmuller_product η l) (closed_under W l.toNNReal fun E => ρ • q E) := by
  have hl : 0 < l := by linarith [h.q_times_H1_times_exp_le_H1_pi]
  have le : l ≤ hi_embedding η l := by rw [hi_embedding]; nlinarith [h.eta_pos]
  refine sc_butterfly_convolution.lift_construction_with_truncation h hG (hq.smul h hG ρ) (Real.toNNReal_pos.2 hl).ne'
    ((Real.toNNReal_le_toNNReal le).trans (le_mul_of_one_le_left' hρ)) (fun μ => mul_le_mul_right ?_ ρ) fun μ hμ => ?_
  · exact (Real.le_toNNReal_iff_coe_le (hl.le.trans le)).2 (by nlinarith [(h.bounds_and_support μ).1, h.eta_lt_quarter])
  · rw [Pi.smul_apply, nonpos_iff_eq_zero.1 (not_lt.1 fun e => hμ ((h.bounds_and_support μ).2.1 e)), smul_eq_mul, mul_zero]
theorem valuation_lift_structure.lift_approximation_bound_probabilistic_independence_bounds_2 (O : valuation_lift_structure D η l G) (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {q : reduction_structure_residue_map_module_structure W (j + 1)}
    (hq : O.Lift (residue_field_of_W η l) (teichmuller_product η l) q) : ∃ G', O.Lift 1 (interval_indicator_probabilistic_independence_bounds_2 η l) G' ∧ ∀ ρ : ℝ≥0, 1 ≤ ρ → ∀ L, uniform_random_variable L →
      dist (closed_under W l.toNNReal (fun E => ρ • q E) L) (l.toNNReal • G' L) ^ 2 ≤ l ^ 2 / ρ := by
  have hl : l.toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by linarith [h.q_times_H1_times_exp_le_H1_pi])).ne'
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  obtain ⟨q', hq'⟩ := valuation_lift_structure.lift_existence_via_approximation h hG (fun n => O.lift_scaling_bound_probabilistic_independence_bounds_2 h hG hq (one_le n)) ((satisfies_probabilistic_independence_bounds_3 η l).smul l.toNNReal)
    (squeeze_zero (fun n => integral_nonneg fun μ => sq_nonneg _) (fun n => sc_butterfly_convolution.squared_integral_bound h (one_le n))
      (by simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l ^ 2)))
  have lift := hq'.smul h hG l.toNNReal⁻¹
  rw [inv_mul_cancel₀ hl, inv_smul_smul₀ hl] at lift
  refine ⟨_, lift, fun ρ hρ L hL => ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hl, one_smul, sc_butterfly_convolution.lift_distance_as_integral h hG (O.lift_scaling_bound_probabilistic_independence_bounds_2 h hG hq hρ) hq' hL]
  exact sc_butterfly_convolution.squared_integral_bound h hρ
theorem valuation_lift_structure.Lift.support_constraint {O : valuation_lift_structure D η l G} (h : sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) {G' : reduction_structure_residue_map_module_structure W (j + 1)}
    (hG' : O.Lift 1 (interval_indicator_probabilistic_independence_bounds_2 η l) G') : good_function_structure_probabilistic_independence_bounds D η l (j + 1) G' := by
  refine ⟨hG'.Z_equiv, fun β E hE => hG'.mem_and_inv_mem_implies_reduction_nonzero h hG β hE, hG'.mono h hG hG' le_rfl fun _ _ => le_rfl, fun E hE => ?_,
    fun E hE => ?_, hG.le_up_succ_of_le_between h hG'.Z_equiv (by simpa using hG'.le)
      ((O.lift_one_zero_succ h hG).mono h hG hG' le_rfl fun _ _ => zero_le)
      (hG'.mono h hG (O.lift_one_one_map h hG) le_rfl fun μ _ => Set.indicator_le_self' (fun _ _ => zero_le_one) μ)⟩
  · convert hG'.of_target E hE using 1
    refine sc_butterfly_convolution.finsum_congr_probabilistic_independence_bounds fun i hi => congrArg (D.convolution_identity_D · _) (funext fun μ => ?_)
    rw [sc_butterfly_convolution.step_function_evaluation_multilinear_form_constructions (γ := interval_indicator_probabilistic_independence_bounds_2 η l) fun μ hμ => Set.indicator_of_notMem hμ _, one_mul]
    split_ifs with h₁ h₂
    exacts [rfl, rfl, absurd (Finset.mem_range.1 hi) (by omega)]
  · rw [hG'.top_val h hG hE, h.first_three_moments.1]
    push_cast
    ring

end entropy_decomposition_determinant.probabilistic_independence_bounds
