module

public import Proofs.iterative_good_step_sequence
import Proofs.pair_construction_mmf
import Proofs.bilinear_pairing_scaling
import Proofs.lift_factorization_existence
import Proofs.lift_convex_combination_bound
import Proofs.zmod_gauss_sum_reduction
import Proofs.modular_pair_constructions
import all Proofs.modular_taylor_expansion

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
open normed_smul_metric_space probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {η l η' l' : ℝ} {j : ℕ} [W.IsDense]
  {G G' : modular_function_space W j} {O : valuation_lift_structure D η l G} {O' : valuation_lift_structure D η' l' G'}

private theorem lift_constant_function (O : valuation_lift_structure D η l G) (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hG : good_function_structure_probabilistic_independence_bounds D η l j G) (c : ℝ≥0) :
    O.Lift c (Set.univ.indicator fun _ => c) fun E => c • lift_one_plus G E := by
  convert (O.lift_one_one_map h hG).smul h hG c using 1
  · simp
  · funext μ
    simp

private theorem bounds_and_support (h' : probabilistic_independence_bounds.sieve_parameter_conditions p η' l') (sub : shift_join η' l' ⊆ shift_join η l) {μ : ℝ} (hμ : 1 ≤ μ) :
    constant_1 η' l' μ ≤ (upper_endpoint_nnreal η' l' • interval_indicator_probabilistic_independence_bounds_2 η l) μ := by
  by_cases mem : μ ∈ shift_join η l
  · have low : constant_1 η' l' μ ≤ upper_endpoint_nnreal η' l' := Real.toNNReal_mono ((min_le_left _ _).trans (by linarith))
    simpa [interval_indicator_probabilistic_independence_bounds_2, mem] using low
  · exact (not_lt.1 fun pos => mem (sub ((h'.bounds_and_support μ).2.1 pos))).trans zero_le

omit [Fact p.Prime] in
private theorem l_to_nnreal_le_measure (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) : l.toNNReal ≤ upper_endpoint_nnreal η l :=
  Real.toNNReal_le_toNNReal (by rw [hi_embedding]; nlinarith [h.eta_pos, h.q_times_H1_times_exp_le_H1_pi])

variable (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (h' : probabilistic_independence_bounds.sieve_parameter_conditions p η' l') (hG : good_function_structure_probabilistic_independence_bounds D η l j G) (hG' : good_function_structure_probabilistic_independence_bounds D η' l' j G') (le : Le G' G)
include h h' hG hG' le

private theorem ring_hom_factorization_derivation_valuation_restriction_tools_dup (O : valuation_lift_structure D η l G) {q' : modular_function_space W (j + 1)} (hq' : O'.Lift (upper_endpoint_nnreal η' l') (constant_1 η' l') q') :
    ∃ q, O.Lift (upper_endpoint_nnreal η' l') (constant_1 η' l') q ∧ Le q' q := by
  have hf := lift_constant_function O h hG l'.toNNReal
  have hf' := lift_constant_function O' h' hG' l'.toNNReal
  have hy := fun c => (O.lift_at_zero h hG c).Z_equiv
  have hy' := fun c => (O'.lift_at_zero h' hG' c).Z_equiv
  obtain ⟨q, hq, base_case_implies_step⟩ := lift_existence_with_factorization O h hG h' MeasurableSet.univ (Set.subset_univ _) hf
  have f_eval_valuation_le_one : Le (lift_one_plus G') (lift_one_plus G) := transform_monotone hG'.Z_equiv.eqv (hG'.G_le_W h') hG.Z_equiv.eqv le
  have g_monotone_in_gamma : Le (G'.up (j + 1)) (G.up (j + 1)) := lift_reduction_interpolation.le_pow_two_mono j.le_succ le
  have eqv := pair_construction_preserves_eqv hf.Z_equiv.eqv (hy l'.toNNReal).eqv
  refine ⟨q, hq, distance_inequality_implies_order (s := (6 : ZMod p)) hq'.Z_equiv (hy' (upper_endpoint_nnreal η' l')) hq.Z_equiv.eqv (hy (upper_endpoint_nnreal η' l')) ?_⟩
  exact k_bound_le (θ := root_element η' l') (C := small_primes_finset p) (s := (6 : ZMod p)) (pair_construction_preserves_eqv hf'.Z_equiv.eqv (hy' l'.toNNReal).eqv) eqv
    (fun E E' hE => hf'.lift_additivity_over_finset h' hG' hE.equivalence_pair_proj _ hE.indep_pair_indep _ (fun v _ => (eqv v).holds_operator_norm_indicator_properties hE.snd) _)
    (fun E => pair_construction_preserves hq'.Z_equiv (hy' _) _) (fun E => pair_construction_preserves hq.Z_equiv (hy _) _)
    (fun E hE => lift_reduction_interpolation.lift_evaluation_identity_lift_interpolation_and_zmod_reduction h' hG' hq' MeasurableSet.univ (Set.subset_univ _) hf' hE) (fun E hE => base_case_implies_step _ _ hE)
    (pair_construction_monotone hf'.Z_equiv (hy' _) hf.Z_equiv.eqv (hy _).eqv (f_eval_valuation_le_one.smul _) (g_monotone_in_gamma.smul _))

theorem step_right_continuous (sub : shift_join η' l' ⊆ shift_join η l) {G₁ galois_group_eq q q' : modular_function_space W (j + 1)} (hG₁ : good_function_structure_probabilistic_independence_bounds D η l (j + 1) G₁)
    (step : good_step_condition D η l G G₁ q) (chain_backward_step_eq_level_set : good_step_condition D η' l' G' galois_group_eq q') : Le galois_group_eq G₁ := by
  obtain ⟨O, lift, -⟩ := step
  obtain ⟨O', -, hq', of_target⟩ := chain_backward_step_eq_level_set
  obtain ⟨q'', hq'', le₁⟩ := ring_hom_factorization_derivation_valuation_restriction_tools_dup h h' hG hG' le O hq'
  have sigma_tendsto_at_top := lift.smul h hG (upper_endpoint_nnreal η' l')
  have le₂ : Le q' fun E => upper_endpoint_nnreal η' l' • G₁ E := le₁.trans hq'.Z_equiv.eqv hq''.Z_equiv sigma_tendsto_at_top.Z_equiv.eqv
    (hq''.mono h hG sigma_tendsto_at_top (mul_one _).ge fun μ hμ => bounds_and_support h' sub hμ.1)
  have h_le_scaled : ∀ ρ : ℝ≥0, 1 ≤ ρ → Le (closed_under W l'.toNNReal fun E => ρ • q' E) fun E => l'.toNNReal • G₁ E :=
    fun ρ hρ => by
      have top : ∀ E, uniform_random_variable E → closed_under W l'.toNNReal (fun E => (ρ * upper_endpoint_nnreal η' l') • G₁ E) E = l'.toNNReal • G₁ E :=
        fun E hE => hG₁.smoothing_operator_identity h ((l_to_nnreal_le_measure h').trans (le_mul_of_one_le_left' hρ)) hE
      have Z_equiv := equiv_smul_nonneg hG₁.Z_equiv (ρ * upper_endpoint_nnreal η' l')
      refine le_agreement_substitution (le_preserved_under_scaling_product_mmf_pairing (equiv_smul_nonneg hq'.Z_equiv ρ) Z_equiv _ (O'.lift_scaling_bound_probabilistic_independence_bounds_2 h' hG' hq' hρ).Z_equiv
        ⟨is_equivariant Z_equiv.eqv _, fun E hE => top E hE ▸ (hG₁.Z_equiv.phi_satisfies_property E hE).smul _⟩ ?_) top
      simpa only [mul_smul] using le₂.smul ρ
  have one_le : ∀ n : ℕ, (1 : ℝ≥0) ≤ n + 1 := fun n => le_add_self
  refine le_scaling_cancellation (Real.toNNReal_pos.2 (by linarith [h'.q_times_H1_times_exp_le_H1_pi] : 0 < l')).ne'
    (almost_leq_limit (fun n => h_le_scaled _ (one_le n)) fun E hE => ?_)
  have lim : Tendsto (fun n : ℕ => l' ^ 2 / ((n + 1 : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (l' ^ 2)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => Real.le_sqrt_of_sq_le (of_target _ (one_le n) E hE)) ?_)
  simpa using lim.sqrt

end entropy_decomposition_determinant.module_map_teichmuller.product_mmf_pairing
