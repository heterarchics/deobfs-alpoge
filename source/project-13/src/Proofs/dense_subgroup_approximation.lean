import Proofs.box_approximation_existence
import Proofs.independence_sieve_projection
import Proofs.zmod_approximation_bounds
import Proofs.approximate_eigenvector_bound
import Proofs.schanuel_constants
import Proofs.good_decomposition_bound
import Proofs.siegel_lemma_parameter_bounds
import Proofs.probabilistic_independence_bounds_7

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
variable [bounded_height_framework.schanuel_constants_2.growth_parameters]
open normed_smul_metric_space sieve_projection_bounds
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.bounded_height_framework.schanuel_constants_2.dense_subgroup_approximation (c : ℕ)
    [bounded_height_framework.schanuel_constants_2.bounded_by_m (n : ℝ)] [bounded_height_framework.schanuel_constants_2.bounded_by_m (C₀ : ℝ)] (h_shift_bound : 4 * c + 5 ≤ bounded_height_framework.schanuel_constants_2.growth_parameters.be) :
        ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.sc_filter, ∀ (p : divisibility_constraints_full C₀ s.J) (W : alg_closure_zmod_p_probabilistic_independence_bounds p.1) [W.IsDense]
    (x x' : (product_finite_type → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : product_finite_type → ℤ) (Q : ℤ)
    (E' : product_finite_type → ZMod ((p.1 : ℕ) ^ n)),
    eqv_and_measurable_structure x → eqv_and_measurable_structure x' → Le x (kernel_quotient_path_construction W) → Le x' (kernel_quotient_path_construction W) → Loc X → Loc Y →
                                 parameter_size_constraints_complexity_degree_bounds s n C₀ (fun ω => X ω + Q * Y ω) →
    uniform_random_variable E' → Indep E' (fun ω => X ω + Q * Y ω) → probability_x (fun ω => E' ω ≠ int_to_zmod_reduction _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, uniform_random_variable (shifted_pair E₁ E₂) ∧ probability_x (fun ω => E₁ ω ≠ int_to_zmod_reduction _ X ω ∨ E₂ ω ≠ int_to_zmod_reduction _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, zmod_equidistribution_main s E (fun ω => X ω + Q * Y ω) →
        dist (proj_onto_config_range (fun ω => X ω + Q * Y ω) (x (span_scaled_element E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.sc_inv_lam_pow_c c := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.sieve_parameters_exist_eventually n h₀,
    bounded_height_framework.schanuel_constants_2.sieve_lambda_power_bound (c + 1) (bounded_height_framework.schanuel_constants_2.pair_lift_map (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.lam_power_times_seq_decay 8 0 c (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.lam_dominates_constant 1 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ implies_sieve_eventually h_indep_surj hi h_extend_finite
  clear h_shift_bound
  obtain ⟨L₀, hv_exists, h_l0_exists⟩ := implies_sieve_eventually.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := bounded_height_framework.schanuel_constants_2.existence_of_good_decomposition_bound (num p) hx hx' le hv_exists h_l0_exists h_indep_surj hi h_extend_finite
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (entropy_bound_nonneg s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end entropy_decomposition_determinant.probabilistic_independence_bounds
