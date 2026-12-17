import Proofs.sieve_main_bounds_2

namespace multivariate_polynomial_homogeneous.sieve_main_bounds

theorem energy_per_particle_in_unit_interval (T : bounded_height_framework.problem_data) (Q : ℕ) (J : ℝ) (q : ℕ)
    (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (hT : T.problem_valid) (left_kernel_of_one_minus_eps : 0 < J)
    (hV : bounded_height_framework.E.admissible_data_approximation_framework_3 T Q J q y e) (r : bounded_height_framework.rule_2 T.ι T.V) (hr : r ∈ T.rules)
    (f : bounded_height_framework.rule_entry T.ι T.V) (hf : f ∈ r.pl) :
    0 ≤ bounded_height_framework.negation_vector (y r.z f.ϖ) / J ∧ bounded_height_framework.negation_vector (y r.z f.ϖ) / J ≤ 1 := by
  have ring_equiv_mul_div_identity : 0 ≤ bounded_height_framework.negation_vector (y r.z f.ϖ) := Real.log_nonneg (le_max_left _ _)
  have pos_log_bound := ((hV.index_to_variable r hr).1 f hf).2.2
  have hτ := (hT.tau f.ϖ).2
  have hk : (0 : ℝ) ≤ 1 / T.k := by positivity
  refine ⟨div_nonneg ring_equiv_mul_div_identity left_kernel_of_one_minus_eps.le, (div_le_one left_kernel_of_one_minus_eps).2 ?_⟩
  nlinarith

end multivariate_polynomial_homogeneous.sieve_main_bounds
