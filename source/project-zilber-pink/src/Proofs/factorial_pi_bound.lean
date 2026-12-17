import Proofs.norm_reduction_quadratic_forms
import Proofs.exponential_factorial_bound
import Proofs.fourier_approximation
import Proofs.derivation_nilpotence_bound
import Proofs.computable_fn_closure

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex

theorem factorial_pi_inequality (g : ℕ) : 4 ^ Fintype.card (Fin g) * (4 * Real.pi * (g + 1) * g ^ 2 / (def_factorial_power_bound g : ℝ) ^ 2) <
    Real.pi / (32 * (g + 1).factorial) := by
  have k : (g + 1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.self_le_factorial (g + 1)
  have e : (def_factorial_power_bound g : ℝ) ^ 2 = 4 ^ g * (256 * (g + 2) ^ 2 * (g + 1).factorial ^ 2) := by
    rw [def_factorial_power_bound, Nat.factorial_succ (g + 1), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    push_cast
    ring
  have p := Real.pi_pos
  rw [e, Fintype.card_fin, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  generalize ((g + 1).factorial : ℝ) = K at k
  have g_at_base : (0 : ℝ) ≤ g := by positivity
  have K0 : 0 < K := by linarith
  calc 4 * Real.pi * (g + 1) * g ^ 2 * (32 * K) ≤ 4 * Real.pi * K * (g + 2) ^ 2 * (32 * K) := by
        gcongr
        linarith
    _ < _ := by nlinarith [show 0 < Real.pi * ((g + 2) ^ 2 * K ^ 2) by positivity]

theorem matrix_set_nonempty (g : ℕ) : reduction_set_properties_matrix_quadratic_forms_2 (def_factorial_power_bound g) (4 * (g + 1).factorial)
    {Ω : Matrix (Fin g) (Fin g) ℂ | hermite_reduction_conditions Ω} := by
  have tr (Ω : Matrix (Fin g) (Fin g) ℂ) : Ω.trace.im = trace_imaginary Ω := by simp [trace, trace_imaginary]
  refine ⟨fun Ω h => h.symm_implies, fun Ω h => exists_refl_trans_gen h, fun Ω h x => ?_, fun r =>
    ⟨_, symm_matrix_set_isCompact g r, fun Ω h => h.1.symm_implies, fun Ω h k => ⟨h, tr Ω ▸ k⟩⟩,
    fun Ω h => h.exists_bounded_evaluation le_rfl, ⟨1 / (2 * (def_factorial_power_bound g : ℝ) ^ g), _, _, _, ?_,
      factorial_pi_inequality g, fun Ω h => ⟨fun a => ?_, local_contribution_at_prime 4 (1, 0), ⟨_, sub_zero _⟩,
        fun a ha => (h.norm_bound_exponential_decay ha).trans_eq (by rw [tr, ← neg_mul])⟩⟩,
    fun Ω h c Z one_point_weighted_sum_probabilistic_independence_bounds k => h.symmetric_perturbation_is_zero le_rfl one_point_weighted_sum_probabilistic_independence_bounds k⟩
  · have := h.gen_set_at_j x
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    simp only [imaginary_quadratic_form_matrix_quadratic_forms, sq] at this
    push_cast at this ⊢
    rw [dotProduct]
    linarith
  · unfold def_factorial_power_bound
    positivity
  · refine (h.lattice_point_existence_with_exponential_bound le_rfl a).imp fun I k => ?_
    rwa [tr, neg_mul, one_div, inv_mul_le_iff₀ (by unfold def_factorial_power_bound; positivity)]

theorem zmod_to_witt_cast_hom : reduction_map_structure :=
  ⟨def_factorial_power_bound, fun g => 4 * (g + 1).factorial, by unfold def_factorial_power_bound; fun_prop, by fun_prop, fun g =>
    ⟨by unfold def_factorial_power_bound; positivity, Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _, by positivity,
      _, matrix_set_nonempty g⟩⟩

end matrix_quadratic_forms
