import Proofs.fiberwise_factorization_shift

noncomputable section

open Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra

private def multivariate_polynomial_family_k (k : ℕ) : (MvPolynomial (Option (configuration_type_transcendence_size_parameter_2 k)) ℤ)[X] :=
  X ^ k - C (MvPolynomial.X none ^ (k + 1)) +
    ∑ p : configuration_type_transcendence_size_parameter_2 k, C (MvPolynomial.X (some p) * MvPolynomial.X none ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

private theorem polynomial_evaluation_matches_uF {k d : ℕ} (u : integral_data k d) (T : ℂ) :
    (multivariate_polynomial_family_k k).map
      (MvPolynomial.aeval (R := ℤ) (fun o : Option (configuration_type_transcendence_size_parameter_2 k) => o.elim T u.1)).toRingHom = u.F T := by
  simp [multivariate_polynomial_family_k, integral_data.F, Polynomial.map_sum]

private theorem eval_monic_degree_k {k d : ℕ} (hk : 0 < k) (u : integral_data k d) (T : ℂ) :
    (u.F T).Monic ∧ (u.F T).natDegree = k := by
  have hq : (-C (T ^ (k + 1)) + ∑ p : configuration_type_transcendence_size_parameter_2 k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)).degree <
      (X ^ k : ℂ[X]).degree := by
    rw [degree_X_pow]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_neg]
      exact degree_C_le.trans_lt (by exact_mod_cast hk)
    · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun p _ => ?_)
      exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 p.1.2.isLt)
  have hF : u.F T = X ^ k + (-C (T ^ (k + 1)) +
      ∑ p : configuration_type_transcendence_size_parameter_2 k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
    rw [integral_data.F]; ring
  rw [hF]
  exact ⟨(monic_X_pow k).add_of_left hq, by rw [natDegree_add_eq_left_of_degree_lt hq, natDegree_X_pow]⟩

private theorem resultant_discriminant_separable {f : ℂ[X]} {k : ℕ} (hf : f.Monic)
    (hk : f.natDegree = k) : resultant f (derivative f) k (k - 1) ≠ 0 ↔ f.Separable := by
  subst hk
  rw [← natDegree_derivative f, Ne, resultant_eq_zero_iff, separable_def]
  have := hf.ne_zero
  tauto

theorem separability_polynomial_characterization_analytic_shift_and_subalgebra_3 : separability_polynomial_characterization_analytic_shift_and_subalgebra_2 := by
  intro k hk
  refine ⟨resultant (multivariate_polynomial_family_k k) (derivative (multivariate_polynomial_family_k k)) k (k - 1),
    fun d u T => ?_⟩
  obtain ⟨hm, total_coeff_degree⟩ := eval_monic_degree_k hk u T
  rw [← resultant_discriminant_separable hm total_coeff_degree, ← polynomial_evaluation_matches_uF u T, derivative_map,
    resultant_map_map]
  rfl

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
