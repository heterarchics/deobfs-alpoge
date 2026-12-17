import Proofs.braid_monodromy_axioms

noncomputable section

open Set Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.polynomial_family_separability

variable {k d : ℕ}

theorem F_T_monic (hk : 0 < k) (u : integral_data k d) (T : ℂ) : (u.F T).Monic ∧ (u.F T).natDegree = k := by
  set q : ℂ[X] := -C (T ^ (k + 1)) + ∑ p : configuration_type_transcendence_size_parameter_2 k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ) with hq
  have hmem : q ∈ degreeLT ℂ k := by
    refine Submodule.add_mem _ (Submodule.neg_mem _ ?_) (Submodule.sum_mem _ fun p _ => ?_)
    · rw [mem_degreeLT]
      exact (degree_C_le).trans_lt (by exact_mod_cast hk)
    · rw [mem_degreeLT]
      exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast p.1.2.isLt)
  rw [mem_degreeLT] at hmem
  have hF : u.F T = X ^ k + q := by
    simp only [integral_data.F, hq]; ring
  have total_coeff_degree : q.degree < (X ^ k : ℂ[X]).degree := by rwa [degree_X_pow]
  rw [hF]
  exact ⟨(monic_X_pow k).add_of_left total_coeff_degree, by rw [natDegree_add_eq_left_of_degree_lt total_coeff_degree, natDegree_X_pow]⟩

theorem F_T_explicit_evaluation (u : integral_data k d) (T Y : ℂ) : (u.F T).eval Y =
    Y ^ k - T ^ (k + 1) + ∑ p : configuration_type_transcendence_size_parameter_2 k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
  simp [integral_data.F, eval_finsetSum]

theorem F_T_not_separable_iff_common_root_with_derivative (u : integral_data k d) (T : ℂ) :
    ¬(u.F T).Separable ↔ ∃ Y, (u.F T).IsRoot Y ∧ (derivative (u.F T)).IsRoot Y := by
  rw [Separable, isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) (K := ℂ)]
  simp [IsRoot, coe_aeval_eq_eval]

private def F_polynomial_over_complex_X (u : integral_data k d) : ℂ[X][X] :=
  X ^ k - C (X ^ (k + 1)) + ∑ p : configuration_type_transcendence_size_parameter_2 k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

private theorem F_polynomial_specializes_to_F_T (u : integral_data k d) (T : ℂ) : (F_polynomial_over_complex_X u).map (evalRingHom T) = u.F T := by
  simp [F_polynomial_over_complex_X, integral_data.F, Polynomial.map_sum]

theorem finite_non_separable_set (hk : 0 < k) (u : integral_data k d) (h : ∃ T, (u.F T).Separable) :
    {T | ¬(u.F T).Separable}.Finite := by
  set R : ℂ[X] := resultant (F_polynomial_over_complex_X u) (derivative (F_polynomial_over_complex_X u)) k (k - 1)
  have hR : ∀ T, R.eval T = 0 ↔ ¬(u.F T).Separable := by
    intro T
    have h1 : R.eval T = resultant (u.F T) (derivative (u.F T)) k (k - 1) := by
      rw [← F_polynomial_specializes_to_F_T u T, derivative_map, resultant_map_map, coe_evalRingHom]
    obtain ⟨hm, hd⟩ := F_T_monic hk u T
    have h2 : resultant (u.F T) (derivative (u.F T)) k (k - 1) =
        resultant (u.F T) (derivative (u.F T)) := by
      rw [natDegree_derivative, hd]
    rw [h1, h2, resultant_eq_zero_iff, Separable]
    simp [hm.ne_zero]
  obtain ⟨T₀, hT₀⟩ := h
  have r_nonneg : R ≠ 0 := by
    intro h0
    exact (hR T₀).1 (by rw [h0, eval_zero]) hT₀
  refine (finite_setOfPred_isRoot r_nonneg).subset fun T hT => ?_
  exact (hR T).2 hT

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.polynomial_family_separability
