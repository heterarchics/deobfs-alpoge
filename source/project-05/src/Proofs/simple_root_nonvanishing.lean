module
public import Proofs.orbit_prime_divisors

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open MvPolynomial height_bound_framework rigid_pair

variable {F : Type} [Field F] {d : ℕ} (f : rigid_pair F d) (β : F)

private theorem aeval_pderiv_nonzero_implies_relation {j : ℕ} {a : AlgebraicClosure F}
    (h0 : aeval ![a, 1] (f.difference_polynomial_resultant_iteration β j) = 0)
    (h1 : aeval ![a, 1] (pderiv 0 (f.difference_polynomial_resultant_iteration β j)) ≠ 0) : ∃ τ, f.simple_root_at_index β τ a := by
  classical
  have hex : ∃ s, aeval ![a, 1] (f.difference_polynomial_resultant_iteration β s) = 0 := ⟨j, h0⟩
  obtain ⟨τ, g_nonzero_tau, h_resultant_zero⟩ : ∃ τ, aeval ![a, 1] (f.difference_polynomial_resultant_iteration β τ) = 0 ∧
      ∀ s < τ, aeval ![a, 1] (f.difference_polynomial_resultant_iteration β s) ≠ 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  have h_tau_le_j : τ ≤ j := not_lt.mp fun h => h_resultant_zero j h h0
  refine ⟨τ, ⟨g_nonzero_tau, h_resultant_zero⟩, fun moller_character_formula => h1 ?_⟩
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  set y : Fin 2 → AlgebraicClosure F := fun e => aeval ![a, 1] (f.iterated_polynomial_substitution_resultant_iteration τ e) with hy
  have y_ne_zero_2 : y ≠ 0 := by rw [hy, aeval_iterate_eq]; exact iterate_nonzero_valuation_height_bounds_5 f τ hx
  have hy_applied : y 0 = algebraMap F _ β * y 1 := by
    have := g_nonzero_tau
    simp only [difference_polynomial_resultant_iteration, map_sub, map_mul, aeval_C] at this
    rw [sub_eq_zero] at this
    simpa only [hy] using this
  have hy1 : y 1 ≠ 0 := fun h => y_ne_zero_2 (by funext e; fin_cases e <;> simp [hy_applied, h])
  have hj : j = (j - τ) + τ := by omega
  have hT : aeval y (f.difference_polynomial_resultant_iteration β (j - τ)) = 0 := by
    have := h0
    rwa [hj, iterate_scaled_add_decomposition, aeval_bind₁] at this
  have hfac := (jacobian_relation_composed_homogeneous (Ψ := f.iterated_polynomial_substitution_resultant_iteration τ) (f.iterate_scaled_is_homogeneous β (j - τ))
    (x := ![a, 1]) (y := y) (fun e => rfl) hT).1
  have hW : y 1 * aeval ![a, 1] (pderiv 0 (f.iterated_polynomial_substitution_resultant_iteration τ 0)) -
      y 0 * aeval ![a, 1] (pderiv 0 (f.iterated_polynomial_substitution_resultant_iteration τ 1)) = 0 := by
    simp only [difference_polynomial_resultant_iteration, map_sub, pderiv_C_mul, map_mul, aeval_C] at moller_character_formula
    rw [hy_applied]
    linear_combination y 1 * moller_character_formula
  rw [hW, mul_zero, ← iterate_scaled_add_decomposition, ← hj] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left hy1

private theorem ratio_satisfies_relation {j : ℕ} {x : Fin 2 → AlgebraicClosure F}
    (hx1 : x 1 ≠ 0) (h : f.simple_root_condition_resultant_iteration β j x) : ∃ τ, f.simple_root_at_index β τ (x 0 / x 1) := by
  have hx : x = x 1 • ![x 0 / x 1, 1] := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp
  have hG := f.iterate_scaled_is_homogeneous β j
  obtain ⟨h0, k, hk⟩ := h
  rw [hx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hG] at h0
  rw [hx, aeval_homogeneous_scaling_valuation_subring_evaluation_bounds hG.pderiv] at hk
  have k_nonneg := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx1)
  refine aeval_pderiv_nonzero_implies_relation f β k_nonneg fun moller_character_formula => ?_
  have he := euler_homogeneous_identity_homogeneous_polynomial_identities hG ![x 0 / x 1, 1]
  rw [k_nonneg, mul_zero, moller_character_formula, mul_zero, zero_add] at he
  have coroot_commutes_with_other_e : aeval ![x 0 / x 1, 1] (pderiv 1 (f.difference_polynomial_resultant_iteration β j)) = 0 := by simpa using he
  fin_cases k
  · exact hk (by simp [moller_character_formula])
  · exact hk (by simp [coroot_commutes_with_other_e])

private theorem relation_set_finite (τ : ℕ) : {a | f.simple_root_at_index β τ a}.Finite := by
  by_cases hP : specialized_aeval (f.difference_polynomial_resultant_iteration β τ) = 0
  · refine Set.finite_empty.subset fun a ha => ha.2 ?_
    rw [← aeval_dehomogenize, ← dehomogenize_derivative, hP]
    simp
  · refine ((specialized_aeval (f.difference_polynomial_resultant_iteration β τ)).rootSet_finite (AlgebraicClosure F)).subset fun a ha => ?_
    rw [Polynomial.mem_rootSet, aeval_dehomogenize]
    exact ⟨hP, ha.1.1⟩

private theorem infinitely_many_solutions (g_lt_encard : f.infinitely_many_simple_roots β) (L : ℕ) :
    ∃ i ≥ L, ∃ a, f.simple_root_at_index β i a := by
  by_contra! hL
  have hsub : {P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) |
      P.rep 1 = 0}.Subsingleton := by
    intro P hP Q hQ
    have h_log_height_nonneg_2 : Q.rep 0 ≠ 0 := fun h0 =>
      Q.rep_nonzero (by funext e; fin_cases e <;> simp_all)
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep 0 / Q.rep 0, ?_⟩
    funext e
    fin_cases e <;> simp_all
  have hinj : Set.InjOn
      (fun P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) =>
        P.rep 0 / P.rep 1)
      ({P | ∃ i, f.simple_root_condition_resultant_iteration β i P.rep} \ {P | P.rep 1 = 0}) := by
    intro P hP Q hQ hPQ
    have hP1 : P.rep 1 ≠ 0 := hP.2
    have h_q_plus_one_bound : Q.rep 1 ≠ 0 := hQ.2
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep 1 / Q.rep 1, ?_⟩
    simp only at hPQ
    rw [div_eq_div_iff hP1 h_q_plus_one_bound] at hPQ
    funext e
    fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul]
    · rw [div_mul_eq_mul_div, div_eq_iff h_q_plus_one_bound]
      linear_combination -hPQ
    · exact div_mul_cancel₀ _ h_q_plus_one_bound
  refine ((g_lt_encard.sdiff hsub.finite).image hinj) (((Set.finite_Iio L).biUnion
    fun τ _ => relation_set_finite f β τ).subset ?_)
  rintro _ ⟨P, ⟨⟨j, hj⟩, hP1⟩, rfl⟩
  obtain ⟨τ, hτ⟩ := ratio_satisfies_relation f β hP1 hj
  refine Set.mem_biUnion (x := τ) ?_ hτ
  by_contra h
  exact hL τ (not_lt.mp h) _ hτ

private theorem relation_step_down {s : ℕ} {x : Fin 2 → AlgebraicClosure F}
    (h : f.simple_root_condition_resultant_iteration β (s + 1) x) : f.simple_root_condition_resultant_iteration β s (f.aeval_at_point x) := by
  obtain ⟨h0, k, hk⟩ := h
  have hT : f.difference_polynomial_resultant_iteration β (s + 1) = bind₁ f.form (f.difference_polynomial_resultant_iteration β s) := by
    rw [iterate_scaled_add_decomposition, iterate_one_eq_form]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ G, aeval x (bind₁ f.form G) = aeval (f.aeval_at_point x) G := fun G => by
    rw [aeval_bind₁]
    rfl
  refine ⟨by rw [← homogeneous_form_eval_diophantine_approximation_main_2, ← hT]; exact h0, ?_⟩
  by_contra! cubic_diophantine_bound_for_helper_fn
  apply hk
  rw [hT, chain_rule_pderiv]
  simp [Fin.sum_univ_two, homogeneous_form_eval_diophantine_approximation_main_2, cubic_diophantine_bound_for_helper_fn]

private theorem relation_step_down_k {s : ℕ} (k : ℕ) {x : Fin 2 → AlgebraicClosure F}
    (h : f.simple_root_condition_resultant_iteration β (s + k) x) : f.simple_root_condition_resultant_iteration β s (f.aeval_at_point^[k] x) := by
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (relation_step_down f β h)

theorem algebraic_closure_nonvanishing_main : algebraic_closure_nonvanishing := by
  intro F _ _ d f β _ g_lt_encard i
  obtain ⟨j, hj, a, ha⟩ := infinitely_many_solutions f β g_lt_encard i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  refine ⟨f.aeval_at_point^[k] ![a, 1], iterate_nonzero_valuation_height_bounds_5 f k hx,
    relation_step_down_k f β k ⟨ha.1.1, 0, ha.2⟩, fun s hs => ?_⟩
  rw [aeval_shift_under_iteration]
  exact ha.1.2 _ (by omega)

end valuation_height_bounds_4.algebraic_height_bounds
