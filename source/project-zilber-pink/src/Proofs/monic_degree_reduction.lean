import Proofs.ackermann_tower_properties
import Proofs.degree_reduction_iteration

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Z.subalgebra_etale_solvability
open MvPolynomial fast_growing_bounds_algebraic.K tower_exp_and_integral_bounds almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z almost_complex_lattice_automorphic.H
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C coefficient_vanishing_ideal)
open scoped Classical

theorem shift {B : Type} [CommRing B] [Nontrivial B] {Q : Polynomial B} (m : Q.Monic) {N : ℕ} (l : Q.natDegree ≤ N) (f : B →+* ℂ) {z : ℂ}
    (h : Q.eval₂ f z = 0) : z ^ N + ∑ i : Fin N, f ((Q * Polynomial.X ^ (N - Q.natDegree)).coeff i) * z ^ i.1 = 0 := by
  have m' := m.mul (Polynomial.monic_X_pow (N - Q.natDegree))
  have d : (Q * Polynomial.X ^ (N - Q.natDegree)).natDegree = N := by
    rw [m.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow, Nat.add_sub_cancel' l]
  have : (Q * Polynomial.X ^ (N - Q.natDegree)).eval₂ f z = 0 := by rw [Polynomial.eval₂_mul, h, zero_mul]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m'.coeff_natDegree, d, map_one, one_mul, add_comm, Finset.sum_range] at this
  exact this
attribute [local irreducible] A
theorem simultaneous_degree_reduction_algebraic_dependence_reduction (f1 : matrix_quadratic_form_bounds.F.poly_q) (main_result_placeholder_bounded_degree_poly_eval : degree_reduced_monic_polynomial) (field_params_ideal_generation_consequence : ideal_generation_property_independence_tower) : simultaneous_degree_reduction_independence_tower := fun s κ _ η I R o n pre τ _ a b g S hτ ha hb ne h => by
  have pr := (f1 κ algebraic_closure_Q_in_C η).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have v : complex_invariance (A 12 R) fun y => y ∈ local_index_type η := tower_pred_monotone (zero_locus_finiteness_bound (delta_pow_lower_bound o (bound_A_monotone 11 R)) (n.trans (bound_A_monotone 11 R)) (field_params_ideal_generation_consequence s κ η I R o n pre)) (tower_law_A 11 R).ge
  have l := bound_A_monotone 1 R
  have l' := bound_A_monotone 21 R
  choose Q q_bracket_bound pm_identity ev_negation_identity using fun t => (h t).2.elim fun Q => main_result_placeholder_bounded_degree_poly_eval s κ η I (A 1 R) (delta_pow_lower_bound o l) (n.trans l) (pre.mono l) (a * g t) b (S t) Q
    ((totalDegree_mul _ _).trans ((add_le_add ha (h t).1.1).trans (trace_nilpotency_bound (by nlinarith [Nat.zero_le (R ^ 2), Nat.zero_le (R ^ 3)])))) (hb.trans l)
  obtain ⟨N, hN⟩ : ∃ N, A 21 R = N := ⟨_, rfl⟩
  have e : A 20 (A 1 R) = N := (tower_additivity 20 1 R).trans hN
  have k : A 4 N ≤ A 40 R := by rw [← hN, tower_additivity]; exact ackermann_level_ordering (by omega) R
  replace v := tower_pred_monotone v (ackermann_level_ordering (show 12 ≤ 21 by omega) R)
  rw [e] at pm_identity ev_negation_identity
  rw [hN] at l' v
  have h1 : ∀ t (i : Fin N), ((Q t * Polynomial.X ^ (N - (Q t).natDegree)).coeff i).totalDegree ≤ N := fun t i => by
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    exacts [ev_negation_identity t _, totalDegree_zero.trans_le N.zero_le]
  have h2 : ∃ y, y ∈ local_index_type η ∧ ¬ eval y a * eval y b = 0 := by_contra fun k => ne (by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (coefficient_vanishing_ideal algebraic_closure_Q_in_C η), mem_vanishingIdeal_iff]
    intro y m
    rw [aeval_eq_eval, map_mul]
    exact by_contra fun z => k ⟨y, m, z⟩)
  have h3 : ∀ t, algebraic_dependence_condition_algebraic_dependence_reduction (fun y => y ∈ local_index_type η) (g t) a b (S t) fun i : Fin N => (Q t * Polynomial.X ^ (N - (Q t).natDegree)).coeff i :=
    fun t y z m u e => by
      have := (q_bracket_bound t).2 y m u
      rw [map_mul, ← e, mul_div_cancel_right₀ _ u] at this
      exact shift (q_bracket_bound t).1 (pm_identity t) (eval fun j : S t => y j) this
  obtain ⟨a', b', p1, p2, ⟨y, one_le_y_x, y2⟩, H⟩ := index_type_constructor (delta_pow_lower_bound o l') (n.trans l') (hτ.trans l') v (fun t => mv_poly_pred_monotone (h t).1 l') S (ha.trans l')
    (hb.trans l') _ h1 h2 h3
  refine ⟨a', b', mv_poly_pred_monotone p1 k, mv_poly_pred_monotone p2 k, fun m => y2 (by have := one_le_y_x _ m; rwa [aeval_eq_eval, map_mul] at this), fun t => ?_⟩
  obtain ⟨e, e1, e2⟩ := H t
  have d := Polynomial.degree_sum_fin_lt e
  have w : 1 ≤ A 40 R := (predicate_implies_R_at_least_one (p1.2 0)).trans k
  refine ⟨Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (e i) * Polynomial.X ^ i.1, ⟨Polynomial.monic_X_pow_add d, fun y m u => ?_⟩,
    (Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_X_pow_le N) (Polynomial.natDegree_le_of_degree_le d.le)).trans
      ((bound_A_monotone 4 N).trans k), fun i => ?_⟩
  · have := e2 y _ m u ((div_mul_cancel₀ _ u).trans (map_mul _ _ _))
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    exact this
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    rcases lt_or_ge i N with c | c
    · rw [if_neg c.ne, zero_add, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨i, c⟩ (fun j _ x => by
        rw [Polynomial.coeff_C_mul_X_pow, if_neg fun y => x (Fin.ext y.symm)]) (by simp), Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      exact mv_poly_pred_monotone (e1 _) k
    · rw [Polynomial.coeff_eq_zero_of_degree_lt (d.trans_le (Nat.cast_le.2 c)), add_zero]
      split_ifs
      · exact constant_polynomial_valuation (Int.cast_one (R := ℂ) ▸ alpha_k_is_integer (by exact_mod_cast w) w)
      · exact C_0 (σ := S t) (R := ℂ) ▸ constant_polynomial_valuation (zero_bounded_tower_exp_and_integral_bounds w)

end fast_growing_bounds_algebraic.Z.subalgebra_etale_solvability
