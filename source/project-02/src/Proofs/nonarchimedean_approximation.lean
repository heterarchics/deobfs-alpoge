import Proofs.main_approximation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

theorem nonarchimedean_implication_chain_main_approximation_theorem_3 : loc_prop_f := by
  intro T h1 h2 h3 K _ _ _ X s b hb v N m frame_derivative_formula hN φ hφ hL Q hQ ρ hρ hd
  obtain ⟨β, hβ⟩ := T.entropy_admissibility_2 dual_algebraic_closure_Q v fun n => frame_derivative_formula.apply_natCast_le_one (by simp) (by simp)
  obtain ⟨-, e, e0, e1, e2⟩ := h2 K X s b hb m φ hφ Q hQ (by
    rintro ⟨j, hj⟩
    simpa [hj, hρ.not_ge] using hd j)
  obtain ⟨μ, m1, double_poly_map⟩ := T.valuation_upper_bound dual_algebraic_closure_Q K X s b hb β m φ hφ (Q.val X.x) ρ hρ
  obtain ⟨l1, -, q_times_H1_times_exp_le_H1_pi⟩ := h3 K X s b hb v β N hβ hN _ ρ hρ μ m1
  have H1_pi_plus_terms_le_exp_T := (q_times_H1_times_exp_le_H1_pi m φ).1 (hL _ l1)
  rw [g_image_finset] at double_poly_map
  obtain ⟨t, ht⟩ : ∃ t, t = ⨆ i : Fin (degree_2 X),
    val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ m) ^ (i.1 + 1))) (Q.val X.x) ρ ^ (1 / (i.1 + 1 : ℝ)) := ⟨_, rfl⟩
  have g_at_base : ∀ p, v (p.eval (Q.val X.x)) ≤ val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) p (Q.val X.x) ρ := fun p => by
    simpa [hβ] using (T.poly dual_algebraic_closure_Q β _ ρ hρ).coeff p 0
  have t0 : 0 ≤ t := ht ▸ Real.iSup_nonneg fun i => Real.rpow_nonneg ((v.nonneg _).trans (g_at_base _)) _
  have k := (h1 v e (fun i => (sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ m) ^ i)).eval (Q.val X.x)) _ _ t t0 e0 e1 e2 fun i hi => by
    have := (le_ciSup (Finite.bddAbove_range _) (⟨i, hi⟩ : Fin (degree_2 X))).trans ht.ge
    rw [one_div, Real.rpow_inv_le_iff_of_pos ((v.nonneg _).trans (g_at_base _)) t0 (by positivity)] at this
    exact (g_at_base _).trans (mod_cast this)).2 frame_derivative_formula
  obtain ⟨j, hj⟩ := Nat.factorial_dvd_factorial hN
  have ceiling_quotient_formula : v N.factorial ≤ v (degree_2 X).factorial := by
    rw [hj, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (v.nonneg _) (frame_derivative_formula.apply_natCast_le_one (by simp) (by simp))
  have p1 : ∏ j, max ρ (weight_function_sieve_bilinear_intersection_axioms β (Q.val X.x - b j)) = v (∏ j, (Q.val X.x - b j)) := by
    rw [map_prod, ← hβ]
    exact Finset.prod_congr rfl fun j _ => max_eq_right (hd j)
  have p0 : 0 < v (∏ j, (Q.val X.x - b j)) := p1 ▸ Finset.prod_pos fun j _ => lt_max_of_lt_left hρ
  rw [← ht, p1] at double_poly_map
  rw [map_mul, map_pow] at k
  rw [pow_succ, mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ double_poly_map) (by positivity)) H1_pi_plus_terms_le_exp_T
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right ceiling_quotient_formula (by positivity)).trans k)
    (by positivity))
  rw [div_pow]
  field_simp

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
