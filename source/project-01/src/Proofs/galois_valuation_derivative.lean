import Proofs.valuation_module_props

open KaehlerDifferential Polynomial

namespace bounded_height_framework_2.schneider_transcendence_height.valuation_module_galois

variable {k E : Type} [Field k] [Field E] [Algebra k E]

private theorem derivative_of_polynomial_evaluation {K : Type} [Field K] [Algebra K E] (u : E) (p : K[X]) :
    D k E (aeval u p) = aeval u (derivative p) • D k E u +
      p.sum fun i c => u ^ i • D k E (algebraMap K E c) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, derivative_add, map_add, add_smul,
      Polynomial.sum_add_index _ _ _ (fun i => by simp) (fun i a b => by simp [smul_add])]
    abel
  | monomial n c =>
    rw [aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow, derivative_monomial, aeval_monomial,
      sum_monomial_index _ _ (by simp)]
    congr 1
    rw [map_mul, map_natCast, ← Nat.cast_smul_eq_nsmul E, smul_smul, smul_smul]

theorem galois_valuation_unit_membership {K : Type} [Field K] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (O : ValuationSubring E) {u : E} (hu : O.valuation u = 1)
    (hconj : ∀ σ : E ≃ₐ[K] E, σ u = u ∨ O.valuation (σ u) < 1) :
    log_derivatives k u ∈ kahler_span k O (Set.range (algebraMap K E)) := by
  classical
  set P := minpoly K u
  have hint : IsIntegral K u := Algebra.IsIntegral.isIntegral u
  have h_nat_degree_bound_3 : P.Monic := minpoly.monic hint
  have hsplit : (P.map (algebraMap K E)).Splits := IsGalois.splits K u
  have hsep : P.Separable := Algebra.IsSeparable.isSeparable K u
  have h_u_good : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
  have bounded_integral_power_and_root : ∀ r ∈ (P.map (algebraMap K E)).roots, r = u ∨ O.valuation r < 1 := by
    intro r hr
    have hr' : aeval r P = 0 := by
      rw [mem_roots (h_nat_degree_bound_3.map _).ne_zero, IsRoot, eval_map_algebraMap] at hr
      exact hr
    have exists_orthogonal_nilpotent_element : P = minpoly K r := minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hint) hr' h_nat_degree_bound_3
    obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) E).1 exists_orthogonal_nilpotent_element.symm
    subst hσ
    exact hconj σ
  have h_roots_in_o : ∀ r ∈ (P.map (algebraMap K E)).roots, r ∈ O := by
    intro r hr
    rcases bounded_integral_power_and_root r hr with h | h
    · exact h ▸ h_u_good
    · exact (O.valuation_le_one_iff r).1 h.le
  have h_deg : ∀ i, algebraMap K E (P.coeff i) ∈ O := by
    have hl := hsplit.mem_lift_of_roots_mem_range (h_nat_degree_bound_3.map _) O.subtype
      (fun r hr => ⟨⟨r, h_roots_in_o r hr⟩, rfl⟩)
    intro i
    obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts _).1 hl i
    rw [← coeff_map, ← hx]
    exact x.2
  set Q := aeval u (derivative P) with hQ
  have h_q_plus_one_bound : O.valuation Q = 1 := by
    have nonvanishing_on_closed_ball : u ∈ (P.map (algebraMap K E)).roots := by
      rw [mem_roots (h_nat_degree_bound_3.map _).ne_zero, IsRoot, eval_map_algebraMap]
      exact minpoly.aeval K u
    have hnd : (P.map (algebraMap K E)).roots.Nodup := nodup_roots (hsep.map)
    have e : Q = (((P.map (algebraMap K E)).roots.erase u).map (u - ·)).prod := by
      rw [hQ, ← hsplit.eval_root_derivative (h_nat_degree_bound_3.map _) nonvanishing_on_closed_ball, derivative_map, eval_map_algebraMap]
    rw [e, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    rw [hnd.mem_erase_iff] at hr
    have hlt : O.valuation r < O.valuation u := by
      rcases bounded_integral_power_and_root r hr.2 with h | h
      · exact absurd h hr.1
      · rwa [hu]
    simp only [Function.comp_apply]
    rw [Valuation.map_sub_eq_of_lt_left _ hlt, hu]
  set S := P.sum fun i c => u ^ i • D k E (algebraMap K E c) with hS
  have s_in_sublattice : S ∈ kahler_span k O (Set.range (algebraMap K E)) := by
    rw [hS, Polynomial.sum]
    exact Submodule.sum_mem _ fun i _ => valuation_module_smul_closed (O.pow_mem h_u_good i) (valuation_module_algebra_map (h_deg i))
  have house_zero_eq_zero_house_function_and_theta_polynomials : Q • D k E u + S = 0 := by
    rw [hQ, hS, ← derivative_of_polynomial_evaluation, minpoly.aeval, map_zero]
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    intro h
    rw [h, map_zero] at h_q_plus_one_bound
    exact zero_ne_one h_q_plus_one_bound
  have h_dual_deriv_2 : D k E u = Q⁻¹ • (-S) := by
    calc D k E u = Q⁻¹ • (Q • D k E u) := by rw [smul_smul, inv_mul_cancel₀ h_log_height_nonneg_2, one_smul]
      _ = Q⁻¹ • (-S) := by rw [eq_neg_of_add_eq_zero_left house_zero_eq_zero_house_function_and_theta_polynomials]
  have valuation_inv_mem : ∀ x : E, O.valuation x = 1 → x⁻¹ ∈ O := fun x hx =>
    (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hx, inv_one])
  rw [log_derivatives, h_dual_deriv_2]
  exact valuation_module_smul_closed (valuation_inv_mem u hu) (valuation_module_smul_closed (valuation_inv_mem Q h_q_plus_one_bound) (Submodule.neg_mem _ s_in_sublattice))

end bounded_height_framework_2.schneider_transcendence_height.valuation_module_galois
