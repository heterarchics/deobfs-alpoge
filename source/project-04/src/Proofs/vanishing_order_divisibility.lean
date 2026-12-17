module
public import Proofs.torsion_bound_weierstrass
public import Proofs.eisenstein_analytic_order
public import Proofs.j_invariant_analytic_order

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure


open Polynomial UpperHalfPlane

theorem vanishing_order_divisibility {E : Type*} [Field E] (ι : E →+* ℂ) (c : E[X]) (τ : ℍ)
    (x : E) (hx : ι x = modular_j_invariant_ratio τ) (h0 : modular_j_invariant_ratio τ ≠ 0) (h_1728_ne_zero : modular_j_invariant_ratio τ ≠ 1728) (m : ℕ)
    (hm : (m : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => (c.map ι).eval (modular_j_invariant_ratio (ofComplex z))) (τ : ℂ)) :
    (X - C x) ^ m ∣ c := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact dvd_zero _
  obtain ⟨q, cq_ne_zero, hq⟩ := c.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hc x
  have q_pair : q.eval x ≠ 0 := fun h => hq (dvd_iff_isRoot.mpr h)
  have a_sq_le_j := analytic_at_j_difference j_invariant_ramification_order_valuation_height_bounds_5_3 τ
  have filtered_submodule_zero : analyticOrderAt (fun z : ℂ => modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ) (τ : ℂ) = 1 := by
    rw [analytic_order_j_difference j_invariant_ramification_order_valuation_height_bounds_5_3 τ]
    simp [j_invariant_order, h0, h_1728_ne_zero]
  have hj : AnalyticAt ℂ (fun z : ℂ => modular_j_invariant_ratio (ofComplex z)) (τ : ℂ) := by
    convert a_sq_le_j.add (analyticAt_const (v := modular_j_invariant_ratio τ)) using 1
    funext z
    simp
  have hQa : AnalyticAt ℂ (fun z : ℂ => (q.map ι).eval (modular_j_invariant_ratio (ofComplex z))) (τ : ℂ) := by
    simpa [coe_aeval_eq_eval] using hj.aeval_polynomial (q.map ι)
  have ideal_le_lies_over : analyticOrderAt (fun z : ℂ => (q.map ι).eval (modular_j_invariant_ratio (ofComplex z))) (τ : ℂ) = 0 := by
    rw [analyticOrderAt_eq_zero]
    right
    rw [ofComplex_apply, eval_map, ← hx, eval₂_at_apply]
    exact (map_ne_zero ι).mpr q_pair
  have hsplit : (fun z : ℂ => (c.map ι).eval (modular_j_invariant_ratio (ofComplex z))) =
      (fun z : ℂ => modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ) ^ c.rootMultiplicity x *
        fun z : ℂ => (q.map ι).eval (modular_j_invariant_ratio (ofComplex z)) := by
    funext z
    conv_lhs => rw [cq_ne_zero]
    simp [Polynomial.map_mul, Polynomial.map_pow, hx]
  rw [hsplit, analyticOrderAt_mul (a_sq_le_j.pow _) hQa, analyticOrderAt_pow a_sq_le_j, filtered_submodule_zero, ideal_le_lies_over] at hm
  have hle : m ≤ c.rootMultiplicity x := by simpa using hm
  exact (pow_dvd_pow _ hle).trans (pow_rootMultiplicity_dvd c x)

end valuation_height_bounds_4.entropy_structure
