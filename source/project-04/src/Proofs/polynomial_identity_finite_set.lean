module
public import Proofs.weierstrass_p_lattice_3

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

theorem polynomial_identity_from_finite_set {k : Type*} [Field k] {F₁ E₁ F₂ E₂ : k[X]} {n₁ n₂ e : ℕ}
    (hF₁ : F₁.Monic) (h_degree_eq_4 : F₁.natDegree = 2 * n₁ + 1) (h_approx_condition : E₁.Monic)
    (h_deg_eq : E₁.natDegree = 2 * n₁) (hF₂ : F₂.Monic) (f2_nat_degree : F₂.natDegree = 2 * n₂ + 1)
    (h_prob_indep_bound : E₂.Monic) (h_nat_degree_3 : E₂.natDegree = 2 * n₂) {l m : k} (S : Finset k)
    (hS : e * (2 * n₁ + 2 * n₂ + 1) < S.card)
    (complex_sign_to_zmod2 : ∀ x ∈ S, l * F₁.eval x ^ e * E₂.eval x ^ e = m * F₂.eval x ^ e * E₁.eval x ^ e) :
    l = m ∧ C l * F₁ ^ e * E₂ ^ e = C m * F₂ ^ e * E₁ ^ e := by
  have hP : (F₁ ^ e * E₂ ^ e).Monic := (hF₁.pow e).mul (h_prob_indep_bound.pow e)
  have hQ : (F₂ ^ e * E₁ ^ e).Monic := (hF₂.pow e).mul (h_approx_condition.pow e)
  have h_divides : (F₁ ^ e * E₂ ^ e).natDegree = e * (2 * n₁ + 2 * n₂ + 1) := by
    rw [(hF₁.pow e).natDegree_mul (h_prob_indep_bound.pow e), natDegree_pow, natDegree_pow, h_degree_eq_4, h_nat_degree_3]
    ring
  have hq_exists : (F₂ ^ e * E₁ ^ e).natDegree = e * (2 * n₁ + 2 * n₂ + 1) := by
    rw [(hF₂.pow e).natDegree_mul (h_approx_condition.pow e), natDegree_pow, natDegree_pow, f2_nat_degree, h_deg_eq]
    ring
  have fiber_product_construction : C l * F₁ ^ e * E₂ ^ e = C m * F₂ ^ e * E₁ ^ e := by
    refine eq_of_natDegree_lt_card_of_eval_eq' _ _ S (fun x hx => ?_) ?_
    · simpa only [eval_mul, eval_pow, eval_C] using complex_sign_to_zmod2 x hx
    · rw [mul_assoc, mul_assoc]
      exact max_lt ((natDegree_C_mul_le _ _).trans_lt (h_divides ▸ hS))
        ((natDegree_C_mul_le _ _).trans_lt (hq_exists ▸ hS))
  refine ⟨?_, fiber_product_construction⟩
  have hc : (C l * (F₁ ^ e * E₂ ^ e)).coeff (e * (2 * n₁ + 2 * n₂ + 1)) =
      (C m * (F₂ ^ e * E₁ ^ e)).coeff (e * (2 * n₁ + 2 * n₂ + 1)) := by
    rw [← mul_assoc, ← mul_assoc, fiber_product_construction]
  rw [coeff_C_mul, coeff_C_mul, ← h_divides, hP.coeff_natDegree, h_divides, ← hq_exists, hQ.coeff_natDegree,
    mul_one, mul_one] at hc
  exact hc

end valuation_height_bounds_4.entropy_structure
