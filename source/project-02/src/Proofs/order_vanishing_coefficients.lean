import Proofs.laurent_pole_approximation
import Proofs.hahn_series_algebra

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
open integral_covering_and_lifting discriminant_fiber_algebra

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {D : ℂ[X]}

private theorem order_of_opaque_function_at_v {y : ℂ⸨X⸩} (hk : 0 < k) (hy : leading_term_at_k k y) :
    shift_deriv y ≠ 0 ∧ (shift_deriv y).order = -((k : ℤ) + 1) := by
  have hc : ∀ j : ℤ, (shift_deriv y).coeff j = (j + 1) • y.coeff (j + 1) := fun j => by
    simp [shift_deriv, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  have h1 : (shift_deriv y).coeff (-((k : ℤ) + 1)) ≠ 0 := by
    rw [hc, show -((k : ℤ) + 1) + 1 = -k by ring, hy.1]
    simpa using hk.ne'
  exact ⟨HahnSeries.ne_zero_of_coeff_ne_zero h1,
    valuation_eq_neg_order (fun j hj => by rw [hc, hy.2 _ (by omega), smul_zero]) h1⟩

private theorem order_of_aeval_polynomial {y : ℂ⸨X⸩} (hk : 0 < k) (hy : leading_term_at_k k y) (hD : D ≠ 0) :
    aeval y D ≠ 0 ∧ (aeval y D).order = -((D.natDegree * k : ℕ) : ℤ) := by
  have frame_derivative_formula : ∀ i ∈ Finset.range (D.natDegree + 1), leading_term_at_k (i * k) (y ^ i) := fun i _ => hy.pow i
  have hlt : ∀ i ∈ Finset.range (D.natDegree + 1), D.natDegree * k < i * k → D.coeff i = 0 := fun i _ hi =>
    coeff_eq_zero_of_natDegree_lt (lt_of_mul_lt_mul_right hi k.zero_le)
  have h1 : (aeval y D).coeff (-((D.natDegree * k : ℕ) : ℤ)) ≠ 0 := by
    rw [aeval_polynomial_finite_sum y D.natDegree.lt_succ_self, coeff_finset_sum_smul (w := fun i => i * k)
      (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_right hk hij) frame_derivative_formula (Finset.self_mem_range_succ _) hlt]
    exact mt leadingCoeff_eq_zero.1 hD
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero h1, valuation_eq_neg_order ?_ h1⟩
  rw [aeval_polynomial_finite_sum y D.natDegree.lt_succ_self]
  exact finite_support_linear_combination (w := fun i => i * k) frame_derivative_formula fun i hi h => hlt i hi (by exact_mod_cast h)

theorem multiplicative_homomorphism_structure.maps_to_zero {ω : ℂ⸨X⸩} (h : multiplicative_homomorphism_structure φ 0 D ω) (hk : 0 < k) (hφ : leading_term_at_k k φ.1) : ω = 0 := by
  have h2 := h.2
  rw [aeval_coe_eq, ZeroMemClass.coe_zero, zero_mul] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (order_of_aeval_polynomial hk hφ h.1).1

theorem multiplicative_homomorphism_structure.nondegeneracy_iff {ω : ℂ⸨X⸩} (h : multiplicative_homomorphism_structure φ a D ω) (hk : 0 < k) (hφ : leading_term_at_k k φ.1) (ha : a ≠ 0) {n : ℕ}
    (hn : a.1.order = -n) : (∀ j < 0, ω.coeff j = 0) ↔ n + k < k * D.natDegree := by
  have h2 := h.2
  rw [aeval_coe_eq] at h2
  obtain ⟨hd, hd'⟩ := order_of_opaque_function_at_v hk hφ
  obtain ⟨he, coroot_commutes_with_other_e⟩ := order_of_aeval_polynomial hk hφ h.1
  have ha' : a.1 ≠ 0 := fun e => ha (Subtype.ext e)
  have hω : ω ≠ 0 := fun e => mul_ne_zero ha' hd (by rw [h2, e, mul_zero])
  have ho := congrArg HahnSeries.order h2
  rw [HahnSeries.order_mul ha' hd, HahnSeries.order_mul he hω, hn, hd', coroot_commutes_with_other_e] at ho
  rw [← HahnSeries.le_order_iff_forall hω, mul_comm k]
  omega

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
