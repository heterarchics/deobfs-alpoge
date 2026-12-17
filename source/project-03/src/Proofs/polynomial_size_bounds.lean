module
public import Proofs.scaled_height_bounds
public import Proofs.resultant_size_bounds
public import Proofs.monic_coeff_predicate

@[expose] public section

noncomputable section

open NumberField Polynomial
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ}
include hG

theorem size_bound_of_power_operation {p : F[X]} {r : ℕ} (hr : r ≤ G^[i] b) (hp : (make_size_from_height_scaled F J).poly_height_instance.size p ≤ G^[i] b) :
    (make_size_from_height_scaled F J).poly_height_instance.size (reversed_polynomial r p) ≤ G^[i + 8] b := by
  unfold reversed_polynomial
  have hc : (make_size_from_height_scaled F J).size p.leadingCoeff⁻¹ ≤ G^[i + 1] b := by
    rw [size_inv_eq_size]
    exact (make_size_from_height_scaled F J).coeff_bound_via_house hG hp _
  have h1 : (make_size_from_height_scaled F J).poly_height_instance.size (p * C p.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (make_size_from_height_scaled F J).poly_height_instance.dual_scalar_mul_le hG (hG.up hp (by omega)) ((make_size_from_height_scaled F J).constant_poly_size_bound hG hc)
  have h2 : (make_size_from_height_scaled F J).poly_height_instance.size ((X : F[X]) ^ (r - p.natDegree)) ≤ G^[i + 2] b :=
    (make_size_from_height_scaled F J).poly_height_instance.two_pow_q_le_C hG ((make_size_from_height_scaled F J).indeterminate_size_bound hG)
      (hG.up ((Nat.sub_le _ _).trans hr) (by omega))
  exact hG.up ((make_size_from_height_scaled F J).poly_height_instance.dual_scalar_mul_le hG h2 h1) (by omega)

theorem size_bound_of_quotient {p q D : F[X]} (hD : D ≠ 0) (h : q * D = p)
    (hp : (make_size_from_height_scaled F J).poly_height_instance.size p ≤ G^[i] b) (hD' : (make_size_from_height_scaled F J).poly_height_instance.size D ≤ G^[i] b) :
    (make_size_from_height_scaled F J).poly_height_instance.size q ≤ G^[i + 16] b := by
  have h_nat_degree_bound_3 := monic_mul_leadingCoeff_inv hD
  have hq : q = (p * C D.leadingCoeff⁻¹) /ₘ (D * C D.leadingCoeff⁻¹) := by
    rw [← h, mul_assoc, mul_comm q, mul_divByMonic_cancel_left q h_nat_degree_bound_3]
  have hc : (make_size_from_height_scaled F J).size D.leadingCoeff⁻¹ ≤ G^[i + 1] b := by
    rw [size_inv_eq_size]
    exact (make_size_from_height_scaled F J).coeff_bound_via_house hG hD' _
  have h1 : (make_size_from_height_scaled F J).poly_height_instance.size (p * C D.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (make_size_from_height_scaled F J).poly_height_instance.dual_scalar_mul_le hG (hG.up hp (by omega)) ((make_size_from_height_scaled F J).constant_poly_size_bound hG hc)
  have h2 : (make_size_from_height_scaled F J).poly_height_instance.size (D * C D.leadingCoeff⁻¹) ≤ G^[i + 2] b :=
    (make_size_from_height_scaled F J).poly_height_instance.dual_scalar_mul_le hG (hG.up hD' (by omega)) ((make_size_from_height_scaled F J).constant_poly_size_bound hG hc)
  rw [hq]
  exact hG.up ((make_size_from_height_scaled F J).size_div_bound hG h1 h2) (by omega)

theorem size_bound_of_modular_inverse {m n a : F[X]} (hm : m.Monic) (total_coeff_degree : a.degree < m.degree) (h : m ∣ 1 - a * n)
    (hm' : (make_size_from_height_scaled F J).poly_height_instance.size m ≤ G^[i] b) (hn : (make_size_from_height_scaled F J).poly_height_instance.size n ≤ G^[i] b) :
    (make_size_from_height_scaled F J).poly_height_instance.size a ≤ G^[i + 16] b := by
  by_cases hd : m.natDegree = 0
  · rw [eq_one_of_monic_natDegree_zero hm hd, degree_one] at total_coeff_degree
    have ha : a = 0 := by
      by_contra ha
      exact absurd (zero_le_degree_iff.mpr ha) (not_le.mpr total_coeff_degree)
    rw [ha]
    exact (make_size_from_height_scaled F J).poly_height_instance.size_zero_le_iterated_bound hG
  obtain ⟨k, hk⟩ := h
  have hcop : IsCoprime m n := ⟨k, a, by linear_combination -hk⟩
  obtain ⟨u, v, -, boolean_component_weight, huv, -, hvs⟩ := (make_size_from_height_scaled F J).resultant_bezout_coefficients_bound hG hm' hn
    ((make_size_from_height_scaled F J).natDegree_bounded_by_family hG hm') ((make_size_from_height_scaled F J).natDegree_bounded_by_family hG hn) le_rfl le_rfl (Or.inl hd)
  have hres : resultant m n m.natDegree n.natDegree ≠ 0 := resultant_ne_zero m n hcop
  set r := resultant m n m.natDegree n.natDegree with hr
  have h_r_le_r_prime : C r⁻¹ * C r = 1 := by rw [← C_mul, inv_mul_cancel₀ hres, C_1]
  have hw : m ∣ (a - C r⁻¹ * v) * n :=
    ⟨-k + C r⁻¹ * u, by linear_combination -hk - C r⁻¹ * huv - h_r_le_r_prime⟩
  have diagonal_neg_x : (a - C r⁻¹ * v).degree < m.degree := by
    refine (degree_sub_le _ _).trans_lt (max_lt total_coeff_degree ?_)
    rw [degree_C_mul (inv_ne_zero hres), degree_eq_natDegree hm.ne_zero]
    exact boolean_component_weight
  have ha : a = C r⁻¹ * v :=
    sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt (hcop.dvd_of_dvd_mul_right hw) diagonal_neg_x)
  have hrs : (make_size_from_height_scaled F J).size r⁻¹ ≤ G^[i + 9] b := by
    rw [size_inv_eq_size]
    exact hG.up ((make_size_from_height_scaled F J).resultant_size_bound_monomial_size_bound_group hG hm' hn ((make_size_from_height_scaled F J).natDegree_bounded_by_family hG hm')
      ((make_size_from_height_scaled F J).natDegree_bounded_by_family hG hn)) (by omega)
  rw [ha]
  exact hG.up ((make_size_from_height_scaled F J).poly_height_instance.dual_scalar_mul_le hG ((make_size_from_height_scaled F J).constant_poly_size_bound hG hrs) hvs) (by omega)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
