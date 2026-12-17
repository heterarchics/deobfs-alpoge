module

public import Proofs.j_invariant_height_bounds
public import Proofs.cyclotomic_poly_degree
public import Proofs.modular_domain_sum_bound

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane ModularForm

theorem j_function_equality : modular_j_invariant_ratio = e4_cubed_over_discriminant := rfl

theorem factorization_triples_agreement {m : ℕ} (hm : 0 < m) :
    factorization_triples m = modular_forms_q_expansion.divisors_antidiagonal_triple_set m := by
  ext x
  rw [modular_forms_q_expansion.mem_factorization_set_iff]
  simp only [factorization_triples, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨h1, hm.ne', h2⟩
  · rintro ⟨h1, -, h2⟩
    have ha : 0 < x.1 := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at h1; omega
    have hd : 0 < x.2.2 := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at h1; omega
    have h3 : x.1 ≤ x.1 * x.2.2 := Nat.le_mul_of_pos_right x.1 hd
    have h4 : x.2.2 ≤ x.1 * x.2.2 := Nat.le_mul_of_pos_left x.2.2 ha
    exact ⟨⟨by omega, by omega, by omega⟩, h1, h2⟩

theorem factorization_point_uniqueness {m : ℕ} (hm : 0 < m) {τ : ℍ} {pt : ℕ × ℕ × ℕ → ℍ}
    (existence_special_eigenvector : ∀ x ∈ factorization_triples m, (pt x : ℂ) = (x.1 * τ + x.2.1) / x.2.2) :
    ∀ x ∈ modular_forms_q_expansion.divisors_antidiagonal_triple_set m, pt x = modular_forms_q_expansion.triple_to_upper_half_plane x τ := by
  intro x hx
  apply UpperHalfPlane.ext
  rw [modular_forms_q_expansion.factorization_triple_to_complex hx, existence_special_eigenvector x (by rwa [factorization_triples_agreement hm])]

theorem pocklington_condition_proved : pocklington_polynomial_condition := by
  intro l hl
  refine ⟨modular_forms_q_expansion.aggregating_integer_polynomial l,
    modular_forms_q_expansion.cyclotomic_like_poly_nat_degree hl,
    modular_forms_q_expansion.cyclotomic_like_poly_leading_coeff hl,
    modular_forms_q_expansion.cyclotomic_like_poly_mod_p hl, ?_⟩
  intro τ pt existence_special_eigenvector
  rw [factorization_triples_agreement hl.pos, j_function_equality, modular_forms_q_expansion.aggregating_poly_product_formula]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [factorization_point_uniqueness hl.pos existence_special_eigenvector x hx]

theorem non_square_factorization_condition_valuation_height_bounds_5_3 : non_square_factorization_condition_valuation_height_bounds_5_2 := by
  intro m hm hsq
  refine ⟨modular_forms_q_expansion.aggregating_integer_polynomial m,
    modular_forms_q_expansion.leading_coeff_is_unit hm hsq, ?_⟩
  intro τ pt existence_special_eigenvector
  rw [factorization_triples_agreement hm, j_function_equality, modular_forms_q_expansion.aggregating_poly_product_formula]
  exact Finset.prod_congr rfl fun x hx ↦ by rw [factorization_point_uniqueness hm existence_special_eigenvector x hx]

theorem fixed_point_integrality_valuation_height_bounds_5_3 : fixed_point_integrality_valuation_height_bounds_5_2 :=
  fun A hA τ hτ ↦ modular_forms_q_expansion.fixed_point_integral_over_Z A hA τ hτ

theorem orbit_height_sum_bound_valuation_height_bounds_5_3 : orbit_height_sum_bound_valuation_height_bounds_5_2 := by
  intro m hm τ hτ hτ2 pt existence_special_eigenvector
  rw [factorization_triples_agreement hm]
  calc ∑ x ∈ modular_forms_q_expansion.divisors_antidiagonal_triple_set m, valuation_height_bounds_3.sup_im_sl2z_orbit (pt x)
      = ∑ x ∈ modular_forms_q_expansion.divisors_antidiagonal_triple_set m,
          modular_forms_q_expansion.sup_im_sl2z_orbit (modular_forms_q_expansion.triple_to_upper_half_plane x τ) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [factorization_point_uniqueness hm existence_special_eigenvector x hx]; rfl
    _ ≤ 10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) :=
        modular_forms_q_expansion.sum_bound_modular_fundamental_domain hm hτ hτ2

end valuation_height_bounds_3
