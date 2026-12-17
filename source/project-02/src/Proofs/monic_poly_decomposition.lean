import Proofs.linear_independence_aeval

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : integral_data k d}

def def_polynomial_from_data (u : integral_data k d) : ℂ[X][X] :=
  X ^ k - C (X ^ (k + 1)) + ∑ p : configuration_type_transcendence_size_parameter_2 k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

def subst (φ f : A) : ℂ[X][X] →+* A := eval₂RingHom (aeval φ : ℂ[X] →ₐ[ℂ] A) f

theorem poly_map_eval_eq_F (u : integral_data k d) (T : ℂ) : (def_polynomial_from_data u).map (evalRingHom T) = u.F T := by
  simp only [def_polynomial_from_data, integral_data.F, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_pow, map_X, map_C, coe_evalRingHom, eval_pow, eval_X, eval_mul, eval_C]

private theorem poly_decomposition (u : integral_data k d) : def_polynomial_from_data u =
    X ^ k + (-C (X ^ (k + 1) : ℂ[X]) + ∑ p : configuration_type_transcendence_size_parameter_2 k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)) := by
  rw [def_polynomial_from_data, sub_eq_add_neg, add_assoc]

private theorem remainder_degree_lt_k (hk : 0 < k) (u : integral_data k d) : (-C (X ^ (k + 1) : ℂ[X]) +
    ∑ p : configuration_type_transcendence_size_parameter_2 k, C (C (u.1 p) * X ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ) : ℂ[X][X]).degree < k := by
  rw [← mem_degreeLT]
  refine add_mem (neg_mem ?_) (sum_mem fun p _ => ?_) <;> rw [mem_degreeLT]
  · exact degree_C_le.trans_lt (by exact_mod_cast hk)
  · exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast p.1.2.2)

theorem poly_monic (hk : 0 < k) (u : integral_data k d) : (def_polynomial_from_data u).Monic := by
  rw [poly_decomposition]
  exact monic_X_pow_add (remainder_degree_lt_k hk u)

theorem poly_nat_degree_eq_k (hk : 0 < k) (u : integral_data k d) : (def_polynomial_from_data u).natDegree = k := by
  rw [poly_decomposition, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact remainder_degree_lt_k hk u

theorem F_T_monic (hk : 0 < k) (u : integral_data k d) (T : ℂ) : (u.F T).Monic := by
  rw [← poly_map_eval_eq_F]
  exact (poly_monic hk u).map _

theorem transformed_poly_degree (hk : 0 < k) (u : integral_data k d) (T : ℂ) : (u.F T).natDegree = k := by
  rw [← poly_map_eval_eq_F, (poly_monic hk u).natDegree_map, poly_nat_degree_eq_k hk]

theorem subst_poly_eq (u : integral_data k d) (φ f : A) : subst φ f (def_polynomial_from_data u) = denominator_2 u.1 φ f := by
  simp only [subst, def_polynomial_from_data, denominator_2, map_add, map_sub, map_sum, map_mul, map_pow, coe_eval₂RingHom, eval₂_X, eval₂_C,
    RingHom.coe_coe, aeval_X, aeval_C, Algebra.smul_def, mul_assoc]

theorem subst_commutes_with_algebra_map_discriminant_fiber_algebra (x : A →ₐ[ℂ] ℂ) (φ f : A) (P : ℂ[X][X]) :
    x (subst φ f P) = (P.map (evalRingHom (x φ))).eval (x f) := by
  rw [subst, coe_eval₂RingHom, eval_map]
  refine (hom_eval₂ P _ (x : A →+* ℂ) f).trans ?_
  congr 1
  exact RingHom.ext fun q => alg_hom_aeval_eval_discriminant_fiber_algebra x φ q

theorem polynomial_substitution_zero_iff_divisibility (hk : 0 < k) (hφ : leading_term_at_k k φ.1) (hf : leading_term_at_k (k + 1) f.1) (hu : denominator_2 u.1 φ f = 0)
    (P : ℂ[X][X]) : subst φ f P = 0 ↔ def_polynomial_from_data u ∣ P := by
  have hm := poly_monic hk u
  refine ⟨fun h => ?_, fun ⟨Q, hQ⟩ => by rw [hQ, map_mul, subst_poly_eq, hu, zero_mul]⟩
  rw [← modByMonic_eq_zero_iff_dvd hm]
  set r := P %ₘ def_polynomial_from_data u with hr
  have total_coeff_degree : r.natDegree < k := by
    have := natDegree_modByMonic_lt P hm fun e => by
      have := poly_nat_degree_eq_k hk u
      rw [e, natDegree_one] at this
      omega
    rwa [poly_nat_degree_eq_k hk] at this
  have h0 : subst φ f r = 0 := by
    rw [← modByMonic_add_div P (def_polynomial_from_data u), map_add, map_mul, subst_poly_eq, hu, zero_mul, add_zero] at h
    exact h
  rw [subst, coe_eval₂RingHom, eval₂_eq_sum_range' _ total_coeff_degree, Finset.sum_range] at h0
  have h1 := (coprime_powers_independent hf).maps_to_zero (q := fun j : Fin k => r.coeff j) hφ (by
    simpa only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, Subalgebra.coe_pow, RingHom.coe_coe, aeval_coe_eq,
      Subalgebra.coe_zero] using congrArg Subtype.val h0)
  ext1 j
  by_cases hj : j < k
  · exact congrFun h1 ⟨j, hj⟩
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
