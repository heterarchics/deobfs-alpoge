import Mathlib
import Proofs.isogeny_rational_function_weierstrass

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.V.squarefree_coprime_identities

open Polynomial elliptic_torsion_conjecture

noncomputable section

variable {product_finite_type : Type} [Field product_finite_type]

local notation "φ" => algebraMap product_finite_type[X] (RatFunc product_finite_type)

theorem quotient_rule_via_map (p q : product_finite_type[X]) (hq : q ≠ 0) :
    rational_function_derivative_elliptic_torsion_conjecture (φ p / φ q) = φ (derivative p * q - p * derivative q) / φ q ^ 2 := by
  set z : RatFunc product_finite_type := φ p / φ q with hz
  have hq' : φ q ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective product_finite_type)).mpr hq
  have hd' : φ z.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective product_finite_type)).mpr z.denom_ne_zero
  have h : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective product_finite_type
    have e := z.num_div_denom
    rw [hz, div_eq_div_iff hd' hq'] at e
    simpa only [map_mul] using e
  have h' := congrArg derivative h
  simp only [derivative_mul] at h'
  unfold rational_function_derivative_elliptic_torsion_conjecture
  rw [div_eq_div_iff (pow_ne_zero 2 hd') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * h' -
    (derivative z.denom * q + derivative q * z.denom) * h

theorem f_never_zero (l : product_finite_type) : f l ≠ 0 := by
  unfold f
  refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
  simpa using X_sub_C_ne_zero (1 : product_finite_type)

end

end elliptic_torsion_conjecture.V.squarefree_coprime_identities

namespace elliptic_torsion_conjecture.V

open Polynomial elliptic_torsion_conjecture elliptic_torsion_conjecture.V.squarefree_coprime_identities

theorem m_function_base_case : m_function_decomposition := by
  intro product_finite_type _ _ l ξ
  obtain ⟨n, d, hd, rfl⟩ : ∃ n d : product_finite_type[X], d ≠ 0 ∧
      ξ = algebraMap product_finite_type[X] (RatFunc product_finite_type) n / algebraMap product_finite_type[X] (RatFunc product_finite_type) d :=
    ⟨ξ.num, ξ.denom, ξ.denom_ne_zero, ξ.num_div_denom.symm⟩
  have inj := RatFunc.algebraMap_injective product_finite_type
  have hd' : algebraMap product_finite_type[X] (RatFunc product_finite_type) d ≠ 0 := (map_ne_zero_iff _ inj).mpr hd
  have hf' : algebraMap product_finite_type[X] (RatFunc product_finite_type) (f l) ≠ 0 := (map_ne_zero_iff _ inj).mpr (f_never_zero l)
  have hq : algebraMap product_finite_type[X] (RatFunc product_finite_type) n / algebraMap product_finite_type[X] (RatFunc product_finite_type) d /
      algebraMap product_finite_type[X] (RatFunc product_finite_type) (f l) =
      algebraMap product_finite_type[X] (RatFunc product_finite_type) n / algebraMap product_finite_type[X] (RatFunc product_finite_type) (d * f l) := by
    rw [map_mul, div_div]
  unfold isogeny_rational_function M
  rw [hq, quotient_rule_via_map _ _ hd, quotient_rule_via_map _ _ (mul_ne_zero hd (f_never_zero l))]
  simp only [map_mul, map_sub, map_add, derivative_mul]
  field_simp
  ring

end elliptic_torsion_conjecture.V

namespace elliptic_torsion_conjecture.V.squarefree_coprime_identities

open Polynomial elliptic_torsion_conjecture

noncomputable section

variable {product_finite_type : Type} [Field product_finite_type]

theorem f_l_squarefree (l : product_finite_type) (h_last_bound_2 : l ≠ 0) (l_ne_one : l ≠ 1) : Squarefree (f l) := by
  have hf : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [hf]
  refine Separable.squarefree ?_
  refine (separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_
  · exact isCoprime_X_sub_C_of_isUnit_sub (by simp)
  · refine IsCoprime.mul_left ?_ ?_
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h_last_bound_2.symm).isUnit
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr l_ne_one.symm).isUnit

theorem coprime_factor_implies_B_is_one [CharZero product_finite_type] (l : product_finite_type) (h_last_bound_2 : l ≠ 0) (l_ne_one : l ≠ 1) (A B γ : product_finite_type[X])
    (hB : B.Monic) (hAB : IsCoprime A B)
    (I : derivative (f l) * A * B + 2 * f l * (derivative A * B - A * derivative B) =
      γ * B ^ 2) : B = 1 := by
  by_contra kernel_nonzero
  have h_bounded_4 : ¬ IsUnit B := fun h => kernel_nonzero (hB.isUnit_iff.mp h)
  obtain ⟨q, hq, h_choose_property⟩ := WfDvdMonoid.exists_irreducible_factor h_bounded_4 hB.ne_zero
  have hqp : Prime q := hq.prime
  obtain ⟨sl2_triple_module_conversion, h_bound_exponent_eq, h_module_conversion⟩ :=
    (FiniteMultiplicity.of_not_isUnit hq.not_isUnit hB.ne_zero).exists_eq_pow_mul_and_not_dvd
  have hk : multiplicity q B ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at h_bound_exponent_eq
    exact h_module_conversion (h_bound_exponent_eq ▸ h_choose_property)
  obtain ⟨j, hj⟩ : ∃ j, multiplicity q B = j + 1 := ⟨multiplicity q B - 1, by omega⟩
  rw [hj] at h_bound_exponent_eq
  have d_le_b : derivative B =
      C ((j : product_finite_type) + 1) * q ^ j * derivative q * sl2_triple_module_conversion + q ^ (j + 1) * derivative sl2_triple_module_conversion := by
    rw [h_bound_exponent_eq, derivative_mul, derivative_pow_succ]
  have q_pow_ne_zero : q ^ j ≠ 0 := pow_ne_zero _ hq.ne_zero
  have norm_sup : ¬ q ∣ A := fun h => hq.not_isUnit (hAB.isUnit_of_dvd' h h_choose_property)
  have valuation_inverse_formula_approximation_and_galois_equivariance : ¬ q ∣ derivative q := fun h => hq.not_isUnit (hq.separable.isUnit_of_dvd' dvd_rfl h)
  have indexed_case : ∀ c : product_finite_type, c ≠ 0 → ¬ q ∣ C c := fun c hc h =>
    hq.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr hc.isUnit))
  have full_sum_bounds_and_degree_inequality := I
  rw [d_le_b, h_bound_exponent_eq] at full_sum_bounds_and_degree_inequality
  have s1 : q ∣ f l := by
    have key : q ^ j * (2 * f l * A * C ((j : product_finite_type) + 1) * derivative q * sl2_triple_module_conversion) =
        q ^ j * (q * (derivative (f l) * A * sl2_triple_module_conversion + 2 * f l * derivative A * sl2_triple_module_conversion -
          γ * q ^ (j + 1) * sl2_triple_module_conversion ^ 2 - 2 * f l * A * derivative sl2_triple_module_conversion)) := by
      linear_combination (-1 : product_finite_type[X]) * full_sum_bounds_and_degree_inequality
    have h := mul_left_cancel₀ q_pow_ne_zero key
    have hd : q ∣ 2 * f l * A * C ((j : product_finite_type) + 1) * derivative q * sl2_triple_module_conversion := ⟨_, h⟩
    rcases hqp.dvd_or_dvd hd with h1 | h1
    · rcases hqp.dvd_or_dvd h1 with h2 | h2
      · rcases hqp.dvd_or_dvd h2 with h3 | h3
        · rcases hqp.dvd_or_dvd h3 with h4 | h4
          · rcases hqp.dvd_or_dvd h4 with h5 | h5
            · exact (indexed_case 2 two_ne_zero (by rw [show (C 2 : product_finite_type[X]) = 2 from map_ofNat C 2]; exact h5)).elim
            · exact h5
          · exact absurd h4 norm_sup
        · exact absurd h3 (indexed_case _ (by exact_mod_cast Nat.succ_ne_zero j))
      · exact absurd h2 valuation_inverse_formula_approximation_and_galois_equivariance
    · exact absurd h1 h_module_conversion
  obtain ⟨f1, hf1⟩ := s1
  have existence_of_idempotent_with_structure : ¬ q ∣ f1 := by
    rintro ⟨g, hg⟩
    exact hq.not_isUnit (f_l_squarefree l h_last_bound_2 l_ne_one q ⟨g, by rw [hf1, hg]; ring⟩)
  rw [hf1, derivative_mul] at full_sum_bounds_and_degree_inequality
  have graded_eigenvector_fixed : q ^ (j + 1) * (A * sl2_triple_module_conversion * f1 * derivative q * (2 * C ((j : product_finite_type) + 1) - 1)) =
      q ^ (j + 1) * (q * (derivative f1 * A * sl2_triple_module_conversion + 2 * f1 * derivative A * sl2_triple_module_conversion -
        2 * f1 * A * derivative sl2_triple_module_conversion - γ * q ^ j * sl2_triple_module_conversion ^ 2)) := by
    linear_combination (-1 : product_finite_type[X]) * full_sum_bounds_and_degree_inequality
  have h := mul_left_cancel₀ (pow_ne_zero (j + 1) hq.ne_zero) graded_eigenvector_fixed
  have hd : q ∣ A * sl2_triple_module_conversion * f1 * derivative q * (2 * C ((j : product_finite_type) + 1) - 1) := ⟨_, h⟩
  have hc : (2 * C ((j : product_finite_type) + 1) - 1 : product_finite_type[X]) = C (((2 * j + 1 : ℕ) : product_finite_type)) := by
    have e1 : (((2 * j + 1 : ℕ) : product_finite_type)) = 2 * ((j : product_finite_type) + 1) - 1 := by push_cast; ring
    rw [e1]
    simp only [map_sub, map_mul, map_one, map_ofNat]
  rw [hc] at hd
  rcases hqp.dvd_or_dvd hd with h1 | h1
  · rcases hqp.dvd_or_dvd h1 with h2 | h2
    · rcases hqp.dvd_or_dvd h2 with h3 | h3
      · rcases hqp.dvd_or_dvd h3 with h4 | h4
        · exact norm_sup h4
        · exact h_module_conversion h4
      · exact existence_of_idempotent_with_structure h3
    · exact valuation_inverse_formula_approximation_and_galois_equivariance h2
  · exact indexed_case _ (by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)) h1

theorem derivative_identity_implies_A_zero [CharZero product_finite_type] (l : product_finite_type) (A : product_finite_type[X]) (α β : product_finite_type)
    (E : derivative (f l) * A + 2 * f l * derivative A = C α + C β * X) : A = 0 := by
  by_contra hA
  set m := A.natDegree with hm
  have hc : A.coeff m ≠ 0 := by simpa [hm] using hA
  have hf : f l = X ^ 3 - C (1 + l) * X ^ 2 + C l * X := by
    simp only [f, map_add, map_one]
    ring
  have hf' : derivative (f l) = 3 * X ^ 2 - 2 * (1 + C l) * X + C l := by
    simp only [f, derivative_mul, derivative_X, derivative_sub, derivative_one, derivative_C]
    ring
  have E2 : C 3 * (A * X ^ 2) - C (2 * (1 + l)) * (A * X) + C l * A +
      C 2 * ((derivative A * X) * X ^ 2) - C (2 * (1 + l)) * ((derivative A * X) * X) +
      C (2 * l) * (derivative A * X) = C α + C β * X := by
    rw [← E, hf', hf]
    simp only [map_mul, map_add, map_one, map_ofNat]
    ring
  have hD : ∀ n, (derivative A * X).coeff n = A.coeff n * n := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_mul_X, coeff_derivative]
      push_cast
      ring
  have e := congrArg (fun p => coeff p (m + 2)) E2
  simp only [coeff_add, coeff_sub, coeff_C_mul] at e
  rw [coeff_mul_X_pow, coeff_mul_X_pow, show m + 2 = (m + 1) + 1 by omega, coeff_mul_X,
    coeff_mul_X, hD, hD, hD] at e
  have derivation_pair_in_closure : A.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have total_scale : A.coeff (m + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have power_p_minus_one_in_closure : (C α).coeff (m + 1 + 1) = 0 := by rw [coeff_C, if_neg (by omega)]
  have four_vector_interleave : (X : product_finite_type[X]).coeff (m + 1 + 1) = 0 := by rw [coeff_X, if_neg (by omega)]
  rw [derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure, four_vector_interleave] at e
  have kernel_nonzero : ((2 * m + 3 : ℕ) : product_finite_type) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 3 ≠ 0)
  apply kernel_nonzero
  have : A.coeff m * ((2 * m + 3 : ℕ) : product_finite_type) = 0 := by
    push_cast
    linear_combination e
  exact (mul_eq_zero.mp this).resolve_left hc

end

end elliptic_torsion_conjecture.V.squarefree_coprime_identities

namespace elliptic_torsion_conjecture.V

open Polynomial elliptic_torsion_conjecture elliptic_torsion_conjecture.V.squarefree_coprime_identities

theorem m_function_triviality_base : m_function_triviality := by
  intro product_finite_type _ _ l h_last_bound_2 l_ne_one z α β hz
  obtain ⟨A, B, b_le_approximation, hcop, rfl⟩ : ∃ A B : product_finite_type[X], B.Monic ∧ IsCoprime A B ∧
      z = algebraMap product_finite_type[X] (RatFunc product_finite_type) A / algebraMap product_finite_type[X] (RatFunc product_finite_type) B :=
    ⟨z.num, z.denom, z.monic_denom, z.isCoprime_num_denom, z.num_div_denom.symm⟩
  have inj := RatFunc.algebraMap_injective product_finite_type
  have hB0 := b_le_approximation.ne_zero
  have hB' : algebraMap product_finite_type[X] (RatFunc product_finite_type) B ≠ 0 := (map_ne_zero_iff _ inj).mpr hB0
  have I : derivative (f l) * A * B + 2 * f l * (derivative A * B - A * derivative B) =
      (C α + C β * X) * B ^ 2 := by
    apply inj
    unfold M at hz
    rw [quotient_rule_via_map _ _ hB0] at hz
    calc _ = algebraMap product_finite_type[X] (RatFunc product_finite_type) B ^ 2 *
          (algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative (f l)) *
            (algebraMap product_finite_type[X] (RatFunc product_finite_type) A / algebraMap product_finite_type[X] (RatFunc product_finite_type) B) +
          2 * algebraMap product_finite_type[X] (RatFunc product_finite_type) (f l) *
            (algebraMap product_finite_type[X] (RatFunc product_finite_type) (derivative A * B - A * derivative B) /
              algebraMap product_finite_type[X] (RatFunc product_finite_type) B ^ 2)) := by
          simp only [map_mul, map_sub, map_add, map_ofNat]
          field_simp
      _ = _ := by
          rw [hz]
          simp only [map_mul, map_add, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
            RatFunc.algebraMap_eq_C]
          ring
  have hB1 := coprime_factor_implies_B_is_one l h_last_bound_2 l_ne_one A B _ b_le_approximation hcop I
  subst hB1
  have E : derivative (f l) * A + 2 * f l * derivative A = C α + C β * X := by
    simpa using I
  have hA := derivative_identity_implies_A_zero l A α β E
  subst hA
  have hγ : C α + C β * X = 0 := by simpa using E.symm
  have ha : α = 0 := by simpa using congrArg (fun p => coeff p 0) hγ
  have hb : β = 0 := by simpa using congrArg (fun p => coeff p 1) hγ
  exact ⟨by simp, ha, hb⟩

end elliptic_torsion_conjecture.V
