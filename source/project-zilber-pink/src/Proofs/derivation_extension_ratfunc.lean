import Mathlib
import Proofs.isogeny_rational_function_weierstrass
import Proofs.formally_etale_derivations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.V.derivation_extension

open Polynomial

noncomputable section

variable {saturation_set : Type} [Field saturation_set]

theorem derivation_extends_to_localization_derivation_extension (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (M : Submonoid A) [IsLocalization M B]
    (D : Derivation R A A) :
    ∃ φ : B →+ B, (∀ a : A, φ (algebraMap A B a) = algebraMap A B (D a)) ∧
      ∀ x y : B, φ (x * y) = x * φ y + y * φ x := by
  obtain ⟨D', hD', -⟩ := elliptic_torsion_conjecture.G.derivation_extension_localization_result R A B M D
  exact ⟨D'.toLinearMap.toAddMonoidHom, hD', fun x y => by simp⟩

theorem derivation_extends_to_rational_functions (D : Derivation ℤ saturation_set[X] saturation_set[X]) :
    ∃ φ : RatFunc saturation_set →+ RatFunc saturation_set,
      (∀ a : saturation_set[X], φ (algebraMap saturation_set[X] (RatFunc saturation_set) a) = algebraMap saturation_set[X] (RatFunc saturation_set) (D a)) ∧
      ∀ x y : RatFunc saturation_set, φ (x * y) = x * φ y + y * φ x :=
  @derivation_extends_to_localization_derivation_extension ℤ saturation_set[X] (RatFunc saturation_set) _ _ _ _ (Ring.toIntAlgebra _) _ _ (nonZeroDivisors saturation_set[X]) _ D

def normed_algebra_instance_from_ultrametric (φ : RatFunc saturation_set →+ RatFunc saturation_set) (h : ∀ a b, φ (a * b) = a * φ b + b * φ a) :
    Derivation ℤ (RatFunc saturation_set) (RatFunc saturation_set) where
  toFun := φ
  map_add' := φ.map_add
  map_smul' n z := by
    rw [RingHom.id_apply, Algebra.smul_def, eq_intCast, ← zsmul_eq_mul]
    exact map_zsmul φ n z
  map_one_eq_zero' := by
    have h1 := h 1 1
    simp only [mul_one, one_mul] at h1
    change φ 1 = 0
    linear_combination -h1
  leibniz' a b := by
    change φ (a * b) = a * φ b + b * φ a
    exact h a b

def standard_derivative_on_ratfunc : Derivation ℤ (RatFunc saturation_set) (RatFunc saturation_set) :=
  normed_algebra_instance_from_ultrametric (derivation_extends_to_rational_functions ((derivative' (R := saturation_set)).restrictScalars ℤ)).choose
    (derivation_extends_to_rational_functions ((derivative' (R := saturation_set)).restrictScalars ℤ)).choose_spec.2

theorem standard_derivative_agrees_with_formal_derivative (p : saturation_set[X]) :
    standard_derivative_on_ratfunc (algebraMap saturation_set[X] (RatFunc saturation_set) p) = algebraMap saturation_set[X] (RatFunc saturation_set) (derivative p) :=
  (derivation_extends_to_rational_functions ((derivative' (R := saturation_set)).restrictScalars ℤ)).choose_spec.1 p

def weight_condition_commute_frobenius (δ : Derivation ℤ saturation_set saturation_set) : Derivation ℤ saturation_set[X] saturation_set[X] :=
  @Differential.mapCoeffs saturation_set _ ⟨δ⟩

theorem coefficientwise_derivation_coeff_formula (δ : Derivation ℤ saturation_set saturation_set) (p : saturation_set[X]) (i : ℕ) :
    (weight_condition_commute_frobenius δ p).coeff i = δ (p.coeff i) :=
  @Differential.coeff_mapCoeffs saturation_set _ ⟨δ⟩ p i

def derivation_as_end (δ : Derivation ℤ saturation_set saturation_set) : Derivation ℤ (RatFunc saturation_set) (RatFunc saturation_set) :=
  normed_algebra_instance_from_ultrametric (derivation_extends_to_rational_functions (weight_condition_commute_frobenius δ)).choose (derivation_extends_to_rational_functions (weight_condition_commute_frobenius δ)).choose_spec.2

theorem extended_derivation_agrees_on_polynomials (δ : Derivation ℤ saturation_set saturation_set) (p : saturation_set[X]) :
    derivation_as_end δ (algebraMap saturation_set[X] (RatFunc saturation_set) p) = algebraMap saturation_set[X] (RatFunc saturation_set) (weight_condition_commute_frobenius δ p) :=
  (derivation_extends_to_rational_functions (weight_condition_commute_frobenius δ)).choose_spec.1 p

theorem constant_polynomial_maps_to_constant_ratfunc (c : saturation_set) :
    algebraMap saturation_set[X] (RatFunc saturation_set) (Polynomial.C c) = algebraMap saturation_set (RatFunc saturation_set) c := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem derivative_of_X_is_one : standard_derivative_on_ratfunc (RatFunc.X : RatFunc saturation_set) = 1 := by
  rw [← RatFunc.algebraMap_X, standard_derivative_agrees_with_formal_derivative, derivative_X, map_one]

theorem derivative_of_constant_is_zero_derivation_extension (c : saturation_set) : standard_derivative_on_ratfunc (algebraMap saturation_set (RatFunc saturation_set) c) = 0 := by
  rw [← constant_polynomial_maps_to_constant_ratfunc, standard_derivative_agrees_with_formal_derivative, derivative_C, map_zero]

theorem derivation_of_X_is_zero (δ : Derivation ℤ saturation_set saturation_set) : derivation_as_end δ (RatFunc.X : RatFunc saturation_set) = 0 := by
  have h : weight_condition_commute_frobenius δ (X : saturation_set[X]) = 0 := by
    ext i; rw [coefficientwise_derivation_coeff_formula, coeff_X]; split_ifs <;> simp
  rw [← RatFunc.algebraMap_X, extended_derivation_agrees_on_polynomials, h, map_zero]

theorem derivation_of_constant_is_derivation_of_constant (δ : Derivation ℤ saturation_set saturation_set) (c : saturation_set) :
    derivation_as_end δ (algebraMap saturation_set (RatFunc saturation_set) c) = algebraMap saturation_set (RatFunc saturation_set) (δ c) := by
  have h : weight_condition_commute_frobenius δ (Polynomial.C c) = Polynomial.C (δ c) := by
    ext i; rw [coefficientwise_derivation_coeff_formula, coeff_C, coeff_C]; split_ifs <;> simp
  rw [← constant_polynomial_maps_to_constant_ratfunc, extended_derivation_agrees_on_polynomials, h, constant_polynomial_maps_to_constant_ratfunc]

theorem derivation_commutes_with_polynomial_derivative (δ : Derivation ℤ saturation_set saturation_set) (p : saturation_set[X]) :
    derivative (weight_condition_commute_frobenius δ p) = weight_condition_commute_frobenius δ (derivative p) := by
  ext i
  rw [coeff_derivative, coefficientwise_derivation_coeff_formula, coefficientwise_derivation_coeff_formula, coeff_derivative, Derivation.leibniz]
  have h : δ ((i : saturation_set) + 1) = 0 := by
    rw [← Nat.cast_succ]; exact δ.map_natCast _
  rw [h, smul_zero, zero_add, smul_eq_mul, mul_comm]

theorem special_perm_commutes_with_product (δ : Derivation ℤ saturation_set saturation_set) (z : RatFunc saturation_set) : standard_derivative_on_ratfunc (derivation_as_end δ z) = derivation_as_end δ (standard_derivative_on_ratfunc z) := by
  have hC : ∀ a b : RatFunc saturation_set, standard_derivative_on_ratfunc (derivation_as_end δ (a * b)) - derivation_as_end δ (standard_derivative_on_ratfunc (a * b)) =
      a * (standard_derivative_on_ratfunc (derivation_as_end δ b) - derivation_as_end δ (standard_derivative_on_ratfunc b)) + b * (standard_derivative_on_ratfunc (derivation_as_end δ a) - derivation_as_end δ (standard_derivative_on_ratfunc a)) := by
    intro a b
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    ring
  have hP : ∀ p : saturation_set[X], standard_derivative_on_ratfunc (derivation_as_end δ (algebraMap saturation_set[X] (RatFunc saturation_set) p)) -
      derivation_as_end δ (standard_derivative_on_ratfunc (algebraMap saturation_set[X] (RatFunc saturation_set) p)) = 0 := by
    intro p
    rw [extended_derivation_agrees_on_polynomials, standard_derivative_agrees_with_formal_derivative, standard_derivative_agrees_with_formal_derivative, extended_derivation_agrees_on_polynomials, derivation_commutes_with_polynomial_derivative, sub_self]
  have hd : algebraMap saturation_set[X] (RatFunc saturation_set) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hz : algebraMap saturation_set[X] (RatFunc saturation_set) z.num = z * algebraMap saturation_set[X] (RatFunc saturation_set) z.denom :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have h := hC z (algebraMap saturation_set[X] (RatFunc saturation_set) z.denom)
  rw [← hz, hP, hP, mul_zero, zero_add] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hd)

theorem equals_derivative (z : RatFunc saturation_set) : elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture z = standard_derivative_on_ratfunc z := by
  have hd : algebraMap saturation_set[X] (RatFunc saturation_set) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hz : algebraMap saturation_set[X] (RatFunc saturation_set) z.num = z * algebraMap saturation_set[X] (RatFunc saturation_set) z.denom :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have h := congrArg standard_derivative_on_ratfunc hz
  rw [Derivation.leibniz, standard_derivative_agrees_with_formal_derivative, standard_derivative_agrees_with_formal_derivative, smul_eq_mul, smul_eq_mul] at h
  rw [elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture, map_sub, map_mul, map_mul, div_eq_iff (pow_ne_zero 2 hd)]
  linear_combination (algebraMap saturation_set[X] (RatFunc saturation_set) z.denom) * h -
    (algebraMap saturation_set[X] (RatFunc saturation_set) (derivative z.denom)) * hz

theorem zero_derivative_implies_constant [CharZero saturation_set] (z : RatFunc saturation_set) (hz : standard_derivative_on_ratfunc z = 0) :
    ∃ c : saturation_set, z = algebraMap saturation_set (RatFunc saturation_set) c := by
  by_cases norm_nonneg_z : z = 0
  · exact ⟨0, by rw [norm_nonneg_z, map_zero]⟩
  have h_eval_ne_zero_4 : z.num ≠ 0 := fun h => norm_nonneg_z (RatFunc.num_eq_zero_iff.mp h)
  rw [← equals_derivative, elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture, div_eq_zero_iff] at hz
  have h1 : derivative z.num * z.denom - z.num * derivative z.denom = 0 := by
    rcases hz with h | h
    · exact (map_eq_zero_iff _ (RatFunc.algebraMap_injective saturation_set)).mp h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h)
        (RatFunc.algebraMap_ne_zero z.denom_ne_zero)
  have eval_split_eq_aeval : derivative z.num = 0 := by
    by_contra kernel_nonzero
    have hdvd : z.num ∣ derivative z.num :=
      (RatFunc.isCoprime_num_denom z).dvd_of_dvd_mul_right ⟨derivative z.denom, sub_eq_zero.mp h1⟩
    have hle := natDegree_le_of_dvd hdvd kernel_nonzero
    have total_coeff_degree : z.num.natDegree ≠ 0 := fun h0 => kernel_nonzero (by rw [eq_C_of_natDegree_eq_zero h0]; simp)
    exact absurd (natDegree_derivative_lt total_coeff_degree) (not_lt.mpr hle)
  have den_le_n : derivative z.denom = 0 := by
    rw [eval_split_eq_aeval, zero_mul, zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left h_eval_ne_zero_4
  obtain ⟨a, ha⟩ : ∃ a, z.num = Polynomial.C a := ⟨_, eq_C_of_derivative_eq_zero eval_split_eq_aeval⟩
  obtain ⟨b, hb⟩ : ∃ b, z.denom = Polynomial.C b := ⟨_, eq_C_of_derivative_eq_zero den_le_n⟩
  refine ⟨a / b, ?_⟩
  rw [← RatFunc.num_div_denom z, ha, hb, constant_polynomial_maps_to_constant_ratfunc, constant_polynomial_maps_to_constant_ratfunc, map_div₀]

end

end elliptic_torsion_conjecture.V.derivation_extension
