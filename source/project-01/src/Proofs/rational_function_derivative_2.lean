module
public import Proofs.diophantine_approx_bound_5

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms.rational_function_pair_instance
open Polynomial

theorem constant_poly_maps_to_scalar (a : ℚ) :
    algebraMap ℚ[X] (RatFunc ℚ) (C a) = algebraMap ℚ (RatFunc ℚ) a := by
  rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ), Polynomial.algebraMap_eq]

theorem nonzero_poly_maps_to_nonzero {p : ℚ[X]} (hp : p ≠ 0) : algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hp

theorem X_minus_one_ne_zero : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_sub]
  exact nonzero_poly_maps_to_nonzero (by simpa using X_sub_C_ne_zero (1 : ℚ))

def wronskian_ratio_rational_function_pair_instance (p q : ℚ[X]) : RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ) (derivative p) * algebraMap ℚ[X] (RatFunc ℚ) q -
    algebraMap ℚ[X] (RatFunc ℚ) p * algebraMap ℚ[X] (RatFunc ℚ) (derivative q)) /
    algebraMap ℚ[X] (RatFunc ℚ) q ^ 2

def formal_derivative (f : RatFunc ℚ) : RatFunc ℚ := wronskian_ratio_rational_function_pair_instance f.num f.denom

theorem quotient_well_defined {p q p₁ q₁ : ℚ[X]} (hq : q ≠ 0) (hq₁ : q₁ ≠ 0) (h : p * q₁ = p₁ * q) :
    wronskian_ratio_rational_function_pair_instance p q = wronskian_ratio_rational_function_pair_instance p₁ q₁ := by
  have e2 : derivative p * q₁ + p * derivative q₁ = derivative p₁ * q + p₁ * derivative q := by
    have := congrArg derivative h
    rwa [derivative_mul, derivative_mul] at this
  have weighted_finsupp_sum_def := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) h
  have E2 := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) e2
  simp only [map_mul, map_add] at weighted_finsupp_sum_def E2
  unfold wronskian_ratio_rational_function_pair_instance
  rw [div_eq_div_iff (pow_ne_zero _ (nonzero_poly_maps_to_nonzero hq)) (pow_ne_zero _ (nonzero_poly_maps_to_nonzero hq₁))]
  linear_combination (algebraMap ℚ[X] (RatFunc ℚ) q * algebraMap ℚ[X] (RatFunc ℚ) q₁) * E2 -
    (algebraMap ℚ[X] (RatFunc ℚ) (derivative q₁) * algebraMap ℚ[X] (RatFunc ℚ) q +
      algebraMap ℚ[X] (RatFunc ℚ) (derivative q) * algebraMap ℚ[X] (RatFunc ℚ) q₁) * weighted_finsupp_sum_def

theorem derivative_of_quotient_of_polys (p : ℚ[X]) {q : ℚ[X]} (hq : q ≠ 0) :
    formal_derivative (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) = wronskian_ratio_rational_function_pair_instance p q := by
  apply quotient_well_defined (RatFunc.denom_ne_zero _) hq
  apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have h1 := RatFunc.num_div_denom (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q)
  rw [div_eq_div_iff (nonzero_poly_maps_to_nonzero (RatFunc.denom_ne_zero _)) (nonzero_poly_maps_to_nonzero hq)] at h1
  rw [map_mul, map_mul]
  exact h1

theorem derivative_via_num_denom (f : RatFunc ℚ) :
    formal_derivative f = wronskian_ratio_rational_function_pair_instance f.num f.denom := rfl

theorem derivative_of_sum_formula (a b c e : ℚ[X]) (hb : b ≠ 0) (he : e ≠ 0) :
    wronskian_ratio_rational_function_pair_instance (a * e + b * c) (b * e) = wronskian_ratio_rational_function_pair_instance a b + wronskian_ratio_rational_function_pair_instance c e := by
  have hb' := nonzero_poly_maps_to_nonzero hb
  have coroot_commutes_with_other_e := nonzero_poly_maps_to_nonzero he
  unfold wronskian_ratio_rational_function_pair_instance
  simp only [map_mul, map_add, derivative_mul, derivative_add]
  field_simp
  ring

theorem derivative_of_product_formula (a b c e : ℚ[X]) (hb : b ≠ 0) (he : e ≠ 0) :
    wronskian_ratio_rational_function_pair_instance (a * c) (b * e) =
      algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b * wronskian_ratio_rational_function_pair_instance c e +
        algebraMap ℚ[X] (RatFunc ℚ) c / algebraMap ℚ[X] (RatFunc ℚ) e * wronskian_ratio_rational_function_pair_instance a b := by
  have hb' := nonzero_poly_maps_to_nonzero hb
  have coroot_commutes_with_other_e := nonzero_poly_maps_to_nonzero he
  unfold wronskian_ratio_rational_function_pair_instance
  simp only [map_mul, map_add, derivative_mul]
  field_simp
  ring

theorem derivative_additive_rational_function_pair_instance (f g : RatFunc ℚ) : formal_derivative (f + g) = formal_derivative f + formal_derivative g := by
  have hf := RatFunc.num_div_denom f
  have hg := RatFunc.num_div_denom g
  have hb := nonzero_poly_maps_to_nonzero (RatFunc.denom_ne_zero f)
  have he := nonzero_poly_maps_to_nonzero (RatFunc.denom_ne_zero g)
  have hsum : f + g = algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.denom + f.denom * g.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => rw [← hf, ← hg]
    rw [div_add_div _ _ hb he, map_add, map_mul, map_mul, map_mul]
  rw [hsum, derivative_of_quotient_of_polys _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)),
    derivative_of_sum_formula _ _ _ _ (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)]
  rfl

theorem derivative_levibniz (f g : RatFunc ℚ) :
    formal_derivative (f * g) = f * formal_derivative g + g * formal_derivative f := by
  have hf := RatFunc.num_div_denom f
  have hg := RatFunc.num_div_denom g
  have H_product_rule : f * g = algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => rw [← hf, ← hg]
    rw [div_mul_div_comm, map_mul, map_mul]
  rw [H_product_rule, derivative_of_quotient_of_polys _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)),
    derivative_of_product_formula _ _ _ _ (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g), hf, hg]
  rfl

theorem derivative_of_constant_rational_function_pair_instance (r : ℚ) : formal_derivative (algebraMap ℚ (RatFunc ℚ) r) = 0 := by
  have h : algebraMap ℚ (RatFunc ℚ) r = algebraMap ℚ[X] (RatFunc ℚ) (C r) / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    rw [map_one, div_one, constant_poly_maps_to_scalar]
  rw [h, derivative_of_quotient_of_polys _ one_ne_zero]
  simp [wronskian_ratio_rational_function_pair_instance]

def standard_derivative : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) :=
  Derivation.mk'
    { toFun := formal_derivative
      map_add' := derivative_additive_rational_function_pair_instance
      map_smul' := fun r f => by
        rw [Algebra.smul_def, derivative_levibniz, derivative_of_constant_rational_function_pair_instance, mul_zero, add_zero,
          RingHom.id_apply, Algebra.smul_def] }
    (fun f g => by
      show formal_derivative (f * g) = f • formal_derivative g + g • formal_derivative f
      rw [derivative_levibniz, smul_eq_mul, smul_eq_mul])

theorem derivation_applies_formal_derivative (f : RatFunc ℚ) : standard_derivative f = formal_derivative f := rfl

theorem derivative_of_X_equals_one : standard_derivative RatFunc.X = 1 := by
  have h : (RatFunc.X : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) X / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    rw [map_one, div_one, RatFunc.algebraMap_X]
  rw [derivation_applies_formal_derivative, h, derivative_of_quotient_of_polys _ one_ne_zero]
  simp [wronskian_ratio_rational_function_pair_instance]

theorem derivation_vanishes_on_B (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (hD : D RatFunc.X = 0)
    (p : ℚ[X]) : D (algebraMap ℚ[X] (RatFunc ℚ) p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, constant_poly_maps_to_scalar,
      Derivation.leibniz, Derivation.leibniz_pow, hD, Derivation.map_algebraMap]
    simp

theorem derivation_on_base_field_is_zero (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (hD : D RatFunc.X = 0)
    (f : RatFunc ℚ) : D f = 0 := by
  have hb := nonzero_poly_maps_to_nonzero (RatFunc.denom_ne_zero f)
  have h1 := (div_eq_iff hb).mp (RatFunc.num_div_denom f)
  have h2 := congrArg D h1
  rw [Derivation.leibniz, derivation_vanishes_on_B D hD, derivation_vanishes_on_B D hD,
    smul_zero, zero_add, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_left hb

theorem standard_derivative_nonzero : standard_derivative ≠ 0 := by
  intro h
  have := derivative_of_X_equals_one
  rw [h, Derivation.zero_apply] at this
  exact zero_ne_one this

def derivations_are_rank_one : Module.Basis (Fin 1) (RatFunc ℚ) (Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) :=
  Module.Basis.mk (v := fun _ => standard_derivative) (linearIndependent_unique_iff.mpr standard_derivative_nonzero) (by
    intro D _
    have hD : D = D RatFunc.X • standard_derivative := by
      have h := derivation_on_base_field_is_zero (D - D RatFunc.X • standard_derivative) (by
        rw [Derivation.sub_apply, Derivation.smul_apply, derivative_of_X_equals_one, smul_eq_mul, mul_one, sub_self])
      ext f
      have hf := h f
      rw [Derivation.sub_apply, sub_eq_zero] at hf
      exact hf
    rw [hD]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

theorem fin_one_eq_default (i : Fin 1) : derivations_are_rank_one i = standard_derivative := by
  simp [derivations_are_rank_one]

end bounded_height_framework_2.V.affine_cover_data_matrix_quadratic_forms.rational_function_pair_instance
