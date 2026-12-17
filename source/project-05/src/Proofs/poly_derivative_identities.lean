module

public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial

namespace abelian_data

theorem coeff_derivative_commute (G : lie_adjoint_and_bilinear_forms) (n : ℕ) : (polynomial_derivative G).coeff n = derivative (G.coeff n) := by
  simp only [polynomial_derivative, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem derivation_product_rule_triv_sq_zero_ext_derivations (p q : lie_adjoint_and_bilinear_forms) : polynomial_derivative (p * q) = polynomial_derivative p * q + p * polynomial_derivative q := by
  ext1 n
  simp only [coeff_derivative_commute, coeff_mul, coeff_add, map_sum, derivative_mul, Finset.sum_add_distrib]

theorem square_divisor_is_unit {G h : lie_adjoint_and_bilinear_forms} (hs : bezout_condition G) (hd : h * h ∣ G) : IsUnit h := by
  obtain ⟨k, rfl⟩ := hd
  obtain ⟨p, q, r, e⟩ := hs
  refine isUnit_of_dvd_one ?_
  rw [← e]
  have h₁ : h ∣ polynomial_derivative (h * h * k) := by
    rw [mul_assoc, derivation_product_rule_triv_sq_zero_ext_derivations, derivation_product_rule_triv_sq_zero_ext_derivations]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  have h₂ : h ∣ derivative (h * h * k) := by
    rw [mul_assoc, derivative_mul, derivative_mul]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) (dvd_mul_right _ _)
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right h₁ _) (dvd_mul_of_dvd_right h₂ _))
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)

theorem monic_sub_constant_monic (f : lie_adjoint_and_bilinear_forms) (c : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) :
    (f - C (C c)).Monic ∧ (f - C (C c)).natDegree = f.natDegree := by
  refine ⟨hm.sub_of_left ?_, natDegree_sub_C⟩
  refine (degree_C_le).trans_lt ?_
  rw [degree_eq_natDegree hm.ne_zero]
  exact_mod_cast hd

theorem ratio_of_shifted_roots_not_cube (f : lie_adjoint_and_bilinear_forms) (a b : ℚ) (hm : f.Monic) (hd : 1 ≤ f.natDegree) (hab : a ≠ b)
    (hs : bezout_condition (f - C (C a))) (v : E) : v ^ 3 ≠ ι (f - C (C a)) / ι (f - C (C b)) := by
  intro boolean_component_weight
  obtain ⟨ha, hda⟩ := monic_sub_constant_monic f a hm hd
  obtain ⟨hb, -⟩ := monic_sub_constant_monic f b hm hd
  set interpolation := f - C (C a)
  set rank_bound_condition_rank_bound_group_action := f - C (C b)
  have w_analytic_at : interpolation ≠ 0 := ha.ne_zero
  have approx_comap_prop : rank_bound_condition_rank_bound_group_action ≠ 0 := hb.ne_zero
  have hua : ¬ IsUnit interpolation := fun hu => by
    have := natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨h, hi, hh⟩ := WfDvdMonoid.exists_irreducible_factor hua w_analytic_at
  have hp : Prime h := UniqueFactorizationMonoid.irreducible_iff_prime.1 hi
  have hnb : ¬ h ∣ rank_bound_condition_rank_bound_group_action := fun hb' => by
    have hc : h ∣ C (C (b - a)) := by
      have := dvd_sub hh hb'
      simpa [interpolation, rank_bound_condition_rank_bound_group_action, map_sub] using this
    exact hi.not_isUnit (isUnit_of_dvd_unit hc
      (isUnit_C.2 (isUnit_C.2 (sub_ne_zero.2 hab.symm).isUnit)))
  have hsq : ¬ h ^ 2 ∣ interpolation := fun h2 =>
    hi.not_isUnit (square_divisor_is_unit hs (by simpa [sq] using h2))
  obtain ⟨m, n, hn, rfl⟩ := IsFractionRing.div_surjective (A := lie_adjoint_and_bilinear_forms) v
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := nonZeroDivisors.ne_zero hn
  have h_ne_zero_8 : ι n ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)).2 quadratic_form_real_part_nonnegativity
  have residue_map_compat : ι rank_bound_condition_rank_bound_group_action ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)).2 approx_comap_prop
  have key : m ^ 3 * rank_bound_condition_rank_bound_group_action = interpolation * n ^ 3 := by
    apply IsFractionRing.injective lie_adjoint_and_bilinear_forms E
    have e : (algebraMap lie_adjoint_and_bilinear_forms E m / algebraMap lie_adjoint_and_bilinear_forms E n) ^ 3 * ι rank_bound_condition_rank_bound_group_action = ι interpolation := by
      rw [boolean_component_weight, div_mul_cancel₀ _ residue_map_compat]
    simp only [ι] at e h_ne_zero_8
    rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ h_ne_zero_8)] at e
    simpa [map_mul, map_pow] using e
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp [w_analytic_at, quadratic_form_real_part_nonnegativity] at key
  have e := congrArg (emultiplicity h) key
  rw [emultiplicity_mul hp, emultiplicity_mul hp, emultiplicity_pow hp, emultiplicity_pow hp,
    emultiplicity_eq_zero.2 hnb, (emultiplicity_eq_coe (n := 1)).2 ⟨by simpa using hh, hsq⟩,
    (FiniteMultiplicity.of_prime_left hp hm0).emultiplicity_eq_multiplicity,
    (FiniteMultiplicity.of_prime_left hp quadratic_form_real_part_nonnegativity).emultiplicity_eq_multiplicity] at e
  rw [add_zero, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ENat.natCast_inj] at e
  omega

end abelian_data
end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
