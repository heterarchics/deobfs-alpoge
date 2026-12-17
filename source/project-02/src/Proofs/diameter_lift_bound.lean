import Proofs.radical_mahler_measure
import Proofs.pairwise_root_product_bound
import Proofs.shifted_polynomial_homogenization
import Proofs.galois_roots_discriminant_height
import Proofs.vandermonde_divisibility
import Proofs.root_separation_bound
import Proofs.nonarchimedean_absval_divisibility
import Proofs.main_result_2
import Proofs.polynomial_root_approximation
import Proofs.roots_degree_combined
import Proofs.discriminant_height_conj
import Proofs.homogenization_discriminant
import Proofs.nonarchimedean_valuation_bounds_3
import Proofs.split_poly_discriminant
import Proofs.finite_place_valuation_lemma
import Proofs.place_multiplicity_product_formula
import Proofs.different_ideal_norm_bound
import Proofs.valuation_integral_element_2
import Proofs.unramified_valuation_criterion
import Proofs.dixon_vojta_bound
import Proofs.bivariate_poly_bounds
import Proofs.discriminant_ramified_bound
import Proofs.root_separation_lift

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open NumberField Height Module Polynomial bounded_height_framework.V.algebraic_independence_bounding
open adelic_structure

namespace lift_bound_exponential_estimates

lemma lift_bound_three_pow {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 3 ^ G (g + 1) ≤ G' g := by
  obtain ⟨⟨hmono, size_bound_3⟩, is_match_at⟩ := hL
  have homogeneous_component_id : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) (b + 2)) (size_bound_3 b)
  have fiber_product_construction : id ≤ G := fun b => le_trans (by simp) (homogeneous_component_id b)
  have h3 : ∀ b, 3 ^ b ≤ G b := by
    intro b
    refine le_trans ?_ (size_bound_3 b)
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · norm_num
    · exact le_trans (Nat.pow_le_pow_left (by omega) b)
        (Nat.pow_le_pow_right (by omega) (by omega))
  have hA : G (g + 1) ≤ G (G g) := hmono (by have := homogeneous_component_id g; omega)
  have hB : G (G (G g)) ≤ G^[99] g := by
    have := Function.monotone_iterate_of_id_le fiber_product_construction (show 3 ≤ 99 by norm_num) g
    simpa [Function.iterate_succ_apply'] using this
  calc 3 ^ G (g + 1) ≤ 3 ^ G (G g) := Nat.pow_le_pow_right (by norm_num) hA
    _ ≤ G (G (G g)) := h3 _
    _ ≤ G^[99] g := hB
    _ ≤ G' g := is_match_at g

lemma exp_n_le_three_pow_n (n : ℕ) : Real.exp n ≤ 3 ^ n := by
  have h := Real.exp_one_lt_d9
  rw [show (n : ℝ) = n * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) n

lemma max_distance_at_least_one (m : ℤ) : 1 ≤ max_distance m :=
  Finset.one_le_prod₀ fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le

end lift_bound_exponential_estimates

theorem lift_bound_exponential_estimates : lift_implication_from := by
  intro G G' hL hP g d main_theorem_assembly_3 f N q hd hD hN hq hw derivation_pair_in_closure coordinate_satisfies_H total_scale hz2
  have gauss_valuation_on_polynomials := hP (g + 1) d (by omega)
  set ε' : ℝ := 1 / (((g + 1 : ℕ) : ℝ) + 1) with hε'
  have hε0 : 0 < ε' := by positivity
  have h_epsilon_bound_5 : ε' ≤ 1 / ((g : ℝ) + 1) := by
    rw [hε']
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    linarith
  subst hd
  let E := SplittingField (f.map (algebraMap ℤ ℚ))
  have : NumberField E := {}
  have hs : (f.map (algebraMap ℤ E)).Splits := by
    rw [show algebraMap ℤ E = (algebraMap ℚ E).comp (algebraMap ℤ ℚ) from
        RingHom.ext_int _ _, ← Polynomial.map_map]
    exact SplittingField.splits _
  have hb := adelic_structure.root_separation_main.bound resultant_vandermonde_product main_result_140 ε'
    (G (g + 1) : ℝ) hε0 f N q (fun eval_mv_poly_times_discriminant_power α => gauss_valuation_on_polynomials ℚ E (by simp) eval_mv_poly_times_discriminant_power α) hD hN hq (hw E) hs
    derivation_pair_in_closure total_scale coordinate_satisfies_H hz2
  refine hb.trans ?_
  have delta_bound_hypothesis := lift_bound_exponential_estimates.max_distance_at_least_one (f.leadingCoeff * f.discr)
  have exp_nilpotent_intertiner : Real.exp (G (g + 1) : ℝ) ≤ (G' g : ℝ) := by
    refine (lift_bound_exponential_estimates.exp_n_le_three_pow_n _).trans ?_
    exact_mod_cast lift_bound_exponential_estimates.lift_bound_three_pow hL g
  have house_pow_le_pow_house : max_distance (f.leadingCoeff * f.discr) ^ (1 + ε') ≤
      max_distance (f.leadingCoeff * f.discr) ^ (1 + 1 / ((g : ℝ) + 1)) :=
    Real.rpow_le_rpow_of_exponent_le delta_bound_hypothesis (by linarith)
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (abs_nonneg _) _)
  exact mul_le_mul exp_nilpotent_intertiner house_pow_le_pow_house (Real.rpow_nonneg (by linarith) _) (Nat.cast_nonneg _)

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
