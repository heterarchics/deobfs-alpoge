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

namespace iterate_and_discriminant_bounds

theorem iterate_bound_ninety_nine {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : G b ≤ G^[99] b := by
  have fiber_product_construction : id ≤ G := fun x => by
    have h1 : x ≤ (x + 2) ^ (x + 2) :=
      le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by omega) _)
    exact le_trans h1 (hG.2 x)
  rw [Function.iterate_succ_apply']
  exact hG.1 (Function.id_le_iterate_of_id_le fiber_product_construction 98 b)

theorem discriminant_valuation_bound_iterate_and_discriminant_bounds (f : ℤ[X]) (hdisc : f.discr ≠ 0) : max_distance f.discr ≤ discr_bound f := by
  have h_radical_ge_one : 1 ≤ max_distance f.discr := adelic_structure.radical_at_least_one_discriminant_height_main f.discr
  have radical_le_abs_2 : max_distance f.discr ≤ |(f.discr : ℝ)| := adelic_structure.radical_le_abs f.discr hdisc
  have h_one_le_abs_discr : (1 : ℝ) ≤ |(f.discr : ℝ)| := by
    have : (1 : ℤ) ≤ |f.discr| := Int.one_le_abs hdisc
    exact_mod_cast this
  have exp_nilpotent_intertiner : (0 : ℝ) ≤ 1 / ((f.natDegree : ℝ) * ((f.natDegree : ℝ) - 1)) := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast h
      apply div_nonneg zero_le_one
      apply mul_nonneg (Nat.cast_nonneg _)
      linarith
  unfold discr_bound
  apply le_min radical_le_abs_2
  have := Real.one_le_rpow h_one_le_abs_discr exp_nilpotent_intertiner
  nlinarith

end iterate_and_discriminant_bounds

theorem iterate_and_discriminant_bounds : lift_implication_to_lift_preservation_main_theorems_3 := by
  intro G G' hL hD g d main_theorem_assembly_3 f hm total_coeff_degree hdisc α hα β hβ
  have h1 := (hD g d main_theorem_assembly_3 f total_coeff_degree hdisc α hα β hβ).1
  rw [hm.leadingCoeff, one_mul] at h1
  set ε : ℝ := 1 / ((g : ℝ) + 1) with hε
  have hε0 : 0 ≤ ε := by positivity
  have computable_bound_existence_established := iterate_and_discriminant_bounds.discriminant_valuation_bound_iterate_and_discriminant_bounds f hdisc
  have h_radical_ge_one : 1 ≤ max_distance f.discr := adelic_structure.radical_at_least_one_discriminant_height_main f.discr
  have hdb : 0 < discr_bound f := lt_of_lt_of_le (by linarith) computable_bound_existence_established
  have h_iso : ((G g : ℕ) : ℝ) ≤ ((G' g : ℕ) : ℝ) := by
    exact_mod_cast le_trans (iterate_and_discriminant_bounds.iterate_bound_ninety_nine hL.1 g) (hL.2 g)
  calc ‖α - β‖ ≤ (G g : ℝ) * discr_bound f * max_distance f.discr ^ ε := h1
    _ ≤ (G' g : ℝ) * discr_bound f * max_distance f.discr ^ ε := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_iso hdb.le)
          (Real.rpow_nonneg (by linarith) _)
    _ ≤ (G' g : ℝ) * discr_bound f * discr_bound f ^ ε := by
        gcongr
    _ = (G' g : ℝ) * discr_bound f ^ (1 + ε) := by
        rw [Real.rpow_add hdb, Real.rpow_one, mul_assoc]

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
