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

lemma factorial_growth_bound_lift_preservation_main_theorems (d : ℕ) : ((d : ℝ) + 1) ^ (d + 1) ≤ box_set d := by
  have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h2 : (d + 1) ^ (d + 1) ≤ 2 ^ (d + 2) ^ 3 :=
    calc (d + 1) ^ (d + 1) ≤ (2 ^ d) ^ (d + 1) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (d * (d + 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (d + 2) ^ 3 := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        calc d * (d + 1) ≤ (d + 2) * (d + 2) := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (d + 2) * (d + 2) * (d + 2) := Nat.le_mul_of_pos_right _ (by omega)
          _ = (d + 2) ^ 3 := by ring
  unfold box_set
  exact_mod_cast h2

theorem squarefree_binary_form_decomposition_lift_preservation_main_theorems_3 : squarefree_binary_form_decomposition_lift_preservation_main_theorems_2 := by
  intro d G L hG hsq hL
  set p : ℤ[X] := MvPolynomial.aeval ![X, (1 : ℤ[X])] G with poly_map_exists
  have h_left_inverse : p.homogenize d = G := homogenize_eq_of_isHomogeneous hG poly_map_exists.symm
  have hpd : p.natDegree ≤ d := by
    have := shifted_polynomial_homogenization.homogenize_aeval_natDegree p d
    rwa [h_left_inverse, ← poly_map_exists] at this
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, homogenize_zero] at h_left_inverse
    rw [← h_left_inverse, map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨t, htd, ht⟩ := shifted_polynomial_homogenization.exists_nonvanishing_homogenization_eval hp0 hpd
  have hfc : (shifted_polynomial_homogenization.shifted_polynomial_sum p d (t : ℤ)).coeff d ≠ 0 := by
    rw [shifted_polynomial_homogenization.shifted_poly_coeff_d]
    exact ht
  have hfd := natDegree_eq_of_le_of_coeff_ne_zero (shifted_polynomial_homogenization.shifted_poly_degree_bound_shifted_polynomial_homogenization p d t) hfc
  have rational_in_zmultiples_implies_zero : shifted_polynomial_homogenization.shifted_polynomial_sum p d (t : ℤ) ≠ 0 := fun h => hfc (by rw [h, coeff_zero])
  have h_squarefree : Squarefree ((shifted_polynomial_homogenization.shifted_polynomial_sum p d (t : ℤ)).map (Int.castRingHom ℚ)) := by
    rw [shifted_polynomial_homogenization.dehomogenize_map_commute]
    refine shifted_polynomial_homogenization.dehomogenized_squarefree (natDegree_map_le.trans hpd) ?_ ?_
    · rw [← shifted_polynomial_homogenization.dehomogenize_map_commute,
        natDegree_map_eq_of_injective (RingHom.injective_int _), hfd]
    · rw [homogenize_map, h_left_inverse]
      exact hsq
  have hLp : ∀ i ≤ d, |(p.coeff i : ℝ)| ≤ L := by
    intro i hi
    have := hL (Finsupp.single 0 i + Finsupp.single 1 (d - i))
    rw [← h_left_inverse, coeff_homogenize, if_pos (by simp; omega)] at this
    simpa using this
  have l_pos : 0 ≤ L := (abs_nonneg _).trans (hLp 0 (Nat.zero_le _))
  have hc : ((d : ℝ) + 1) ^ (d + 1) * L ≤ box_set d * L :=
    mul_le_mul_of_nonneg_right (factorial_growth_bound_lift_preservation_main_theorems d) l_pos
  refine ⟨shifted_polynomial_homogenization.shifted_polynomial_sum p d t, t, htd, rational_in_zmultiples_implies_zero, hfd,
    shifted_polynomial_homogenization.int_squarefree_implies_nonzero_discriminant h_squarefree, le_trans ?_ hc, ?_⟩
  · unfold size
    rcases (shifted_polynomial_homogenization.shifted_polynomial_sum p d (t : ℤ)).support.eq_empty_or_nonempty with he | kernel_nonzero
    · have h0 : (0 : ℝ) ≤ ((d : ℝ) + 1) ^ (d + 1) * L := mul_nonneg (by positivity) l_pos
      rw [he]
      simpa using h0
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ kernel_nonzero
        (fun i => ((shifted_polynomial_homogenization.shifted_polynomial_sum p d (t : ℤ)).coeff i).natAbs)
      rw [hk, Nat.cast_natAbs, Int.cast_abs]
      exact shifted_polynomial_homogenization.dehomogenized_coeff_bound p d t htd L hLp k
  · intro x y
    rw [shifted_polynomial_homogenization.shifted_poly_homogenize_eq_mv, shifted_polynomial_homogenization.homogenize_eval_dehomogenize_shifted_polynomial_homogenization hpd, h_left_inverse]

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
