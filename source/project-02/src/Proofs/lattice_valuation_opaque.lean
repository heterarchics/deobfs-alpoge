import Proofs.valuation_deriv_axioms

namespace bounded_height_framework.reduced_basis_valuation.lattice_reduction_core

open scoped Classical

namespace point_evaluation_vanishing

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

theorem valuation_neg_twice_K (hC : conjecture_bundle_reduced_basis_valuation) (X : Frame k F) (P : valuation_subring_data_reduced_basis_valuation k F) {q : F} (hq : q ∈ X.R 2 0) :
    P.upper_tail_sup (0 - 2 * X.K P) q := by
  have h := (hC.valuation_ring_membership k F _ q).1 hq P
  simpa [Finsupp.add_apply, Finsupp.smul_apply] using h

end point_evaluation_vanishing

open point_evaluation_vanishing in
theorem opaque_prop_a_conclusion : valuation_derivative_compatibility_chain := by
  intro hC h_intro_var_2_2 h_intro_92 k F _ _ _ _ X d a D z N hl hp q hq
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  unfold frame_deriv_sum
  rw [finsum_eq_sum_of_support_subset _ (s := D) ?_]
  · refine Finset.sum_congr rfl fun P hP => ?_
    have hz := (hp.1 P hP).1
    obtain ⟨bound_add_diophantine_approximation_bounds_7, -, -, -, independent_on_Z, -, -, -, hK, hres⟩ := h_intro_var_2_2 k F X P (z P) hz
    have embed_extended_into_augmented := P.valuation_uniformizer_val hC.h_val_surjective
    have hdiff := ((h_intro_92 k F X d a hl).2 P (z P) hz).2.2.1 P.frame_K_of_other_place embed_extended_into_augmented
    have norm_inv_two_rat_le_one := valuation_neg_twice_K hC X P hq
    have H_product_rule : P.upper_tail_sup (0 - 1 * X.K P) (q * (a P.frame_K_of_other_place / X.D P.frame_K_of_other_place - a (z P) / X.D (z P))) := by
      have := P.field_valuation_mul hM norm_inv_two_rat_le_one hdiff
      convert this using 1; ring
    have hreg := (hK 1 0 _).1 H_product_rule
    have house_zero_eq_zero_house_function_and_theta_polynomials := (independent_on_Z 0 _).1 (by simpa using hreg) (-1) (by norm_num)
    rw [hres]
    have key : q * a P.frame_K_of_other_place / X.D P.frame_K_of_other_place / X.D (z P) = q / X.D (z P) ^ 2 * a (z P) +
        q * (a P.frame_K_of_other_place / X.D P.frame_K_of_other_place - a (z P) / X.D (z P)) / X.D (z P) := by
      ring
    rw [key, bound_add_diophantine_approximation_bounds_7, house_zero_eq_zero_house_function_and_theta_polynomials, add_zero]
  · intro P hP
    by_contra h_product_bound_6
    apply hP
    have embed_extended_into_augmented := P.valuation_uniformizer_val hC.h_val_surjective
    obtain ⟨-, -, -, -, -, -, -, -, hK, -⟩ := h_intro_var_2_2 k F X P P.frame_K_of_other_place embed_extended_into_augmented
    have norm_inv_two_rat_le_one := (hK 2 0 q).1 (valuation_neg_twice_K hC X P hq)
    have h1 : P.upper_tail_sup 0 (q / X.D P.frame_K_of_other_place ^ (2 : ℤ) * a P.frame_K_of_other_place) := by
      simpa using P.field_valuation_mul hM norm_inv_two_rat_le_one (hp.2 P h_product_bound_6)
    have h2 : P.upper_tail_sup (0 - 1 * X.K P) (q * a P.frame_K_of_other_place / X.D P.frame_K_of_other_place) := by
      refine (hK 1 0 _).2 ?_
      convert h1 using 1; simp only [zpow_one, zpow_two]; ring
    exact hC.frame_vanishing_2 k F X P _ (by simpa using h2)

end bounded_height_framework.reduced_basis_valuation.lattice_reduction_core
