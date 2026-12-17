import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem five_hypotheses_imply_linear_independence_vanishing : lattice_axioms_to_linear_independence_vanishing := by
  intro cl hK k F _ _ _ _ X E T M u t hu total_coeff_degree
  have hM := cl.valuation_log_index_multiplicative_height_valuation_decompositio
  have hA := cl.multiplicative_to_additive_valuation
  have hP1 : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.to_fin_conversion P.frame_K_of_other_place = 1 := fun P => P.valuation_uniformizer_val cl.h_val_surjective
  have hP0 : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.frame_K_of_other_place ≠ 0 := fun P => P.valuation_uniformizer_is_nonzero cl.h_val_surjective
  set valuation_integral_closure_galois : divisor_data k F := ∑ Q ∈ T, Finsupp.single Q (M Q : ℤ) with h_det_eq_4
  have eval_complex_eq : ∀ Q, valuation_integral_closure_galois Q = if Q ∈ T then (M Q : ℤ) else 0 := by
    intro Q
    rw [h_det_eq_4, Finsupp.finset_sum_apply]
    simp [Finsupp.single_apply]
  have h_nat_degree_eq_5 : valuation_integral_closure_galois.degree_2 = ∑ Q ∈ T, (M Q : ℤ) := by
    show degree_add_monoid_hom (k := k) (F := F) valuation_integral_closure_galois = _
    rw [h_det_eq_4, map_sum]
    exact Finset.sum_congr rfl fun Q _ => witt_vector_single_valuation Q _
  have h_k_exists : 2 * (genus_2 k F : ℤ) - 2 < (E - valuation_integral_closure_galois).degree_2 := by
    rw [degree_sub, h_nat_degree_eq_5]
    exact_mod_cast total_coeff_degree
  have extended_scheme_structure_instance := ((hK k F X).2 (E - valuation_integral_closure_galois)).2.2.2.2.2.2 h_k_exists
  let c : valuation_subring_data_reduced_basis_valuation k F → ℤ → k := fun P i => t P i.toNat
  let poly : valuation_subring_data_reduced_basis_valuation k F → F := fun P =>
    ∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.frame_K_of_other_place ^ i
  choose polynomial_expression_quadratic_form_packing_bounds poly_quadratic_bound h_packing_bound using fun P => extended_scheme_structure_instance P (poly P / u P)
  have coefficients_realizable_as_mvpolynomials : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup 1 (poly P) := by
    intro P
    show P.upper_tail_sup 1 (∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.frame_K_of_other_place ^ i)
    refine P.valuation_sum_of_each_ge hA _ _ _ fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.1 hi).1
    have hz : P.upper_tail_sup i (P.frame_K_of_other_place ^ i) := Or.inr (by rw [P.valuation_int_pow_scales hM (hP0 P), hP1 P, mul_one])
    have h2 := P.field_valuation_mul hM (P.zero_algebraMap cl.trivial_on_base (c P i)) hz
    rw [zero_add] at h2
    exact P.val_mono_valuation_algebraic_properties_3 hi1 h2
  have h_ne_zero_x : ∀ P ∈ T, polynomial_expression_quadratic_form_packing_bounds P ∈ bounded_element_submodule k E := by
    intro P hP
    rw [cl.valuation_ring_membership]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      have hh : Q.upper_tail_sup (-E Q) (poly Q / u Q) := by
        rw [div_eq_mul_inv]
        have hinv : Q.upper_tail_sup (-(E Q + 1)) (u Q)⁻¹ := Or.inr (by rw [Q.valuation_inv_negates hM (hu Q hP).1, (hu Q hP).2])
        have := Q.field_valuation_mul hM (coefficients_realizable_as_mvpolynomials Q) hinv
        exact Q.val_mono_valuation_algebraic_properties_3 (by omega) this
      have h1 : Q.upper_tail_sup (-E Q) (polynomial_expression_quadratic_form_packing_bounds Q - poly Q / u Q) :=
        Q.val_mono_valuation_algebraic_properties_3 (by rw [Finsupp.sub_apply, eval_complex_eq]; split_ifs <;> omega) (poly_quadratic_bound Q)
      have := hA k F Q (-E Q) _ _ h1 hh
      simpa using this
    · exact Q.val_mono_valuation_algebraic_properties_3 (by rw [Finsupp.sub_apply, eval_complex_eq]; split_ifs <;> omega) (h_packing_bound P Q hQ)
  refine ⟨∑ P ∈ T, polynomial_expression_quadratic_form_packing_bounds P, Submodule.sum_mem _ h_ne_zero_x, fun P hP N hN => ?_⟩
  obtain ⟨hu0, huo⟩ := hu P hP
  have hm_applied : (E - valuation_integral_closure_galois) P = E P - M P := by rw [Finsupp.sub_apply, eval_complex_eq, if_pos hP]
  have hu' : P.upper_tail_sup (E P + 1) (u P) := Or.inr huo.ge
  have h_prod_bound : P.upper_tail_sup (M P + 1) ((∑ Q ∈ T, polynomial_expression_quadratic_form_packing_bounds Q) * u P - poly P) := by
    have hsplit : (∑ Q ∈ T, polynomial_expression_quadratic_form_packing_bounds Q) * u P - poly P =
        (polynomial_expression_quadratic_form_packing_bounds P - poly P / u P) * u P + (∑ Q ∈ T.erase P, polynomial_expression_quadratic_form_packing_bounds Q) * u P := by
      rw [← Finset.add_sum_erase T polynomial_expression_quadratic_form_packing_bounds hP, sub_mul, div_mul_cancel₀ _ hu0]
      ring
    rw [hsplit]
    refine hA k F P _ _ _ ?_ ?_
    · have := P.field_valuation_mul hM (poly_quadratic_bound P) hu'
      rw [hm_applied] at this
      exact P.val_mono_valuation_algebraic_properties_3 (by omega) this
    · have hs : P.upper_tail_sup (-(E - valuation_integral_closure_galois) P) (∑ Q ∈ T.erase P, polynomial_expression_quadratic_form_packing_bounds Q) :=
        P.valuation_sum_of_each_ge hA _ _ _ fun Q hQ => h_packing_bound Q P (Finset.ne_of_mem_erase hQ).symm
      have := P.field_valuation_mul hM hs hu'
      rw [hm_applied] at this
      exact P.val_mono_valuation_algebraic_properties_3 (by omega) this
  have hg : P.upper_tail_sup 0 (((∑ Q ∈ T, polynomial_expression_quadratic_form_packing_bounds Q) * u P - poly P) * P.frame_K_of_other_place ^ (-((M P : ℤ) + 1))) := by
    have hz : P.upper_tail_sup (-((M P : ℤ) + 1)) (P.frame_K_of_other_place ^ (-((M P : ℤ) + 1))) :=
      Or.inr (by rw [P.valuation_int_pow_scales hM (hP0 P), hP1 P, mul_one])
    have := P.field_valuation_mul hM h_prod_bound hz
    simpa using this
  have heq : (∑ Q ∈ T, polynomial_expression_quadratic_form_packing_bounds Q) * u P =
      (∑ i ∈ Finset.Ico (1 : ℤ) (M P + 1), algebraMap k F (c P i) * P.frame_K_of_other_place ^ i) +
      P.frame_K_of_other_place ^ ((M P : ℤ) + 1) * (((∑ Q ∈ T, polynomial_expression_quadratic_form_packing_bounds Q) * u P - poly P) * P.frame_K_of_other_place ^ (-((M P : ℤ) + 1))) := by
    rw [mul_left_comm, ← zpow_add₀ (hP0 P), add_neg_cancel, zpow_zero, mul_one]
    show _ = poly P + _
    ring
  obtain ⟨-, hc⟩ := cl.partial_sum_coeff_recovery k F P P.frame_K_of_other_place _ _ 1 ((M P : ℤ) + 1) (c P) (hP1 P) hg (by omega) heq
  have hN' := Finset.mem_Icc.1 hN
  rw [hc N (Finset.mem_Ico.2 ⟨by exact_mod_cast hN'.1, by omega⟩)]
  simp [c]

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
