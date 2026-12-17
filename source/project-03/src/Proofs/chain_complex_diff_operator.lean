module
public import Proofs.graded_complex_homotopy

public section

universe u

namespace bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous

open graded_complex

private theorem diff_operator_extension (hloc : kernel_lifting_lemma_graded_flatness_complex_2.{u})
    (hlift : lifting_with_support_and_weight_graded_flatness_complex_2.{u})
    {ι B : Type u} [Fintype ι] [LinearOrder ι] [CommRing B] {C : graded_complex ι B} {j : ℕ}
    {d₀ : ℤ} (hC : C.exactness_above_degree j d₀) {n : ℕ} {m : ℤ}
    {w : Finset ι → Fin (C.rank (j + 1)) → add_monoid_algebra_int_indexed ι B} (hn : 1 ≤ n) (hw : uniform_card_and_degree n w)
    (linear_map_diff : degree_shifted_by_twist (C.twist_shift (j + 1) m) w) (hw0 : C.apply_diff_matrix j w = 0)
    (J : Finset ι) :
    ∃ v : Fin (C.rank (j + 2)) → add_monoid_algebra_int_indexed ι B, (J.card ≠ n → v = 0) ∧
      (∀ l, renaming_disjoint_stabilizer_probabilistic_independence_bounds_2 J (v l)) ∧ (∀ l, coeff_support_sum_eq (C.twist_shift (j + 2) m l) (v l)) ∧
      ((C.diff (j + 1)).map (mv_polynomial_to_add_monoid_algebra_hom ι B)).mulVec v = w J := by
  by_cases left_kernel_of_one_minus_eps : J.card = n
  · obtain ⟨v, h_vec_mul_zero, boolean_component_weight⟩ := hloc ι B C j d₀ hC J (Finset.card_pos.1 (by omega)) m (w J)
      (hw.atom_in_empty_support J) (linear_map_diff J) (congrFun hw0 J)
    obtain ⟨v', lifted_val, lift_witness, hv'⟩ := hlift ι B C (j + 1) J m v h_vec_mul_zero (boolean_component_weight ▸ linear_map_diff J)
    exact ⟨v', fun h => absurd left_kernel_of_one_minus_eps h, lifted_val, lift_witness, hv'.trans boolean_component_weight⟩
  · have h_pos_weight : w J = 0 := not_imp_comm.1 (hw.card_eq J) left_kernel_of_one_minus_eps
    refine ⟨0, fun _ => rfl, fun l => ?_, fun l => ?_, by simp [h_pos_weight]⟩ <;>
      simp [renaming_disjoint_stabilizer_probabilistic_independence_bounds_2, coeff_support_sum_eq]

theorem main_result_21 : base_implies_double_step := by
  intro hloc hlift ι B _ _ _ C j d₀ hC n m w hn hw linear_map_diff hw0
  choose v cons_le_sum_pairs h_vec_mul_zero h_tensor_table_evaluate boolean_component_weight using diff_operator_extension hloc hlift hC hn hw linear_map_diff hw0
  exact ⟨v, ⟨fun J left_kernel_of_one_minus_eps => not_imp_comm.1 (cons_le_sum_pairs J) left_kernel_of_one_minus_eps, h_vec_mul_zero⟩, h_tensor_table_evaluate, funext boolean_component_weight⟩

end bounded_height_framework.gaussian_theta_transformations.hahn_series_homogeneous
