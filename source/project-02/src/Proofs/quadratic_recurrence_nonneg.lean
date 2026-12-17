import Proofs.complexity_height_bounds

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure.field_setup

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem linear_combination_nonnegativity (k : main_prop_structure) (no : coordinate_jacobian_bound) (conditional_select : base_case_property_scheme_height_bounds) (lc : linear_functional_approximation_property) (fb : main_conjecture_statement_scheme_height_bounds_2) (ce : delta_bound_property) (coefficient_true_branch : equivalence_property_height_bound_main_theorems_3)
    (ta : trivial_square_zero_spec) (build_step_result : separable_derivation_existence) (algebraic_dependence_scaling_algebraic_dependence_bounds : valuation_dimension_and_covering_bounds) : main_structure_unitary_approximation_setup := by
  intro S Ω F _ _ _ _ D hD L _ _ t J n' p hB hn htan hs
  have hg : 2 ≤ genus_2 Ω F := hD.genus_2 ▸ hD.low.1
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  obtain ⟨h1, h2⟩ := conditional_select Ω F D.X S.s D.b hD.branch
  choose ξ hξ using fun a => h1 (D.u a)
  obtain ⟨d, hd, hd'⟩ := build_step_result L Ω t hB
  obtain ⟨a, ⟨ha, -⟩, -⟩ := (k.pairing Ω F D.X).1 d 0
  obtain ⟨c, hc⟩ := (ta Ω S.s S.r n' p D.b D.u).1 htan d
  have hka : C.scaled_la_minus_delta ≤ step_mean fun β : ring_hom_data L t => D.color_count.minimum_complexity_bound J (valuation_to_absolute_value_valuation_norm_height_bounds β.1) := by
    refine fb L Ω F t hB hg C S.r ξ d a hd hd' ha ?_ _ hs ?_
    · rw [hC]
      intro η hη h0
      have : prod_mk_2 D.X D.b (fun i => d (D.b i)) η = ∑ a, c a * prod_mk_2 D.X D.b (D.u a) η := by
        simp only [prod_mk_2, hc, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h2 d a ha η hη, this, Finset.sum_eq_zero fun a _ => by rw [← hξ a η hη, h0, mul_zero], neg_zero]
    · rw [hC]
      intro β
      rcases min_choice ((2 * S.g - 2) * sup_det_log_bound (valuation_to_absolute_value_valuation_norm_height_bounds β.1) D.color_count.b D.color_count.u S.r) (⨅ ν, D.color_count.complexity_expression_complexity_and_height_bounds_3 J (valuation_to_absolute_value_valuation_norm_height_bounds β.1) ν) with h | h
      · have := lc L Ω F t hB D.X β hg S.s D.b hD.branch S.r D.u ξ hξ
        rw [hD.genus_2] at this
        rw [solution_data_main_conjecture_and_valuation_frame.minimum_complexity_bound, h]
        exact this
      · have : Nonempty (Fin S.g) := ⟨⟨0, by have := hD.low.1; omega⟩⟩
        obtain ⟨⟨ν, κ⟩, hν⟩ := exists_eq_ciInf_of_finite (f := fun ν => D.color_count.complexity_expression_complexity_and_height_bounds_3 J (valuation_to_absolute_value_valuation_norm_height_bounds β.1) ν)
        have := hB.char
        have hu : valuation_to_absolute_value_valuation_norm_height_bounds β.1 (S.L.factorial : Ω) = 1 := by
          have := β.2.1 (S.L.factorial : L) (Nat.cast_ne_zero.mpr S.L.factorial_ne_zero)
          rw [map_natCast] at this
          simp [valuation_to_absolute_value_coeq, this]
        obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation, -⟩ := ce S Ω F D hD (valuation_to_absolute_value_valuation_norm_height_bounds β.1) (valuation_to_absolute_value_nonarchimedean _) hu ν κ.ν
        obtain ⟨t1, t2⟩ := coefficient_true_branch S Ω F D hD (valuation_to_absolute_value_valuation_norm_height_bounds β.1) ν κ.ν κ.m
        rw [solution_data_main_conjecture_and_valuation_frame.minimum_complexity_bound, h, ← hν]
        exact hn L Ω F t hB D.X β hg S.s D.b hD.branch hD.genus_2 S.r J κ D.u ξ (D.G ν) (D.q ν) _ _
          (add_nonneg c1 t1) c2 hξ (matrix_divisibility_implies_subspace_preservation _ (le_add_of_nonneg_right t1))
          ((t2 _ (add_nonneg c1 t1)).mp (le_add_of_nonneg_left c1))
  have hm : (2 : ℤ) ≤ S.m := by exact_mod_cast hD.low.2.2.2
  obtain ⟨v1, v2⟩ := algebraic_dependence_scaling_algebraic_dependence_bounds L Ω F t hB hg C S.s S.L' S.m S.M' _ D.b D.Q' D.f (hC ▸ hD.branch) (by omega)
    (hC ▸ hD.submodule_family_from_aux.2.1) (hC ▸ hD.clamped_quantized_step.2.1) (hC ▸ hD.basis.1) (k.flatten_triple_indexed_function L Ω F t hB hg C _ hm).1
    (fun β => D.color_count.atom_2 (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) fun β => by rw [hC]; rfl
  obtain ⟨n1, shift_two_2, -⟩ := no L Ω F t hB hg C
  obtain ⟨period_matrix_col0, between_points_inequality⟩ := algebraic_dependence_scaling_algebraic_dependence_bounds L Ω F t hB hg C S.s S.L₁ 1 S.M₁ _ D.b D.Q₁ D.f₁ (hC ▸ hD.branch) one_pos
    (hC ▸ hD.submodule_family_from_aux.2.2) (hC ▸ hD.clamped_quantized_step.2.2) (hC ▸ hD.basis.2) n1 (fun β => D.color_count.log_matrix_V1_height (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) fun β => by rw [hC]; rfl
  have mu := (k.delta_lacunary_formula L Ω F t hB hg C).2.2 _ hm
  have convolution_shift_identity_witt_vector_measure := k.combined_axioms.mean L Ω t hB
  set x : ℝ := S.m * (S.m - 1) / 2 with hx
  have s1 : finite_dg_structure (x • fun β : ring_hom_data L t => D.color_count.minimum_complexity_bound J (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) := convolution_shift_identity_witt_vector_measure.map₂ (fun a _ => x * a) _ _ (by simp) hs hs
  have s2 : finite_dg_structure ((-1 : ℝ) • fun β : ring_hom_data L t => D.color_count.log_matrix_V1_height (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) :=
    convolution_shift_identity_witt_vector_measure.map₂ (fun a _ => -1 * a) _ _ (by simp) period_matrix_col0 period_matrix_col0
  have main_theorem_chain_2_main_implication_chains : finite_dg_structure ((x • fun β : ring_hom_data L t => D.color_count.minimum_complexity_bound J (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) + fun β => D.color_count.atom_2 (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) :=
    convolution_shift_identity_witt_vector_measure.map₂ (fun a b => a + b) _ _ (by simp) s1 v1
  have e : (fun β : ring_hom_data L t => D.color_count.final_bound_expression J (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) = ((x • fun β : ring_hom_data L t => D.color_count.minimum_complexity_bound J (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) +
      fun β => D.color_count.atom_2 (valuation_to_absolute_value_valuation_norm_height_bounds β.1)) + (-1 : ℝ) • fun β : ring_hom_data L t => D.color_count.log_matrix_V1_height (valuation_to_absolute_value_valuation_norm_height_bounds β.1) := by
    funext β
    simp only [solution_data_main_conjecture_and_valuation_frame.final_bound_expression, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hx0 : 0 ≤ x := by
    have : (2 : ℝ) ≤ S.m := by exact_mod_cast hm
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) two_pos.le
  rw [e, convolution_shift_identity_witt_vector_measure.integral_axioms_2.add _ _ main_theorem_chain_2_main_implication_chains s2, convolution_shift_identity_witt_vector_measure.integral_axioms_2.add _ _ s1 v1, convolution_shift_identity_witt_vector_measure.integral_axioms_2.smul _ _ hs, convolution_shift_identity_witt_vector_measure.integral_axioms_2.smul _ _ period_matrix_col0, v2, between_points_inequality, mu,
    Nat.cast_one, shift_two_2]
  push_cast
  have := mul_le_mul_of_nonneg_left hka hx0
  rw [← hx]
  linarith

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure.field_setup
