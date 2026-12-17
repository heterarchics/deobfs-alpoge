import Proofs.witt_operator_conjecture
import Proofs.witt_vector_nonvanishing

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds alg_closure_zmod_p_probabilistic_independence_bounds dense_data_structure Core)

namespace main_conjecture_def
variable {p : ℕ} [Fact p.Prime]

theorem of_witt_vector_fundamentals_2 [NeZero p] (y : witt_vector_over_Zp p) : matrix_factorization_of_submodule (embedding_matrix y) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h false
  simp [embedding_matrix] at this

end main_conjecture_def

open main_conjecture_def in
theorem witt_vector_structure_instance_witt_vector_fundamentals : main_conjecture_def := by
  intro lim row_at_label levels h_intro_51 p _ _ W _ D S U lam m hU hI ok o ho ξ index_map_2 ι lift_family_to c t hξ neg_varpi_le_xi h_main_bound_2 hunif
  by_cases hc : o + 1 ≤ c ∨ t = 0
  · refine row_at_label p W D S U lam m hU hI ok o ho ξ index_map_2 hξ neg_varpi_le_xi _ _ hunif (of_witt_vector_fundamentals_2 _) fun k => ?_
    cases k
    · exact ⟨1, by simp [embedding_matrix]⟩
    · refine ⟨0, ?_⟩
      simp only [embedding_matrix, Matrix.of_apply, ite_true, Int.cast_zero, sub_zero]
      rcases hc with hc | hc
      · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hc) _
      · simp [hc]
  push Not at hc
  obtain ⟨hc, ht⟩ := hc
  have co_intertwining : c ≤ o := Nat.lt_succ_iff.1 hc
  set u : (positive_valuation_set p)ˣ := Units.mk0 t ht
  set X := theta_specialization ι (single_finsupp_probabilistic_independence_bounds 1 : localization_at_prime_derivation_existence_localization p m)
  set V := bool_indexed_family_zmod lift_family_to X 0 with hV
  set V' : Bool → saturation_set → ZMod (p ^ (o + 1)) := fun b ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (V b ω) with hV'
  set e : Unit × Fin (m + 1) → ℝ≥0 := Pi.single ((), ⟨o, ho⟩) 1
  set e' : Unit × Fin (o + 1) → ℝ≥0 := Pi.single ((), Fin.last o) 1 with coroot_commutes_with_other_e
  set w_is_grade_zero : Matrix Unit Bool (witt_vector_over_Zp p) := embedding_matrix ((p : witt_vector_over_Zp p) ^ c) with hw0
  have h_proper_action_11 : proper_analytic_action_data fun ω b => V' b ω := truncation_preserves_property_module_map_teichmuller hunif (k := fun _ => o + 1) fun _ => by omega
  obtain ⟨⟨N, hN, h_nu_in_lattice, h_det_nonzero⟩, N', hN', term_vqowkd, h_second_component_10⟩ :=
    levels p W D S U lam m hU hI ok o ho ξ index_map_2 ι lift_family_to hξ neg_varpi_le_xi h_main_bound_2 hunif
  obtain ⟨C, hC⟩ := h_intro_51 p W D S U lam m hU hI ok o ho ι c u lift_family_to N N' co_intertwining h_main_bound_2 hunif h_nu_in_lattice h_det_nonzero term_vqowkd h_second_component_10
  have hint : index_map_2 V' w_is_grade_zero e' = ξ V w_is_grade_zero e :=
    row_at_label p W D S U lam m hU hI ok o ho ξ index_map_2 hξ neg_varpi_le_xi V w_is_grade_zero hunif (of_witt_vector_fundamentals_2 _) fun k => by
      cases k
      · exact ⟨1, by simp [hw0, embedding_matrix]⟩
      · exact ⟨(p : ℤ) ^ c, by simp [hw0, embedding_matrix]⟩
  have hy : index_map_2 V' w_is_grade_zero e' = S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1)
      (fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)) := by
    set L : Bool → ℤ := fun b => if b then (p : ℤ) ^ c else 1 with hL
    have complexification_tensor_lift_2 : L false = 1 := rfl
    have height_bound_bilinear : (Matrix.of fun (_ : Unit) β => ((L β : ℤ) : witt_vector_over_Zp p)) = w_is_grade_zero := by
      ext _ b
      cases b <;> simp [hL, hw0, embedding_matrix]
    have hY := xi_zeta_witt_vector_nonvanishing.linear_combination_zeta_preservation h_proper_action_11 L complexification_tensor_lift_2
    rw [← height_bound_bilinear, xi_zeta_witt_vector_nonvanishing.character_sum_linear_form_eq neg_varpi_le_xi.2 h_proper_action_11 L complexification_tensor_lift_2, coroot_commutes_with_other_e, S.single_support_cone_pairing_decomposition ok.pf hY, Fin.val_last]
    congr 1
    funext ω
    have hle : o + 1 ≤ m + 1 := by omega
    simp only [Fintype.sum_bool, hL, hV', hV, bool_indexed_family_zmod, ite_true, Bool.false_eq_true, ite_false, zero_mul, add_zero,
      Int.cast_one, one_mul, Int.cast_pow, Int.cast_natCast]
    rw [probabilistic_independence_bounds.reduction_additive hle, probabilistic_independence_bounds.residue_map_multiplicative_valuation_subring_residue_4 hle, probabilistic_independence_bounds.equals_cast_hom hle (_ ^ c), map_pow, map_natCast]
    ring
  have htu : ((u : (positive_valuation_set p)ˣ) : positive_valuation_set p) = t := rfl
  have hx : cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub (N.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D u)) • S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1)
      (fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (ξ V (embedding_matrix ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t)) e) := by
    have h : cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub (N.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D u)) • ξ V w_is_grade_zero e) (ξ V (teichmuller_column_update_algebraic_number_theory_minkowski_2 true u w_is_grade_zero) e) :=
      hN.2 w_is_grade_zero e u (of_witt_vector_fundamentals_2 _)
    have eval2_homogeneous_scaling_compatible_embedding_lifting : teichmuller_column_update_algebraic_number_theory_minkowski_2 true u w_is_grade_zero = embedding_matrix ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b <;> simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, hw0, embedding_matrix, htu, mul_comm]
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, ← hint, hy] at h
    exact h
  have hx' : cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub (N'.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D u⁻¹)) • S.G (indicator_nnreal_module_map_teichmuller U) (o + 1) (o + 1)
      (fun ω => probabilistic_independence_bounds.truncated_composition_in_kernel p (o + 1) (lift_family_to ω + (p : ZMod (p ^ (m + 1))) ^ c * X ω)))
      (index_map_2 V' (embedding_matrix ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t)) e') := by
    have h : cauchy_seq_witt_vector p (fun D => units_to_order_iso_sub (N'.tor p D (inverse_iterate_frobenius_units_algebraic_number_theory_minkowski_2 D u⁻¹)) • index_map_2 V' w_is_grade_zero e')
        (index_map_2 V' (teichmuller_column_update_algebraic_number_theory_minkowski_2 false u⁻¹ w_is_grade_zero) e') :=
      hN'.2 w_is_grade_zero e' u⁻¹ (of_witt_vector_fundamentals_2 _)
    have hfr : matrix_factorization_of_submodule (teichmuller_column_update_algebraic_number_theory_minkowski_2 false u⁻¹ w_is_grade_zero) := by
      refine linearIndependent_unique_iff.2 fun h0 => ?_
      have := congrFun h0 false
      simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, hw0, embedding_matrix, htu, ht] at this
    have hunit : index_map_2 V' (Matrix.of fun α l => WittVector.teichmuller p t * teichmuller_column_update_algebraic_number_theory_minkowski_2 false u⁻¹ w_is_grade_zero α l) e' =
        index_map_2 V' (teichmuller_column_update_algebraic_number_theory_minkowski_2 false u⁻¹ w_is_grade_zero) e' := neg_varpi_le_xi.2.unit V' (teichmuller_column_update_algebraic_number_theory_minkowski_2 false u⁻¹ w_is_grade_zero) e' (fun _ => WittVector.teichmuller p t) h_proper_action_11 hfr
      fun _ => (Ne.isUnit ht).map (WittVector.teichmuller p)
    have height_bound_bilinear : (Matrix.of fun α l => WittVector.teichmuller p t * teichmuller_column_update_algebraic_number_theory_minkowski_2 false u⁻¹ w_is_grade_zero α l) =
        embedding_matrix ((p : witt_vector_over_Zp p) ^ c * WittVector.teichmuller p t) := by
      ext _ b
      cases b
      · simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, hw0, embedding_matrix, htu, ← map_mul, mul_inv_cancel₀ ht]
      · simp [teichmuller_column_update_algebraic_number_theory_minkowski_2, hw0, embedding_matrix, mul_comm]
    rw [← hunit, height_bound_bilinear, hy] at h
    exact h
  exact xi_zeta_witt_vector_nonvanishing.separation_under lim hx' hx ⟨C, hC⟩

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle
