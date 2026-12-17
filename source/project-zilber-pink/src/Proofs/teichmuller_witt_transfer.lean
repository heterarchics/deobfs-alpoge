import Proofs.fiber_degree_bound_chain

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace teichmuller_update_unit_preservation

variable {p : ℕ} [Fact p.Prime] {A : Type}

theorem teichmuller_update_coeff_zero (t : witt_vector_over_Zp p) (w : Matrix Bool A (witt_vector_over_Zp p)) (α : Bool) (l : A) :
    (matrix_row_swap t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [matrix_row_swap, matrix_sum_elim_construction, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

theorem witt_poly_two_element_property (t : witt_vector_over_Zp p) {w : Matrix Bool A (witt_vector_over_Zp p)} (hw : matrix_factorization_of_submodule w) :
    matrix_factorization_of_submodule (matrix_row_swap t w) := by
  unfold matrix_factorization_of_submodule at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, teichmuller_update_coeff_zero] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption

theorem zmod_difference_is_unit {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : witt_vector_over_Zp p) - (b : witt_vector_over_Zp p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (probabilistic_independence_bounds.positive_valuation_set p) (a : ZMod p) = algebraMap (ZMod p) (probabilistic_independence_bounds.positive_valuation_set p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (probabilistic_independence_bounds.positive_valuation_set p)).injective e'

end teichmuller_update_unit_preservation

open teichmuller_update_unit_preservation

theorem teichmuller_fibre_transfer_result : teichmuller_update_unit_preservation := by
  intro h_intro_37 h_weight_bound_8 h_regularization intro_3 intro_param_2 p _ _ W n ζ ξ κ _ _ _ _ h_ring orbit_separation A _ _ Z w j k N c s one_point_weighted_sum_probabilistic_independence_bounds hw hinj hunit
    hc0 hc1 hcle
  show dist (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) (fun v => c v • ξ Z (matrix_row_swap (N v : witt_vector_over_Zp p) w) (indicator_pair_function j))
      (constant_term_to_one_point s)) ((∑ v, c v) • ξ Z (matrix_row_swap s w) (indicator_pair_function j)) ≤ √(2 * κ)
  have hframe : ∀ t : witt_vector_over_Zp p, matrix_factorization_of_submodule (matrix_row_swap t w) := fun t => witt_poly_two_element_property t hw
  have h_red : ∀ v, p_adic_norm_formula (ξ Z (matrix_row_swap (N v : witt_vector_over_Zp p) w) (indicator_pair_function j)) =
      p_adic_norm_formula (ξ Z (matrix_row_swap s w) (indicator_pair_function j)) := by
    intro v
    have h1 := (h_weight_bound_8 p W n ζ ξ κ h_ring Z (matrix_row_swap (N v : witt_vector_over_Zp p) w) j one_point_weighted_sum_probabilistic_independence_bounds (hframe _)).1
    have h2 := (h_weight_bound_8 p W n ζ ξ κ h_ring Z (matrix_row_swap s w) j one_point_weighted_sum_probabilistic_independence_bounds (hframe s)).1
    exact (pow_left_inj₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, eta2_over_eta3_cubed⟩ := h_weight_bound_8 p W n ζ ξ κ h_ring Z (matrix_row_swap s w) j one_point_weighted_sum_probabilistic_independence_bounds (hframe s)
  have kernel_nonzero : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have h_lift_preserves_pair := h_intro_37 p W n ζ ξ κ h_ring Z w j (N 0) (N 1) s one_point_weighted_sum_probabilistic_independence_bounds hw (zmod_difference_is_unit kernel_nonzero)
  have approx_result := intro_param_2 p W k N (fun v => c v • ξ Z (matrix_row_swap (N v : witt_vector_over_Zp p) w) (indicator_pair_function j)) s hinj
  simp only [hc0, hc1, one_smul, h_lift_preserves_pair, normed_smul_metric_space.norm_smul_nnreal, h_red] at approx_result
  rw [← Finset.sum_mul] at approx_result
  have h_separation_4 := intro_3 p W n ζ ξ κ h_ring orbit_separation Z w j (k + 2) N c s one_point_weighted_sum_probabilistic_independence_bounds hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have h_sum_eq_5 : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [h_sum_eq_5] at h_separation_4
  rw [hsum]
  exact h_regularization p W _ _ _ _ κ h_separation_4 (by exact_mod_cast approx_result) g2 eta2_over_eta3_cubed

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
