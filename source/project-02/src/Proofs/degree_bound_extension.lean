module
public import Proofs.variable_index_expansion
import Proofs.mv_polynomial_l1_norm_2
import Proofs.pderiv_coeff_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivations_and_power_series_independence
open NumberField Height Module MvPolynomial

namespace algebraic_independence_bounding
open bounded_height_framework.V.algebraic_independence_bounding partial_derivative_coefficient_bounds

variable {r : ℕ} {B : Finset (Fin (r + 1))}

section reduction_problem_data

private lemma base_element_not_in_index_set (o : Fin (r + 1)) :
    (variable_index_type_extension_existence_and_growth_bounds.root_element : variable_index_type_extension_existence_and_growth_bounds r B) ∉ linear_vars_excluding o := by
  simp [linear_vars_excluding, variable_index_type_extension_existence_and_growth_bounds.root_element, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image]

private lemma membership_in_index_set_iff (o l : Fin (r + 1)) :
    (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l : variable_index_type_extension_existence_and_growth_bounds r B) ∈ linear_vars_excluding o ↔ l ≠ o := by
  simp [linear_vars_excluding, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image]

private lemma shifted_element_not_in_index_set (o l : Fin (r + 1)) (b : B) :
    variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b ∉ linear_vars_excluding o := by
  simp [linear_vars_excluding, variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image]

private lemma shift_op_element_not_in_index_set (o l : Fin (r + 1)) (b : B) :
    variable_index_type_extension_existence_and_growth_bounds.shift l b ∉ linear_vars_excluding o := by
  simp [linear_vars_excluding, variable_index_type_extension_existence_and_growth_bounds.shift, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image]

private lemma mapped_element_not_in_index_set (o : Fin (r + 1)) (b : B) :
    variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b ∉ linear_vars_excluding o := by
  simp [linear_vars_excluding, variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image]

end reduction_problem_data

theorem main_degree_bound_theorem_extension_existence_and_growth_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {k : Type} [Field k] [NumberField k]
    {θ : k} {g : ℕ} (hμ : ∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ bounded_height_number_field_structure g μ ∧ aeval (fun _ => θ) μ = 0)
    (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (hq : bounded_height_number_field_structure g qs) {e : ℕ} (he : e ≤ g)
    (hr : r + 1 ≤ g) {F : Type} [Field F] [NumberField F] [Algebra k F] (ζ : Fin (r + 1) → F)
    (o : Fin (r + 1)) (ho : ζ o = 1) (hB : ∀ b ∈ B, ζ b ≠ 0) :
    ∃ μ' : MvPolynomial Unit ℤ, bounded_height_number_field_structure (G g) μ' ∧ aeval (fun _ => θ) μ' = 0 ∧
      jacobian_nondegeneracy_algebraic_independence_bounding (linear_vars_excluding o) (system_polynomials_extension_existence_and_growth_bounds (B := B) μ' qs e o)
        (quotient_mk_xb_eq_one_and_sigma_vanishes (algebraMap k F θ) ζ e (aeval ζ (eval_poly_ring_hom θ qs))) ∧
      (∀ i ∉ linear_vars_excluding o, bounded_height_number_field_structure (G g) (system_polynomials_extension_existence_and_growth_bounds (B := B) μ' qs e o i)) ∧
      Fintype.card (variable_index_type_extension_existence_and_growth_bounds r B) ≤ G g := by
  obtain ⟨μ, hμ0, mu_factor, poly_vanishing_at_theta⟩ := hμ
  obtain ⟨μ', ⟨⟩, derivative_nonvanishing_2, h0, h1⟩ := mu_factor.exists_derivative_nonvanishing_factor hμ0 poly_vanishing_at_theta (g' := G g)
    ((by nlinarith : g * (g + 1) ≤ (g + 2) ^ 2).trans
      ((Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)))
  have hg : 1 ≤ g := by omega
  have h_thousand_le : g + 2 ≤ G g := (Nat.le_self_pow (by omega) (g + 2)).trans (hG.2 g)
  set x : variable_index_type_extension_existence_and_growth_bounds r B → F := quotient_mk_xb_eq_one_and_sigma_vanishes (algebraMap k F θ) ζ e (aeval ζ (eval_poly_ring_hom θ qs))
    with hx
  have h_val_ge_one_2 : aeval x (rename (fun _ : Unit => (variable_index_type_extension_existence_and_growth_bounds.root_element : variable_index_type_extension_existence_and_growth_bounds r B)) μ') = 0 := by
    rw [aeval_rename]
    change aeval (algebraMap k F ∘ fun _ : Unit => θ) μ' = 0
    rw [aeval_algebraMap_apply, h0, map_zero]
  have h_gaussian_diff : aeval x (rename (fun _ : Unit => (variable_index_type_extension_existence_and_growth_bounds.root_element : variable_index_type_extension_existence_and_growth_bounds r B))
      (pderiv () μ')) ≠ 0 := by
    rw [aeval_rename]
    change aeval (algebraMap k F ∘ fun _ : Unit => θ) (pderiv () μ') ≠ 0
    rw [aeval_algebraMap_apply]
    exact (map_ne_zero _).mpr h1
  have hb : ∀ b : B, ζ b ≠ 0 := fun b => hB b b.2
  refine ⟨μ', derivative_nonvanishing_2, h0, ⟨fun i _ => ?_, fun v frame_derivative_formula existence_of_differentiable_determinant_function => ?_⟩, fun i _ => ?_, ?_⟩
  · rcases i with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact h_val_ge_one_2
    · change aeval x (if l = o then X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l) - 1 else 0) = 0
      split_ifs with hl
      · rw [map_sub, aeval_X, map_one]
        change ζ l - 1 = 0
        rw [hl, ho, sub_self]
      · exact map_zero _
    · change aeval x (X (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b) * X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image b.1) - X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l)) = 0
      simp only [map_sub, map_mul, aeval_X]
      change ζ l / ζ b * ζ b - ζ l = 0
      rw [div_mul_cancel₀ _ (hb b), sub_self]
    · change aeval x (X (variable_index_type_extension_existence_and_growth_bounds.shift l b) - 1 - X (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b)) = 0
      simp only [map_sub, map_one, aeval_X]
      change 1 + ζ l / ζ b - 1 - ζ l / ζ b = 0
      ring
    · change aeval x (X (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b) * X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image b.1) ^ e - rename_to_expanded_vars_extension_existence_and_growth_bounds qs) = 0
      have hs : aeval x (rename_to_expanded_vars_extension_existence_and_growth_bounds (B := B) qs) = aeval ζ (eval_poly_ring_hom θ qs) := by
        rw [aeval_rename_commutes_extension_existence_and_growth_bounds, aeval_option_map]
        rfl
      rw [map_sub, map_mul, map_pow, aeval_X, aeval_X, hs]
      change aeval ζ (eval_poly_ring_hom θ qs) / ζ b ^ e * ζ b ^ e - aeval ζ (eval_poly_ring_hom θ qs) = 0
      rw [div_mul_cancel₀ _ (pow_ne_zero e (hb b)), sub_self]
  · have key : ∀ i ∉ linear_vars_excluding o, directional_derivative_form_partial_derivative_coefficient_bounds x v (system_polynomials_extension_existence_and_growth_bounds (B := B) μ' qs e o i) = 0 := existence_of_differentiable_determinant_function
    have hc : ∀ l, v (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l) = 0 := by
      intro l
      by_cases hl : l = o
      · have h := key (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image o) fun h => (membership_in_index_set_iff o o).mp h rfl
        have hrel : system_polynomials_extension_existence_and_growth_bounds (B := B) μ' qs e o (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image o) = X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image o) - 1 := by
          simp [system_polynomials_extension_existence_and_growth_bounds, variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image]
        rw [hrel, directional_derivative_sub_partial_derivative_coefficient_bounds, eval_single_variable, eval_one_is_zero, sub_zero] at h
        rw [hl]
        exact h
      · exact frame_derivative_formula _ ((membership_in_index_set_iff o l).mpr hl)
    have hθ : v variable_index_type_extension_existence_and_growth_bounds.root_element = 0 := by
      have h := key _ (base_element_not_in_index_set o)
      have hrel : system_polynomials_extension_existence_and_growth_bounds (B := B) μ' qs e o variable_index_type_extension_existence_and_growth_bounds.root_element =
          rename (fun _ : Unit => (variable_index_type_extension_existence_and_growth_bounds.root_element : variable_index_type_extension_existence_and_growth_bounds r B)) μ' := rfl
      rw [hrel, eval_rename_unit_derivative] at h
      exact (mul_eq_zero.mp h).resolve_right h_gaussian_diff
    have opaque_X_property_from_group_data : directional_derivative_form_partial_derivative_coefficient_bounds x v (rename_to_expanded_vars_extension_existence_and_growth_bounds qs) = 0 := eval_vanishes_on_zero_vars x v fun l hl => by
      obtain ⟨i, -, rfl⟩ :=
        mem_vars_rename (fun o : Option (Fin (r + 1)) => o.elim variable_index_type_extension_existence_and_growth_bounds.root_element variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image) qs hl
      cases i with
      | none => exact hθ
      | some l => exact hc l
    have hq : ∀ l (b : B), v (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b) = 0 := by
      intro l b
      have h := key _ (shifted_element_not_in_index_set o l b)
      have hrel : system_polynomials_extension_existence_and_growth_bounds (B := B) μ' qs e o (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b) =
          X (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b) * X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image b.1) - X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l) := rfl
      simp only [hrel, directional_derivative_sub_partial_derivative_coefficient_bounds, directional_derivative_mul, eval_single_variable, hc, mul_zero, add_zero,
        sub_zero, aeval_X] at h
      exact (mul_eq_zero.mp h).resolve_right (hb b)
    have hs : ∀ l (b : B), v (variable_index_type_extension_existence_and_growth_bounds.shift l b) = 0 := by
      intro l b
      have h := key _ (shift_op_element_not_in_index_set o l b)
      have hrel : system_polynomials_extension_existence_and_growth_bounds (B := B) μ' qs e o (variable_index_type_extension_existence_and_growth_bounds.shift l b) =
          X (variable_index_type_extension_existence_and_growth_bounds.shift l b) - 1 - X (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b) := rfl
      simpa only [hrel, directional_derivative_sub_partial_derivative_coefficient_bounds, eval_single_variable, eval_one_is_zero, hq, sub_zero] using h
    have hd : ∀ b : B, v (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b) = 0 := by
      intro b
      have h := key _ (mapped_element_not_in_index_set o b)
      have hrel : system_polynomials_extension_existence_and_growth_bounds (B := B) μ' qs e o (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b) =
          X (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b) * X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image b.1) ^ e - rename_to_expanded_vars_extension_existence_and_growth_bounds qs := rfl
      have house_pow_le_pow_house : directional_derivative_form_partial_derivative_coefficient_bounds x v (X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image (B := B) b.1) ^ e) = 0 :=
        eval_vanishes_on_zero_vars x v fun l hl => by
          have h' := vars_pow (X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image (B := B) b.1) : MvPolynomial (variable_index_type_extension_existence_and_growth_bounds r B) ℤ) e hl
          rw [vars_X, Finset.mem_singleton] at h'
          rw [h']
          exact hc _
      simp only [hrel, directional_derivative_sub_partial_derivative_coefficient_bounds, directional_derivative_mul, eval_single_variable, house_pow_le_pow_house, opaque_X_property_from_group_data, mul_zero,
        add_zero, sub_zero, map_pow, aeval_X] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero e (hb b))
    funext w
    rcases w with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact hθ
    · exact hc l
    · exact hq l b
    · exact hs l b
    · exact hd b
  · rcases i with ⟨⟩ | l | ⟨l, b⟩ | ⟨l, b⟩ | b
    · exact bounded_height_number_field_structure.rename _ derivative_nonvanishing_2
    · change bounded_height_number_field_structure (G g) (if l = o then X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l) - 1 else 0)
      split_ifs
      · exact bounded_height_number_field_structure.mono (by omega) (bounded_height_number_field_structure.sub_2 (degree_of_variable _) (constant_one_genericity 1))
      · exact zero_polynomial_satisfies_property _
    · change bounded_height_number_field_structure (G g) (X (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b) * X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image b.1) - X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image l))
      exact bounded_height_number_field_structure.mono (by omega) (bounded_height_number_field_structure.sub_2 (bounded_height_number_field_structure.mul (degree_of_variable _) (degree_of_variable _))
        (bounded_height_number_field_structure.mono (by norm_num) (degree_of_variable _)))
    · change bounded_height_number_field_structure (G g) (X (variable_index_type_extension_existence_and_growth_bounds.shift l b) - 1 - X (variable_index_type_extension_existence_and_growth_bounds.derivation_quotient_rule_derivation_quotient_extension l b))
      exact bounded_height_number_field_structure.mono (by omega) (bounded_height_number_field_structure.sub_2 (bounded_height_number_field_structure.sub_2 (degree_of_variable _)
        (constant_one_genericity 1)) (bounded_height_number_field_structure.mono (by norm_num) (degree_of_variable _)))
    · change bounded_height_number_field_structure (G g) (X (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b) * X (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image b.1) ^ e - rename_to_expanded_vars_extension_existence_and_growth_bounds qs)
      have h1 := bounded_height_number_field_structure.mul (degree_of_variable (variable_index_type_extension_existence_and_growth_bounds.variable_index_exponent b))
        (monomial_genericity (variable_index_type_extension_existence_and_growth_bounds.mv_polynomial_var_image (B := B) b.1) e)
      have h2 : bounded_height_number_field_structure g (rename_to_expanded_vars_extension_existence_and_growth_bounds (B := B) qs) := bounded_height_number_field_structure.rename _ hq
      exact bounded_height_number_field_structure.mono (by omega)
        (bounded_height_number_field_structure.sub_2 (bounded_height_number_field_structure.mono (by omega) h1) (bounded_height_number_field_structure.mono (Nat.le_succ g) h2))
  · exact card_variable_index_type_bounded hG hr

end algebraic_independence_bounding

end valuation_height_bounds_3.derivations_and_power_series_independence
