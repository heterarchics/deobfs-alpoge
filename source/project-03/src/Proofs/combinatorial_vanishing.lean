module
public import Proofs.height_bound_inequalities

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

theorem combinatorial_array_vanishing_bound {A : ℕ → ℕ → ℕ → ℕ} {supported_by_K_only : ℕ → ℕ} (h_matrix_eq : linear_forms_log_bound A) (h_last_component_9 : multiplicative_order_height_bound supported_by_K_only)
    (h_one_le_prod : polynomial_evaluation_height_bound_height_and_lattice_definitions) (h_cond_3 : coordinate_height_le_total) (prod_in_weight_submodule : log_inequality_elementary_height_and_lattice_definitions_3) (hB : height_basic_inequalities) :
    vanishing_bound_uniform (explicit_constant_formula_height_and_lattice_definitions A supported_by_K_only) := by
  intro n e d K _ _ hd α P hnd total_coeff_degree k hsum hsome
  obtain ⟨hα0, bounded_integral_power_and_root⟩ := hnd
  have hc : (fun l => (P l).eval (k : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hsome; intro h; exact hi (congrFun h i)
  obtain ⟨i, j, hij, _, _, v_le_bound_expr⟩ := h_matrix_eq K d hd n (fun l => (P l).eval (k : K)) α k hα0 hc hsum
  have zero_character_bounded_denominator : α i / α j ≠ 0 := div_ne_zero (hα0 i) (hα0 j)
  have ideal_restriction_norm_bound := h_last_component_9 K d hd (α i / α j) zero_character_bounded_denominator (bounded_integral_power_and_root i j hij)
  have transition_matrix_existence : (0 : ℝ) ≤ |(k : ℝ)| := abs_nonneg _
  have exists_compatible_beta : |(k : ℝ)| ≤ (supported_by_K_only d : ℝ) * (|(k : ℝ)| * height_with_unity_prepended ![α i / α j]) := by
    have := mul_le_mul_of_nonneg_left ideal_restriction_norm_bound transition_matrix_existence
    linarith
  obtain ⟨h_poly_coeff_nonneg, hAD⟩ := hB.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [height_bound_alpha] at hAD; linarith
  have hP0 : ∀ l, 0 ≤ height_with_unity_prepended (fun j : Fin (e + 1) => (P l).coeff j) := fun l => (hB.1 K _ _).1
  set channel_compatible : ℝ := Real.log (|(k : ℝ)| + 1) with cardinality_bound_4
  have h_log_nonneg_8 : 0 ≤ channel_compatible := Real.log_nonneg (by linarith)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_log_le_sub_one : Real.log ((e : ℝ) + 1) ≤ e := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (e : ℝ) + 1 by positivity); linarith
  have log_height_bound_2 : ∀ l, height_with_unity_prepended ![(P l).eval (k : K)] + height_with_unity_prepended ![α l] ≤
      height_with_unity_prepended (fun j : Fin (e + 1) => (P l).coeff j) + height_with_unity_prepended α + e * channel_compatible + e := by
    intro l
    have h1 := h_one_le_prod K e (P l) (total_coeff_degree l) k
    have h2 := h_cond_3 K n α l
    linarith
  have h_sum_bound_10 : ∑ l, (height_with_unity_prepended ![(P l).eval (k : K)] + height_with_unity_prepended ![α l]) ≤
      combined_height e α P + n * height_with_unity_prepended α + n * e * channel_compatible + n * e := by
    calc ∑ l, (height_with_unity_prepended ![(P l).eval (k : K)] + height_with_unity_prepended ![α l])
        ≤ ∑ l : Fin n, (height_with_unity_prepended (fun j : Fin (e + 1) => (P l).coeff j) + height_with_unity_prepended α + e * channel_compatible + e) :=
          Finset.sum_le_sum fun l _ => log_height_bound_2 l
      _ = (∑ l : Fin n, height_with_unity_prepended (fun j : Fin (e + 1) => (P l).coeff j)) + n * (height_with_unity_prepended α + e * channel_compatible + e) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ combined_height e α P + n * height_with_unity_prepended α + n * e * channel_compatible + n * e := by simp only [combined_height]; nlinarith
  set X : ℝ := 1 + combined_height e α P + Real.log |(discr K : ℝ)| with hX
  have height_nonneg : 0 ≤ combined_height e α P := by
    simp only [combined_height]; exact add_nonneg h_poly_coeff_nonneg (Finset.sum_nonneg fun l _ => hP0 l)
  have hX1 : 1 ≤ X := by linarith
  set c2 : ℝ := 2 * ((n : ℝ) ^ 2 + 2) with norm_inv_two_complex_le_one
  have h_nu_eval : 0 ≤ c2 := by positivity
  set am : ℝ := (sup_A_k_d A n d : ℝ) with ham
  have h_am_nonneg : 0 ≤ am := Nat.cast_nonneg _
  set C1 : ℝ := c2 * (n + 1 + n * e) + am with spectrum_map_comp
  set galois_ring_of_integers : ℝ := c2 * n * e with implication_chain
  have galois_ring_nonneg : 0 ≤ galois_ring_of_integers := by positivity
  have height_le_combined : height_with_unity_prepended α ≤ combined_height e α P := by
    simp only [combined_height]; have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hP0 l; linarith
  have hbound : |(k : ℝ)| * height_with_unity_prepended ![α i / α j] ≤ C1 * X + galois_ring_of_integers * channel_compatible := by
    refine v_le_bound_expr.trans ?_
    have h1 : c2 * ∑ l, (height_with_unity_prepended ![(P l).eval (k : K)] + height_with_unity_prepended ![α l]) ≤
        c2 * (combined_height e α P + n * height_with_unity_prepended α + n * e * channel_compatible + n * e) := mul_le_mul_of_nonneg_left h_sum_bound_10 h_nu_eval
    have h2 : (n : ℝ) * height_with_unity_prepended α ≤ n * X := mul_le_mul_of_nonneg_left (by linarith) quadratic_form_real_part_nonnegativity
    have h3 : (n : ℝ) * e ≤ n * e * X := le_mul_of_one_le_right (by positivity) hX1
    have h4 : combined_height e α P + n * height_with_unity_prepended α + n * e ≤ (1 + n + n * e) * X := by linarith
    have h5 : c2 * (combined_height e α P + n * height_with_unity_prepended α + n * e) ≤ c2 * ((1 + n + n * e) * X) :=
      mul_le_mul_of_nonneg_left h4 h_nu_eval
    have reduction_coordinate_height_dichotomy : am * (1 + Real.log |(discr K : ℝ)|) ≤ am * X := mul_le_mul_of_nonneg_left (by linarith) h_am_nonneg
    have e1 : c2 * (combined_height e α P + n * height_with_unity_prepended α + n * e * channel_compatible + n * e) =
        c2 * (combined_height e α P + n * height_with_unity_prepended α + n * e) + c2 * n * e * channel_compatible := by ring
    have e2 : C1 * X + galois_ring_of_integers * channel_compatible = c2 * ((1 + n + n * e) * X) + am * X + c2 * n * e * channel_compatible := by
      rw [spectrum_map_comp, implication_chain]; ring
    rw [e2]
    linarith
  have h_sigma_on_closure : (0 : ℝ) ≤ supported_by_K_only d := Nat.cast_nonneg _
  have hfin : |(k : ℝ)| ≤ (supported_by_K_only d : ℝ) * C1 * X + ((supported_by_K_only d : ℝ) * galois_ring_of_integers) * channel_compatible := by
    have := mul_le_mul_of_nonneg_left hbound h_sigma_on_closure
    have eval_rename_sum_inr_eq_aeval_map : (supported_by_K_only d : ℝ) * (C1 * X + galois_ring_of_integers * channel_compatible) = (supported_by_K_only d : ℝ) * C1 * X + ((supported_by_K_only d : ℝ) * galois_ring_of_integers) * channel_compatible := by ring
    linarith
  have habs := prod_in_weight_submodule |(k : ℝ)| ((supported_by_K_only d : ℝ) * C1 * X) ((supported_by_K_only d : ℝ) * galois_ring_of_integers) transition_matrix_existence (by positivity) hfin
  have hcast : (explicit_constant_formula_height_and_lattice_definitions A supported_by_K_only n e d : ℝ) = 2 * (supported_by_K_only d : ℝ) * C1 + ((supported_by_K_only d : ℝ) * galois_ring_of_integers) ^ 2 := by
    simp only [explicit_constant_formula_height_and_lattice_definitions, spectrum_map_comp, implication_chain, norm_inv_two_complex_le_one, ham]; push_cast; ring
  rw [hcast]
  have hsq : ((supported_by_K_only d : ℝ) * galois_ring_of_integers) ^ 2 ≤ ((supported_by_K_only d : ℝ) * galois_ring_of_integers) ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
  have bounded_rational_projection_from_linear_map : (2 * (supported_by_K_only d : ℝ) * C1 + ((supported_by_K_only d : ℝ) * galois_ring_of_integers) ^ 2) * X =
      2 * ((supported_by_K_only d : ℝ) * C1 * X) + ((supported_by_K_only d : ℝ) * galois_ring_of_integers) ^ 2 * X := by ring
  rw [bounded_rational_projection_from_linear_map]
  linarith

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
