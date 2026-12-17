import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val.valuation_linear_factor_product

open bounded_height_framework.scheme_height_bounds bounded_height_framework.scheme_height_bounds.Val Module reduced_basis_valuation IntermediateField Polynomial
open scoped NNReal

variable {k : Type} [Field k]

theorem valuation_product_linear_factors {β : Valuation k ℝ≥0} {c : k} {ρ : ℝ} (h : gauss_norm_structure β c ρ) {s : ℕ}
    (b : Fin s → k) :
    val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (∏ j, (Polynomial.X - C (b j))) c ρ = ∏ j, max ρ (weight_function_sieve_bilinear_intersection_axioms β (c - b j)) := by
  induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
  | empty => simpa using h.const 1
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, h.mul, h.lin, ih]

theorem polynomial_factor_shift_identity {s : ℕ} (b r : Fin s → k) (c : k) (h : ∑ i, r i = 0) :
    fraction_ring_representation b (fun i => r i * (b i - c)) = (Polynomial.X - C c) * fraction_ring_representation b r := by
  have key : ∀ i, (Polynomial.X - C c) *
      (C (r i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j))) =
      C (r i) * ∏ j, (Polynomial.X - C (b j)) +
        C (r i * (b i - c)) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - C (b j)) := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - C (b j)) (Finset.mem_univ i)]
    simp only [map_mul, map_sub]
    ring
  rw [fraction_ring_representation, fraction_ring_representation, Finset.mul_sum]
  simp_rw [key]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,
    show ∑ i, C (r i) = C (∑ i, r i) from (map_sum C _ _).symm,
    h, map_zero, zero_mul, zero_add]

end bounded_height_framework.scheme_height_bounds.Val.valuation_linear_factor_product

namespace bounded_height_framework.scheme_height_bounds.Val

open valuation_linear_factor_product Module reduced_basis_valuation IntermediateField Polynomial
open scoped NNReal

open scoped Classical in
theorem valuation_partial_sum_bound_holds : val_condition_d := by
  intro hPL witness_exists_3 hRS h_mem_t_4 h_intro_102 k K _ _ _ _ X s b hb β η hη c ρ hρ
  have h_weighted_homog_sum := hPL k β c ρ hρ
  obtain ⟨-, -, total_coeff_degree, -⟩ := witness_exists_3 k K X s b hb
  obtain ⟨hsum, -⟩ := hRS k K X s b hb η hη
  obtain ⟨-, -, pred_trace, -⟩ := h_mem_t_4 k K X s b hb η hη
  set r : Fin s → k := fun i => int_to_zmod_reduction X (b i) η with hr
  set P : ℝ := ∏ j, max ρ (weight_function_sieve_bilinear_intersection_axioms β (c - b j)) with h_p_def_4
  set G : ℝ := val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (fraction_ring_representation b r) c ρ with hG
  have hP : 0 < P := Finset.prod_pos fun j _ => lt_max_of_lt_left hρ
  have h0 : G * P ≤ ⨆ i : Fin (degree_2 X), val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (sqrt_eight_lambda_eta X ((η * minimal_poly_product X b ^ 2) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ)) := by
    have := le_ciSup (f := fun i : Fin (degree_2 X) =>
      val_ev_dominated_by_const (weight_function_sieve_bilinear_intersection_axioms β) (sqrt_eight_lambda_eta X ((η * minimal_poly_product X b ^ 2) ^ (i.1 + 1))) c ρ ^
      (1 / (i.1 + 1 : ℝ))) (Set.finite_range _).bddAbove ⟨0, total_coeff_degree⟩
    simp only [Nat.cast_zero, zero_add, div_one, Real.rpow_one, pow_one] at this
    rwa [pred_trace, h_weighted_homog_sum.mul, valuation_product_linear_factors h_weighted_homog_sum] at this
  have hgs : G * ρ ^ 2 / P ≤ g_image_finset (weight_function_sieve_bilinear_intersection_axioms β) X b 2 η c ρ := by
    have e : G * ρ ^ 2 / P = G * P * (ρ / P) ^ 2 := by field_simp
    rw [e, g_image_finset]
    exact mul_le_mul_of_nonneg_right h0 (sq_nonneg _)
  have hM := h_intro_102 k β s b r c ρ hρ
  constructor
  · calc (β (∑ i with β (b i - c) < ρ, r i) : ℝ) * ρ
        = (β (∑ i with β (b i - c) < ρ, r i) * P) * ρ / P := by field_simp
      _ ≤ (ρ * G) * ρ / P := by
        rw [div_le_div_iff_of_pos_right hP]
        exact mul_le_mul_of_nonneg_right hM hρ.le
      _ = G * ρ ^ 2 / P := by ring
      _ ≤ _ := hgs
  · have hM' := h_intro_102 k β s b (fun i => r i * (b i - c)) c ρ hρ
    rw [polynomial_factor_shift_identity b r c hsum, h_weighted_homog_sum.mul, h_weighted_homog_sum.lin, sub_self, map_zero, NNReal.coe_zero,
      max_eq_left hρ.le] at hM'
    calc (β (∑ i with β (b i - c) < ρ, r i * (b i - c)) : ℝ)
        = (β (∑ i with β (b i - c) < ρ, r i * (b i - c)) * P) / P := by field_simp
      _ ≤ (ρ * (ρ * G)) / P := by
        rw [div_le_div_iff_of_pos_right hP]
        exact hM'
      _ = G * ρ ^ 2 / P := by ring
      _ ≤ _ := hgs

end bounded_height_framework.scheme_height_bounds.Val
