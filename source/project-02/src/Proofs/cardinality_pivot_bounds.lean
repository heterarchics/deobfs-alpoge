module
public import Proofs.bounded_model_cocycle
public import Proofs.iterate_bound_computability

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {G : ℕ → ℕ} {s : graph_data_with_weight_condition} {b : ℕ}

theorem configuration_data.char_poly_eval_bound (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (Λ : Set (configuration_data s)) : Nat.card Λ ≤ iterated_99_composition G b := by
  have hs₀ : s.model_bounded (G^[0] b) := hs
  have hD : Nat.card (Fin (fiber_dim_formula s.σ.g 4)) ≤ G^[6] b :=
    hG.fin_card_le_iterated_growth (fiber_dim_formula_iterate_upper_bound hG (i := 2) (hG.weight_dominate 2 hs.model.genus_2) (hG.iterate_bound_1000 (i := 0) (by norm_num)))
  have hL : Nat.card s.extended_vertex_type ≤ G^[4] b := hs₀.extended_vertex_type_card_bound hG
  have hE : Nat.card (extended_fiber_index s.σ.g → Fin s.degree_bound_extended_vertex_fiber_types) ≤ G^[12] b := hs₀.card_function_type_bound hG
  have hN : Nat.card (Fin (s.local_height_error_bound + 1)) ≤ G^[21] b := hG.fin_card_le_iterated_growth (hG.iterate_succ_strict_growth (hs₀.auxiliary_card_degree_expr_bounded_by_iterate hG))
  have h_theta_diff_2 : Nat.card (Fin (fiber_dim_formula s.σ.g 4) → s.extended_vertex_type) ≤ G^[7] b :=
    hG.pi_finite_card_le_iterated_growth hD (hG.up hL (by norm_num))
  have h_card_bound_39 : Nat.card (Fin (fiber_dim_formula s.σ.g 4) → extended_fiber_index s.σ.g → Fin s.degree_bound_extended_vertex_fiber_types) ≤ G^[13] b :=
    hG.pi_finite_card_le_iterated_growth (hG.up hD (by norm_num)) hE
  have h_s_apply_9 : Nat.card (Fin (fiber_dim_formula s.σ.g 4) → Fin (fiber_dim_formula s.σ.g 4) → extended_fiber_index s.σ.g → Fin s.degree_bound_extended_vertex_fiber_types) ≤
      G^[14] b :=
    hG.pi_finite_card_le_iterated_growth (hG.up hD (by norm_num)) h_card_bound_39
  have valuation_bounds_5 : Nat.card (Fin (fiber_dim_formula s.σ.g 4) → Fin (s.local_height_error_bound + 1)) ≤ G^[22] b :=
    hG.pi_finite_card_le_iterated_growth (hG.up hD (by norm_num)) hN
  have hB : ∀ {j : ℕ}, Nat.card Bool ≤ G^[j + 1] b := hG.bool_card_le_iterated_growth_instance
  have q_fields := hG.prod_card_le_iterated_growth (hB (j := 26)) <| hG.prod_card_le_iterated_growth (hB (j := 25)) <|
    hG.prod_card_le_iterated_growth (hG.up (hG.set_card_le_iterated_growth hL) (j := 25) (by norm_num)) <|
    hG.prod_card_le_iterated_growth (hG.up h_theta_diff_2 (j := 24) (by norm_num)) <| hG.prod_card_le_iterated_growth (hG.up h_card_bound_39 (j := 23) (by norm_num)) <|
    hG.prod_card_le_iterated_growth (hG.up h_s_apply_9 (j := 22) (by norm_num)) valuation_bounds_5
  have hinj : Function.Injective
      (fun t : configuration_data s => (t.infinite, t.good, t.lines, t.line, t.local_degree, t.bump_function, t.index)) := fun t t' h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
    exact configuration_data.ext h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact hG.bounded_iterate_implies_one_step (n := 28) (by norm_num) (hG.subtype_card_le_iterated_growth (· ∈ Λ) (hG.injective_card_le_iterated_growth hinj q_fields))

theorem configuration_data.pivot_element_satisfies_bound (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (Λ : Set (configuration_data s)) {A : ℕ} (hA : A ≤ b)
    (pivot : Fin (fiber_dim_formula s.σ.g 4)) : (configuration_data.degree_threshold_bound Λ A pivot).model_bounded (iterated_99_composition G b) := by
  have hs₀ : s.model_bounded (G^[0] b) := hs
  exact ⟨hG.bounded_iterate_implies_one_step (n := 0) (by norm_num) hA, fun f l =>
    hG.bounded_iterate_implies_one_step (n := 20) (by norm_num) ((Fin.is_le (f.1.index l)).trans (hs₀.auxiliary_card_degree_expr_bounded_by_iterate hG))⟩

variable {R : ℕ}

theorem strategy_config_type.card_bound_first_component_linear_recurrence_and_polynomial_bounds (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (τ : strategy_config_type s R) : Nat.card τ.2.1 ≤ iterated_99_composition G b :=
  hG.bounded_iterate_implies_one_step (n := 1) (by norm_num)
    (hG.subtype_card_le_iterated_growth (· ∈ τ.2.1) (hG.prod_card_le_iterated_growth (i := 0) hs.model.torsor_construction hs.model.torsor_construction))

theorem strategy_config_type.fiber_product_image_upper_bound (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (hR : R ≤ b) (τ : strategy_config_type s R) :
    Nat.card τ.2.2 ≤ iterated_99_composition G b := by
  have hs₀ : s.model_bounded (G^[0] b) := hs
  have hr : Nat.card (Fin s.β.r) ≤ G^[0] b := hG.fin_card_le_iterated_growth hs.branch.values
  have hR₁ : Nat.card (Fin (R + 1)) ≤ G^[1] b := hG.fin_card_le_iterated_growth (hG.iterate_succ_strict_growth (i := 0) hR)
  have valuation_shift : Nat.card (Fin s.β.r → Fin (R + 1)) ≤ G^[2] b := hG.pi_finite_card_le_iterated_growth (hG.up hr (by norm_num)) hR₁
  have h_card_bound_53 : Nat.card (Fin s.β.r → Fin s.β.r → Fin (R + 1)) ≤ G^[3] b :=
    hG.pi_finite_card_le_iterated_growth (hG.up hr (by norm_num)) valuation_shift
  have h_card_bound_43 : Nat.card (strategy_state_type s.β.r R) ≤ G^[6] b :=
    hG.prod_card_le_iterated_growth (hG.bool_card_le_iterated_growth_instance (i := 4)) <|
      hG.prod_card_le_iterated_growth (hG.set_card_le_iterated_growth (hs₀.card_fin_bound_cardinality_degree_bounds_3 hG)) (hG.prod_card_le_iterated_growth h_card_bound_53 h_card_bound_53)
  exact hG.bounded_iterate_implies_one_step (n := 6) (by norm_num) (hG.subtype_card_le_iterated_growth (· ∈ τ.2.2) h_card_bound_43)

theorem strategy_config_type.pivot_element_satisfies_bound (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (hR : R ≤ b) (τ : strategy_config_type s R) {A : ℕ} (hA : A ≤ b)
    {root : Fin s.β.r} (hτ : τ.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation root) : (τ.degree_threshold_bound A root hτ).model_bounded (iterated_99_composition G b) := by
  have hs₀ : s.model_bounded (G^[0] b) := hs
  have evaluate_at_onepoint : ∀ x : Fin (R + 1), (x : ℕ) ≤ iterated_99_composition G b := fun x =>
    hG.bounded_iterate_implies_one_step (n := 0) (by norm_num) ((Fin.is_le x).trans hR)
  exact ⟨hG.bounded_iterate_implies_one_step (n := 0) (by norm_num) hA, hG.bounded_iterate_implies_one_step (n := 5) (by norm_num) (hs₀.four_sigma_squared_bound hG),
    fun f k l => evaluate_at_onepoint (f.1.2.2.1 k l), fun f k l => evaluate_at_onepoint (f.1.2.2.2 k l)⟩

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
