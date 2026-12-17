module
public import Proofs.iterate_size_bounds
public import Proofs.encard_iterate_bounds

@[expose] public section

noncomputable section

open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R : Type} [CommRing R] {ν : subadditive_monotone_functional R} {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {s : graph_data_with_weight_condition} {ψ φ : Type}
include hG

theorem hilbert_iancu_auxiliary_data.model_bounded.encard_bound_shift15 {t : hilbert_iancu_auxiliary_data (extended_fiber_index s.σ.g) s.degree_bound_extended_vertex_fiber_types R}
    (ht : t.model_bounded ν (G^[i] b)) (hs : s.model_bounded (G^[i] b)) : t.bad_prime_set.encard ≤ (G^[i + 15] b : ℕ) := by
  have hκ : Nat.card (extended_fiber_index s.σ.g) ≤ G^[i + 12] b := hG.up (extended_fiber_index_card_bound hG hs.model.genus_2) (by omega)
  have hχ : (⋃ c, bivariate_coeff_range (t.χ c)).encard ≤ (G^[i + 13] b : ℕ) :=
    hG.encard_iUnion_finite_bound hκ fun c => hG.encard_monotone_iterate_bound (ν.encard_poly_bivariate_bound hG (ht.eqn c)) (by omega)
  have hτ : (⋃ γ, coeff_range (t.τ γ)).encard ≤ (G^[i + 13] b : ℕ) :=
    hG.encard_iUnion_finite_bound (graph_data_with_weight_condition.model_bounded.card_function_type_bound hG hs) fun γ =>
      hG.encard_monotone_iterate_bound (ν.encard_poly_univariate_bound hG (ht.trace γ)) (by omega)
  exact hG.encard_monotone_iterate_bound (hG.encard_union_iterate_bound hχ hτ) (by omega)

theorem table_data.model_bounded.encard_bound_transform_shift40 {t : table_data s φ R} (ht : t.model_bounded ν (G^[i] b))
    (hs : s.model_bounded (G^[i] b)) (c : covering_data_linear_recurrence_and_polynomial_bounds s φ) (u : coefficient_data s R) (f : φ) :
    (t.curry_at_pair c u f).encard ≤ (G^[i + 18] b : ℕ) := by
  have hL : Nat.card s.extended_vertex_type ≤ G^[i + 16] b := hG.up (graph_data_with_weight_condition.model_bounded.extended_vertex_type_card_bound hG hs) (by omega)
  have hU : (⋃ η ∈ c.lines f, (t.table f η).bad_prime_set).encard ≤ (G^[i + 17] b : ℕ) :=
    hG.encard_bind_iUnion_finite_bound hL _ fun η =>
      hG.encard_monotone_iterate_bound (hilbert_iancu_auxiliary_data.model_bounded.encard_bound_shift15 hG (ht.table f η) hs) (by omega)
  exact hG.encard_insert_iterate_bound _ hU

theorem pair_data_linear_recurrence_and_polynomial_bounds.model_bounded.encard_bound_transform_shift40 {P : pair_data_linear_recurrence_and_polynomial_bounds R} {u : coefficient_data s R} (hP : P.model_bounded ν (G^[i] b))
    (hu : u.model_bounded ν (G^[i] b)) (hs : s.model_bounded (G^[i] b)) (A : s.σ.Γ) {e : ℕ} (he : e ≤ G^[i] b) :
    (P.curry_at_pair u A e).encard ≤ (G^[i + 36] b : ℕ) := by
  have hE := coefficient_data.model_bounded.size_bound_size_bound_group_2 hG hu hs A
  have hN := ν.product_ball.two_pow_q_le_C hG (i := i + 2) (pair_data_linear_recurrence_and_polynomial_bounds.model_bounded.size_bound_polynomial_element hG hP) (hG.up he (by omega))
  have hB : Nat.card (fiber_index_type s.σ.g) ≤ G^[i + 23] b := hG.up (fiber_index_type_card_bound hG hs.model.genus_2) (by omega)
  have hI : (⋃ k, bivariate_coeff_range (u.index_zero_index_type_constructors_3 A (s.basis k) %ₘ u.eqn_poly A)).encard ≤ (G^[i + 24] b : ℕ) :=
    hG.encard_iUnion_finite_bound hB fun k =>
      ν.encard_poly_bivariate_bound hG (ν.product_ball.valuation_bound_poly_mod_iterated hG (coefficient_data.model_bounded.size_bound_size_bound_group_3 hG hu hs A (s.basis k)) hE)
  have h₁ := ν.encard_poly_bivariate_bound hG hE
  have h₂ := hG.encard_union_iterate_bound h₁ (hG.encard_monotone_iterate_bound (ν.encard_poly_bivariate_bound hG hP.num) (by omega))
  have h₃ := hG.encard_union_iterate_bound h₂ (hG.encard_monotone_iterate_bound (ν.encard_poly_bivariate_bound hG hP.den) (by omega))
  have h₄ := hG.encard_union_iterate_bound h₃ (hG.encard_monotone_iterate_bound (ν.encard_poly_bivariate_bound hG hP.poly_ring_2) (by omega))
  have h₅ := hG.encard_union_iterate_bound h₄ (hG.encard_monotone_iterate_bound (ν.encard_poly_bivariate_bound hG hP.bivariate_poly) (by omega))
  have h₆ := hG.encard_union_iterate_bound h₅ (hG.encard_monotone_iterate_bound (ν.encard_poly_univariate_bound hG hP.poly) (by omega))
  have h₇ := hG.encard_union_iterate_bound h₆ (hG.encard_monotone_iterate_bound (ν.encard_poly_univariate_bound hG hP.inverse) (by omega))
  have h₈ := hG.encard_union_iterate_bound h₇ (hG.encard_monotone_iterate_bound (ν.encard_poly_univariate_bound hG hN) (by omega))
  have h₉ := hG.encard_union_iterate_bound (hG.encard_monotone_iterate_bound h₈ (by omega)) hI
  exact hG.encard_monotone_iterate_bound (hG.encard_insert_iterate_bound _ h₉) (by omega)

theorem cell_solution_data.model_bounded.encard_bound_transform_shift40 {t : cell_solution_data s φ R} (ht : t.model_bounded ν (G^[i] b))
    (hs : s.model_bounded (G^[i] b)) (c : cell_data s φ) (f : φ) : (t.curry_at_pair c f).encard ≤ (G^[i + 40] b : ℕ) := by
  have hd : Nat.card (Fin (fiber_dim_formula s.σ.g 4)) ≤ G^[i + 18] b :=
    hG.fin_card_le_iterated_growth (hG.up (fiber_dim_formula_iterate_upper_bound hG (i := i + 2) (hG.up hs.model.genus_2 (by omega))
      (hG.iterate_bound_1000 (by norm_num))) (by omega))
  have h₁ := hG.encard_union_iterate_bound (table_data.model_bounded.encard_bound_transform_shift40 hG ht.classes hs c.tocovering_data_linear_recurrence_and_polynomial_bounds t.base f)
    (hG.encard_range_finite_bound hd (t.θ f))
  have h₂ := hG.encard_union_iterate_bound h₁ (hG.encard_monotone_iterate_bound (hG.encard_range_finite_bound hd (t.M f)) (by omega))
  exact hG.encard_monotone_iterate_bound h₂ (by omega)

theorem full_data_linear_recurrence_and_polynomial_bounds.model_bounded.encard_bound_transform_shift40 {t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ R} (ht : t.model_bounded ν (G^[i] b))
    (hs : s.model_bounded (G^[i] b)) {c : extended_structure_with_pivot s ψ φ} (hc : c.model_bounded (G^[i] b)) (f : ψ ⊕ φ) :
    (t.curry_at_pair c f).encard ≤ (G^[i + 40] b : ℕ) := by
  rcases f with f | f
  · exact hG.encard_monotone_iterate_bound (pair_data_linear_recurrence_and_polynomial_bounds.model_bounded.encard_bound_transform_shift40 hG (ht.pair f) ht.base hs (c.first f) hc.power) (by omega)
  · have hr : Nat.card (Fin s.β.r) ≤ G^[i] b := hG.fin_card_le_iterated_growth hs.branch.values
    have hq : Nat.card (gowers_sphere_energy_bounds (Fin s.β.r)) ≤ G^[i + 18] b :=
      hG.up (graph_data_with_weight_condition.model_bounded.card_fin_bound_cardinality_degree_bounds_3 hG hs) (by omega)
    have h_r_le_r_prime : Nat.card (Fin s.β.r × Fin s.β.r) ≤ G^[i + 19] b := hG.up (hG.prod_card_le_iterated_growth hr hr) (by omega)
    have h₁ := hG.encard_union_iterate_bound (table_data.model_bounded.encard_bound_transform_shift40 hG ht.classes hs c.tocovering_data_linear_recurrence_and_polynomial_bounds t.base f)
      (hG.encard_image_finite_bound hq t.base.ratio_def (c.pivot_target_set f))
    have h₂ := hG.encard_union_iterate_bound h₁ (hG.encard_range_finite_bound h_r_le_r_prime fun nat_log_eval => t.part f nat_log_eval.1 nat_log_eval.2)
    have h₃ := hG.encard_union_iterate_bound h₂ (hG.encard_monotone_iterate_bound (hG.encard_range_finite_bound h_r_le_r_prime fun nat_log_eval => t.coeff_map_4 f nat_log_eval.1 nat_log_eval.2) (by omega))
    exact hG.encard_monotone_iterate_bound (hG.encard_insert_iterate_bound (t.small c f) h₃) (by omega)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
