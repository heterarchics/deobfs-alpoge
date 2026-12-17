module
public import Proofs.bounded_model_cocycle
public import Proofs.poly_div_mod_expansion

@[expose] public section

noncomputable section

open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R : Type} [CommRing R] {ν : subadditive_monotone_functional R} {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {σ : hyperbolic_graph_data}
include hG

namespace hyperbolic_graph_data.model_bounded

section Point
variable (h : σ.model_bounded (G^[i] b)) {x : σ.constraint_type_map_ring_hom_group → R} (hx : ∀ l, ν.size (x l) ≤ G^[i] b)
include h hx

theorem size_bound_size_bound_group_2 (c : σ.Γ) : ν.half_module.size (hyperbolic_graph_data.eqn_poly x c) ≤ G^[i + 10] b :=
  hG.up (ν.product_over_coefficients_size_bound hG (h.degree_param_bound hG) fun _ => hG.up (hx _) (by omega)) (by omega)

theorem size_bound_size_bound_group_3 (c : σ.Γ) (t : σ.poly_degree_bound_structure) : ν.half_module.size (hyperbolic_graph_data.num_poly x c t) ≤ G^[i + 10] b :=
  hG.up (ν.sum_over_coefficients_size_bound hG (h.wt_times_sigma_sq_bound hG t) fun _ => hG.up (hx _) (by omega)) (by omega)

theorem size_bound_size_bound_group_4 (c : σ.Γ) : ν.half_module.size (hyperbolic_graph_data.unit_poly_map_ring_hom_group x c) ≤ G^[i + 10] b :=
  hG.up (ν.sum_over_coefficients_size_bound hG (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings (h.degree_param_bound hG) (hG.iterate_bound_1000 (i := i + 1) (by norm_num)))
    fun _ => hG.up (hx _) (by omega)) (by omega)

theorem size_bound_size_bound_group_5 (k : Fin 2) (j : Fin 3) (k' : Fin 2) :
    ν.half_module.size (hyperbolic_graph_data.cover_poly_from_constraint x k j k') ≤ G^[i + 10] b :=
  hG.up (ν.sum_over_coefficients_size_bound hG (hG.iterate_succ_strict_growth (hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i + 1) (by norm_num)) (h.degree_param_bound hG)))
    fun _ => hG.up (hx _) (by omega)) (by omega)

end Point

end hyperbolic_graph_data.model_bounded

theorem hyperbolic_graph_data.size_bound_sigma_op_one {N : σ.poly_degree_bound_structure → R[X][Y]} (hN : ∀ t, ν.half_module.size (N t) ≤ G^[i] b) (c : σ.Γ) {d : ℕ}
    (hd : d ≤ G^[i] b) {q : R[X][Y]} (hq : ν.half_module.size q ≤ G^[i] b) :
    ν.half_module.size (σ.transition_poly N c d q) ≤ G^[i + 8] b :=
  ν.polynomial_operation_size_bound hG hd hq (hN _) (hN _) (hN _)

theorem hyperbolic_graph_data.model_bounded.size_bound_sigma_op_two (h : σ.model_bounded (G^[i] b)) {E : σ.Γ → R[X][Y]} {N : σ.poly_degree_bound_structure → R[X][Y]}
    (hE : ∀ c, ν.half_module.size (E c) ≤ G^[i] b) (hN : ∀ t, ν.half_module.size (N t) ≤ G^[i] b) (c : σ.Γ) :
    ν.half_module.size (σ.aux_poly E N c) ≤ G^[i + 14] b :=
  hG.up (hyperbolic_graph_data.size_bound_sigma_op_one (i := i + 4) hG (fun t => hG.up (hN t) (by omega)) c
    (hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings (hG.up (h.degree_param_bound hG) (by omega))) (ν.poly_height_instance.derivative_size_bound hG (hE c))) (by omega)

theorem hyperbolic_graph_data.size_bound_sigma_op_three {E : σ.Γ → R[X][Y]} {N : σ.poly_degree_bound_structure → R[X][Y]}
    (hE : ∀ c, ν.half_module.size (E c) ≤ G^[i] b) (hN : ∀ t, ν.half_module.size (N t) ≤ G^[i] b) (c : σ.Γ) :
    ν.half_module.size (σ.cover_poly E N c) ≤ G^[i + 20] b :=
  ν.ternary_operation_size_bound hG (hE _) (hN _) (hN _)

theorem tower_data_linear_recurrence_and_polynomial_bounds.model_bounded.size_bound_linear_map {β : tower_data_linear_recurrence_and_polynomial_bounds σ} (h : β.model_bounded (G^[i] b)) {y : β.tower_index → R}
    (hy : ∀ l, ν.size (y l) ≤ G^[i] b) : ν.poly_height_instance.size (tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi y) ≤ G^[i + 5] b := by
  unfold tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi
  have hd : (Finset.univ : Finset (Fin β.d)).card ≤ G^[i + 1] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up h.degree (by omega)
  have hs := ν.poly_height_instance.norm_finset_sum_le_padic_norm_bounds_and_embeddings hG hd fun j _ =>
    ν.monomial_size_bound_monomial_size_bound_group_3 hG (hG.up (i := i) (j.isLt.le.trans h.degree) le_rfl) (hy (.coeff j))
  have hp := ν.poly_height_instance.two_pow_q_le_C hG (ν.indeterminate_size_bound hG (i := i)) (hG.up h.degree (by omega))
  exact hG.up (ν.poly_height_instance.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG hp (hG.up hs (by omega))) (by omega)

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
