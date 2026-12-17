module
public import Proofs.polynomial_size_bounds_2
public import Proofs.monic_weierstrass_division
public import Proofs.polynomial_degree_bounds

@[expose] public section

noncomputable section

open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : subadditive_monotone_functional R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {σ : hyperbolic_graph_data}

private theorem polynomial_mod_commutes_with_ring_hom {S : Type} [CommRing S] (f : R →+* S) (x : σ.constraint_type_map_ring_hom_group → R) (t : σ.poly_degree_bound_structure) :
    hyperbolic_graph_data.num_poly_base (fun l => f (x l)) t %ₘ hyperbolic_graph_data.eqn_poly_base (fun l => f (x l)) =
      (hyperbolic_graph_data.num_poly_base x t %ₘ hyperbolic_graph_data.eqn_poly_base x).map (mapRingHom f) := by
  simp only [hyperbolic_graph_data.num_poly_base, hyperbolic_graph_data.eqn_poly_base]
  rw [hyperbolic_graph_data.poly_cs_map_ring_hom, hyperbolic_graph_data.poly_c_map_ring_hom, map_modByMonic _ (hyperbolic_graph_data.poly_c_is_monic x _)]

include hG

theorem kernel_vanishing_condition.conjugate_pairwise_independent (h : kernel_vanishing_condition ν (G^[i + 30] b) π ρ) (hσ : σ.model_bounded (G^[i] b)) {x : σ.constraint_type_map_ring_hom_group → R}
    (hx : ∀ l, ν.size (x l) ≤ G^[i] b) {α : Type} [DecidableEq α] {d : ℕ} (hd : d ≤ G^[i] b) {e : α → σ.poly_degree_bound_structure}
    {L : α → bounded_degree_index d → R} (hL : ∀ a q, ν.size (L a q) ≤ G^[i] b)
    (H : hyperbolic_graph_data.modular_pairing_condition (fun l => ρ (x l)) e fun a q => ρ (L a q)) :
    hyperbolic_graph_data.modular_pairing_condition (fun l => π (x l)) e fun a q => π (L a q) := by
  have boolean_component_weight : ∀ a, ν.half_module.size (hyperbolic_graph_data.num_poly_base x (e a) %ₘ hyperbolic_graph_data.eqn_poly_base x) ≤ G^[i + 18] b := fun a =>
    ν.poly_height_instance.valuation_bound_poly_mod_iterated hG (hσ.size_bound_size_bound_group_3 hG hx _ _) (hσ.size_bound_size_bound_group_2 hG hx _)
  have H' := (h.val_tendsto_inf hG (i := i + 18 + 6) (by omega)).approximation_parametrized_family hG (hG.up hd (by omega))
    (fun a q => hG.up (hL a q) (by omega)) boolean_component_weight (by simpa only [hyperbolic_graph_data.modular_pairing_condition, polynomial_mod_commutes_with_ring_hom] using H)
  simpa only [hyperbolic_graph_data.modular_pairing_condition, polynomial_mod_commutes_with_ring_hom] using H'

theorem kernel_vanishing_condition.root_continuation_separable (h : kernel_vanishing_condition ν (G^[i + 40] b) π ρ) (hσ : σ.model_bounded (G^[i] b)) {β : tower_data_linear_recurrence_and_polynomial_bounds σ}
    (hβ : β.model_bounded (G^[i] b)) {x : σ.constraint_type_map_ring_hom_group → R} (hx : ∀ l, ν.size (x l) ≤ G^[i] b) {y : β.tower_index → R}
    (hy : ∀ l, ν.size (y l) ≤ G^[i] b) (H : tower_data_linear_recurrence_and_polynomial_bounds.tower_solution (fun l => ρ (y l)) fun l => ρ (x l)) :
    tower_data_linear_recurrence_and_polynomial_bounds.tower_solution (fun l => π (y l)) fun l => π (x l) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := H
  have hm := hyperbolic_graph_data.poly_c_is_monic x σ.base_point_of_sigma
  have hP : ν.half_module.size (hyperbolic_graph_data.eqn_poly_base x) ≤ G^[i + 10] b := hσ.size_bound_size_bound_group_2 hG hx _
  have hN : ∀ t, ν.half_module.size (hyperbolic_graph_data.num_poly_base x t) ≤ G^[i + 10] b := hσ.size_bound_size_bound_group_3 hG hx _
  have hp := hβ.size_bound_linear_map hG hy
  have hF : ∀ k, ν.half_module.size (C (tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi y - C (tower_data_linear_recurrence_and_polynomial_bounds.tower_value_map y k))) ≤ G^[i + 6] b :=
    fun k => ν.poly_height_instance.constant_poly_size_bound hG (ν.poly_height_instance.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG hp (ν.constant_poly_size_bound hG (hG.up (hy _) (by omega))))
  have hr : (Finset.univ : Finset (Fin β.r)).card ≤ G^[i + 6] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up hβ.values (by omega)
  have hde : β.d ≤ G^[i + 3] b := hG.up hβ.degree (by omega)
  have hpd : σ.degree_param_map_ring_hom_group * β.d ≤ G^[i + 4] b := hG.dual_scalar_mul_le (hσ.degree_param_bound hG) hde
  refine ⟨⟨?_, fun k e => ?_, fun k => ?_⟩, fun k l exists_compatible_beta => ?_⟩
  · have hE : ν.half_module.size ((∏ k, C (tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi y - C (tower_data_linear_recurrence_and_polynomial_bounds.tower_value_map y k))) *
        hyperbolic_graph_data.num_poly_base x (σ.s σ.base_point_of_sigma 0) ^ β.m - hyperbolic_graph_data.num_poly_base x β.eta *
        (C (derivative (tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi y)) * derivative (hyperbolic_graph_data.eqn_poly_base x) ^ σ.degree_param_map_ring_hom_group)) ≤
        G^[i + 18] b := by
      refine ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (hG.up (ν.half_module.dual_scalar_mul_le hG (hG.up (ν.half_module.valuation_prod_le_prod hG hr fun k _ => hF k) (by omega))
        (ν.half_module.two_pow_q_le_C hG (hN _) (hG.up hβ.eta (by omega)))) (by omega)) (ν.half_module.dual_scalar_mul_le hG
        (hG.up (hN _) (by omega)) (ν.half_module.dual_scalar_mul_le hG (hG.up (ν.poly_height_instance.constant_poly_size_bound hG (ν.derivative_size_bound hG hp)) (by omega))
        (ν.half_module.two_pow_q_le_C hG (ν.poly_height_instance.derivative_size_bound hG hP) (hG.up (hσ.degree_param_bound hG) (by omega)))))
    have hd := (h.val_tendsto_inf hG (i := i + 18 + 10) (by omega)).approximation_divisibility_mv_monic hG hm (hG.up hP (by omega)) hE
      (by simpa only [hyperbolic_graph_data.eqn_poly_base, hyperbolic_graph_data.num_poly_base, hyperbolic_graph_data.poly_c_map_ring_hom, hyperbolic_graph_data.poly_cs_map_ring_hom,
        tower_data_linear_recurrence_and_polynomial_bounds.map_tree_polynomial_construction_2, tower_data_linear_recurrence_and_polynomial_bounds.tower_value_map, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h1)
    simpa only [hyperbolic_graph_data.eqn_poly_base, hyperbolic_graph_data.num_poly_base, hyperbolic_graph_data.poly_c_map_ring_hom, hyperbolic_graph_data.poly_cs_map_ring_hom,
        tower_data_linear_recurrence_and_polynomial_bounds.map_tree_polynomial_construction_2, tower_data_linear_recurrence_and_polynomial_bounds.tower_value_map, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have he : e.val + 1 ≤ G^[i + 4] b := by have := e.isLt; omega
    have hE : ν.half_module.size (C (tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi y - C (tower_data_linear_recurrence_and_polynomial_bounds.tower_value_map y k)) *
        hyperbolic_graph_data.num_poly_base x (β.bot k e) - hyperbolic_graph_data.num_poly_base x (β.top k e) * hyperbolic_graph_data.num_poly_base x β.eta ^ (e.val + 1)) ≤
        G^[i + 13] b := by
      refine ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (hG.up (ν.half_module.dual_scalar_mul_le hG (hG.up (hF k) (by omega)) (hN _)) (by omega))
        (ν.half_module.dual_scalar_mul_le hG (hG.up (hN _) (by omega)) (ν.half_module.two_pow_q_le_C hG (hN _) (hG.up he (by omega))))
    have hd := (h.val_tendsto_inf hG (i := i + 13 + 10) (by omega)).approximation_divisibility_mv_monic hG hm (hG.up hP (by omega)) hE
      (by simpa only [hyperbolic_graph_data.eqn_poly_base, hyperbolic_graph_data.num_poly_base, hyperbolic_graph_data.poly_c_map_ring_hom, hyperbolic_graph_data.poly_cs_map_ring_hom,
        tower_data_linear_recurrence_and_polynomial_bounds.map_tree_polynomial_construction_2, tower_data_linear_recurrence_and_polynomial_bounds.tower_value_map,    Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h2 k e)
    simpa only [hyperbolic_graph_data.eqn_poly_base, hyperbolic_graph_data.num_poly_base, hyperbolic_graph_data.poly_c_map_ring_hom, hyperbolic_graph_data.poly_cs_map_ring_hom,
        tower_data_linear_recurrence_and_polynomial_bounds.map_tree_polynomial_construction_2, tower_data_linear_recurrence_and_polynomial_bounds.tower_value_map,    Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have hc : (Finset.univ : Finset (Fin (σ.degree_param_map_ring_hom_group * β.d))).card ≤ G^[i + 12] b := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hG.up hpd (by omega)
    have hE : ν.half_module.size (hyperbolic_graph_data.num_poly_base x (σ.s σ.base_point_of_sigma 0) ^ β.M -
        (C (tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi y - C (tower_data_linear_recurrence_and_polynomial_bounds.tower_value_map y k)) * hyperbolic_graph_data.num_poly_base x (β.poly_degree_bound_3 k) +
          ∑ e, hyperbolic_graph_data.num_poly_base x (β.poly_degree_bound_2 k e) * (hyperbolic_graph_data.num_poly_base x (β.top k e) * hyperbolic_graph_data.num_poly_base x (β.bot k e)))) ≤
        G^[i + 15] b := by
      refine ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (hG.up (ν.half_module.two_pow_q_le_C hG (hN _) (hG.up hβ.bezout_identity_for_norm_derivative (by omega))) (by omega))
        (ν.half_module.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG (hG.up (ν.half_module.dual_scalar_mul_le hG (hG.up (hF k) (by omega)) (hN _)) (by omega))
        (ν.half_module.norm_finset_sum_le_padic_norm_bounds_and_embeddings hG hc fun e _ => ν.half_module.dual_scalar_mul_le hG (hG.up (hN _) (by omega))
          (ν.half_module.dual_scalar_mul_le hG (hN _) (hN _))))
    have hd := (h.val_tendsto_inf hG (i := i + 15 + 10) (by omega)).approximation_divisibility_mv_monic hG hm (hG.up hP (by omega)) hE
      (by simpa only [hyperbolic_graph_data.eqn_poly_base, hyperbolic_graph_data.num_poly_base, hyperbolic_graph_data.poly_c_map_ring_hom, hyperbolic_graph_data.poly_cs_map_ring_hom,
        tower_data_linear_recurrence_and_polynomial_bounds.map_tree_polynomial_construction_2, tower_data_linear_recurrence_and_polynomial_bounds.tower_value_map, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h3 k)
    simpa only [hyperbolic_graph_data.eqn_poly_base, hyperbolic_graph_data.num_poly_base, hyperbolic_graph_data.poly_c_map_ring_hom, hyperbolic_graph_data.poly_cs_map_ring_hom,
        tower_data_linear_recurrence_and_polynomial_bounds.map_tree_polynomial_construction_2, tower_data_linear_recurrence_and_polynomial_bounds.tower_value_map, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have hz : ν.size ((y (.value k) - y (.value l)) * y (.inverse k l)) ≤ G^[i + 2] b :=
      ν.dual_scalar_mul_le hG (ν.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (hy _) (hy _)) (hG.up (hy _) (by omega))
    have hk := (h.val_tendsto_inf hG (i := i + 2 + 1) (by omega)).eq hG hz (ν.lam_ge_1 hG)
      (by rw [map_mul, map_sub, map_one]; exact h4 k l exists_compatible_beta)
    rw [map_mul, map_sub, map_one] at hk
    exact hk

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
