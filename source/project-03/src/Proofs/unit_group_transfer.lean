module
public import Proofs.divisibility_transfer_eval
public import Proofs.ring_hom_preservation
public import Proofs.iterate_size_bounds
public import Proofs.weight_ring_hom_compat
import all Proofs.weight_ring_hom_compat

@[expose] public section

noncomputable section

open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : subadditive_monotone_functional R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {s : graph_data_with_weight_condition}
include hG

private theorem kernel_vanishing_condition.stdBasis_2 (h : kernel_vanishing_condition ν (G^[i + 2] b) π ρ) {u v : R} (hu : ν.size u ≤ G^[i] b)
    (boolean_component_weight : ν.size v ≤ G^[i] b) (H : ρ u * ρ v = 1) : π u * π v = 1 := by
  have hk := h.eq hG (i := i + 1) (ν.dual_scalar_mul_le hG hu boolean_component_weight) (ν.lam_ge_1 hG) (by rw [map_mul, map_one]; exact H)
  rwa [map_mul, map_one] at hk

theorem kernel_vanishing_condition.unit_group_transfer (h : kernel_vanishing_condition ν (G^[i + 60] b) π ρ) (hs : s.model_bounded (G^[i] b)) {t : coefficient_data s R}
    (ht : t.model_bounded ν (G^[i] b)) (H : (t.pair_data_map ρ).validity_conditions_ring_homomorphism_compatibility) : (t.pair_data_map π).validity_conditions_ring_homomorphism_compatibility := by
  have hp := hs.model.degree_param_bound hG
  have hp2 : s.σ.degree_param_map_ring_hom_group ^ 2 ≤ G^[i + 4] b := by
    rw [pow_two]
    exact hG.dual_scalar_mul_le hp hp
  refine ⟨h.combined_construction hG hs.model ht.core H.core,
    (h.val_tendsto_inf hG (i := i + 40) (by omega)).root_continuation_separable hG hs.model hs.branch ht.core ht.branch H.branch, fun k => ?_,
    (h.val_tendsto_inf hG (by omega)).stdBasis_2 hG ht.U ht.h_coefficient_2 H.h_inv, (h.val_tendsto_inf hG (by omega)).stdBasis_2 hG ht.q ht.computable_inv_computable_function_closure_2 H.q_mul_inv_eq_one,
    fun η => (h.val_tendsto_inf hG (i := i + 3) (by omega)).divisibility_by_family hG (ht.poly_coeff_map η) (ht.denom η) (H.nonzero η),
    fun η => ?_⟩
  · have hd : k.1 * s.σ.degree_param_map_ring_hom_group ^ 2 ≤ G^[i + 6] b :=
      hG.dual_scalar_mul_le (hG.up (exp_decay_monotone_bound hG hs.model.genus_2 k) (by omega)) (hG.up hp2 (by omega))
    exact (h.val_tendsto_inf hG (i := i + 6 + 30) (by omega)).conjugate_pairwise_independent hG (hs.model.mono (hG.lift_iterate_monotone (by omega) le_rfl))
      (fun l => hG.up (ht.core l) (by omega)) hd (fun a q => hG.up (ht.left k a q) (by omega)) (H.independent k)
  · have hm := hyperbolic_graph_data.poly_c_is_monic t.core (s.vertex_projection η)
    have hP : ν.half_module.size (t.eqn_poly (s.vertex_projection η)) ≤ G^[i + 19] b := hG.up (ht.size_bound_size_bound_group_2 hG hs _) (by omega)
    have hE : ν.half_module.size (t.coefficient_def η * (derivative (t.eqn_poly (s.vertex_projection η)) ^ s.σ.degree_param_map_ring_hom_group *
        C (derivative (t.branch_polynomial_map η))) - C (C (t.aux_diameter_fn η)) * t.auxiliary_polynomial_pair η * C ((t.denom η).comp (t.derivative_poly η))) ≤
        G^[i + 19] b := by
      have hD := ν.poly_height_instance.derivative_size_bound hG (ht.size_bound_size_bound_group_2 hG hs (s.vertex_projection η))
      have hL := ν.poly_height_instance.constant_poly_size_bound hG (ν.derivative_size_bound hG (ht.size_bound_iterate_i_plus_5 hG hs η))
      have hK := ν.poly_height_instance.constant_poly_size_bound hG (ν.comp_size_bound hG (hG.up (ht.denom η) (by omega)) (ht.size_bound_shifted_element hG hs η))
      have hR := ν.poly_height_instance.constant_poly_size_bound hG (ν.constant_poly_size_bound hG (ht.size_bound_eta_iterate_i_plus_one hG η))
      refine ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (hG.up (ν.half_module.dual_scalar_mul_le hG (hG.up (ht.coefficient_def η) (by omega))
        (ν.half_module.dual_scalar_mul_le hG (ν.half_module.two_pow_q_le_C hG hD (hG.up hp (by omega))) (hG.up hL (by omega)))) (by omega))
        (ν.half_module.dual_scalar_mul_le hG (ν.half_module.dual_scalar_mul_le hG (hG.up hR (by omega)) (ht.size_bound_iterate_i_plus_16 hG hs η)) (hG.up hK (by omega)))
    have hc := H.coefficient_def η
    rw [← coefficient_data.map_wiedemann_expression, coefficient_data.map_compatible_with_ring_homomorphism_compatibility_2] at hc
    have hd := (h.val_tendsto_inf hG (i := i + 19 + 10) (by omega)).approximation_divisibility_mv_monic hG hm hP hE hc
    rwa [coefficient_data.map_wiedemann_expression, ← coefficient_data.map_compatible_with_ring_homomorphism_compatibility_2] at hd

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
