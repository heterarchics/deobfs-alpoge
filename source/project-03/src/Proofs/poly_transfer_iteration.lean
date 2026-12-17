module
public import Proofs.iterate_size_bounds
public import Proofs.monic_weierstrass_division
public import Proofs.pushforward_composition

@[expose] public section

noncomputable section

open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

private theorem poly_property_power_mul {T : Type} [CommRing T] {n : ℕ} {q : T[X]} (h : coeff_one_and_degree_le n q) (e : ℕ) :
    coeff_one_and_degree_le (n * e) (q ^ e) := by
  refine ⟨?_, ?_⟩
  · rw [mul_comm, coeff_pow_of_natDegree_le h.2, h.1, one_pow]
  · exact natDegree_pow_le.trans ((Nat.mul_le_mul_left e h.2).trans_eq (mul_comm e n))

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : subadditive_monotone_functional R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ} {s : graph_data_with_weight_condition}
include hG

theorem kernel_vanishing_condition.transfer_relation_across_iterations (h : kernel_vanishing_condition ν (G^[i + 60] b) π ρ) (hs : s.model_bounded (G^[i] b)) {u : coefficient_data s R}
    (hu : u.model_bounded ν (G^[i] b)) {P : pair_data_linear_recurrence_and_polynomial_bounds R} (hP : P.model_bounded ν (G^[i] b)) {c c' : s.σ.Γ} {e : ℕ}
    (he : e ≤ G^[i] b) (H : (P.pair_data_map ρ).validity_conditions_ring_homomorphism_compatibility (u.pair_data_map ρ) c c' e) :
    (P.pair_data_map π).validity_conditions_ring_homomorphism_compatibility (u.pair_data_map π) c c' e := by
  have hpd : s.σ.degree_param_map_ring_hom_group ≤ G^[i + 3] b := hs.model.degree_param_bound hG
  have hE (d : s.σ.Γ) : ν.half_module.size (u.eqn_poly d) ≤ G^[i + 10] b := hu.size_bound_size_bound_group_2 hG hs d
  have hN (t : s.σ.poly_degree_bound_structure) : ν.half_module.size (u.num_poly c t) ≤ G^[i + 10] b := hu.size_bound_size_bound_group_3 hG hs c t
  have hnorm : ν.poly_height_instance.size P.def_pushforward_compose_group ≤ G^[i + 2] b := hP.size_bound_polynomial_element hG
  have hm : (u.eqn_poly c).Monic := hyperbolic_graph_data.poly_c_is_monic u.core c
  have q_exists {T : Type} [CommRing T] (f : R →+* T) :
      (u.pair_data_map f).eqn_poly = fun d => (u.eqn_poly d).map (mapRingHom f) :=
    funext (coefficient_data.map_compatible_with_ring_homomorphism_compatibility_2 u f)
  have h_log_le_transfer {T : Type} [CommRing T] (f : R →+* T) :
      (u.pair_data_map f).num_poly c = fun t => (u.num_poly c t).map (mapRingHom f) :=
    funext (coefficient_data.map_compatible_with_ring_homomorphism_compatibility_3 u f c)
  have hD {x : R[X][Y]} (hx : ν.half_module.size x ≤ G^[i + 40] b)
      (hd : (u.eqn_poly c).map (mapRingHom ρ) ∣ x.map (mapRingHom ρ)) :
      (u.eqn_poly c).map (mapRingHom π) ∣ x.map (mapRingHom π) :=
    (h.val_tendsto_inf hG (i := i + 50) (by omega)).approximation_divisibility_mv_monic hG (i := i + 40) hm (hG.up (hE c) (by omega)) hx hd
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j => ?_, ?_, ?_, ?_⟩
  ·
    have hx : ν.half_module.size (u.num_poly c (s.σ.s c' 1) * P.den - u.num_poly c (s.σ.s c' 0) * P.num) ≤
        G^[i + 12] b :=
      ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (ν.half_module.dual_scalar_mul_le hG (hN _) (hG.up hP.den (by omega)))
        (ν.half_module.dual_scalar_mul_le hG (hN _) (hG.up hP.num (by omega)))
    have h1 := H.fraction
    rw [q_exists, h_log_le_transfer] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map] using h1)
    rw [q_exists, h_log_le_transfer]
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map] using h2
  ·
    have h2 := (h.val_tendsto_inf hG (i := i + 3) (by omega)).divisibility_by_family hG hP.term_pdlmzf hP.poly
      (by simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map] using H.nonzero)
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map] using h2
  ·
    have homogeneous_poly_deriv_at_zero : ν.half_module.size (derivative (u.eqn_poly c)) ≤ G^[i + 14] b := ν.poly_height_instance.derivative_size_bound hG (hE c)
    have hx : ν.half_module.size (derivative (u.eqn_poly c) ^ s.σ.degree_param_map_ring_hom_group * P.poly_ring_2 - C P.n) ≤
        G^[i + 17] b :=
      ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (ν.half_module.dual_scalar_mul_le hG (ν.half_module.two_pow_q_le_C hG homogeneous_poly_deriv_at_zero (hG.up hpd (by omega)))
        (hG.up hP.poly_ring_2 (by omega))) (ν.poly_height_instance.constant_poly_size_bound hG (hG.up hP.poly (by omega)))
    have h1 := H.polar
    rw [q_exists] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, derivative_map] using h1)
    rw [q_exists]
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, derivative_map] using h2
  ·
    have hw : ν.half_module.size (ternary_op (u.eqn_poly c) P.den P.num) ≤ G^[i + 30] b :=
      ν.ternary_operation_size_bound hG (hE c) (hG.up hP.den (by omega)) (hG.up hP.num (by omega))
    have hp : ν.poly_height_instance.size (P.n * P.def_pushforward_compose_group ^ e) ≤ G^[i + 4] b :=
      ν.poly_height_instance.dual_scalar_mul_le hG (hG.up hP.poly (by omega)) (ν.poly_height_instance.two_pow_q_le_C hG hnorm (hG.up he (by omega)))
    have hx : ν.half_module.size (ternary_op (u.eqn_poly c) P.den P.num * P.bivariate_poly -
        C (P.n * P.def_pushforward_compose_group ^ e)) ≤ G^[i + 32] b :=
      ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (ν.half_module.dual_scalar_mul_le hG hw (hG.up hP.bivariate_poly (by omega)))
        (ν.poly_height_instance.constant_poly_size_bound hG (hG.up hp (by omega)))
    have h1 := H.wronskian
    rw [q_exists, pair_data_linear_recurrence_and_polynomial_bounds.pushforward_map_pushforward_compose_group] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, map_commute_linear_recurrence_and_polynomial_bounds_3] using h1)
    rw [q_exists, pair_data_linear_recurrence_and_polynomial_bounds.pushforward_map_pushforward_compose_group]
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, map_commute_linear_recurrence_and_polynomial_bounds_3] using h2
  ·
    have h2 := ((h.val_tendsto_inf hG (i := i + 3) (by omega)).poly_height_instance hG (i := i + 2)).degree_le_bounded_by_family hG (i := i) hP.eqn
      (by simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map] using H.coeff_one_degree_le_3)
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map] using h2
  ·
    have h2 := (h.val_tendsto_inf hG (i := i + 2) (by omega)).natDegree_bounded_by_family hG (i := i + 1) (ν.poly_height_instance.coeff_bound_via_house hG hP.eqn j)
      (by simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, coeff_map] using H.coeff_degree_bound j)
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, coeff_map] using h2
  ·
    have every_mv_polynomial_is_bounded : ν.half_module.size (s.σ.aux_poly u.eqn_poly (u.num_poly c) c') ≤ G^[i + 24] b :=
      (hs.model.mono (hG.lift_iterate_monotone (by omega) le_rfl)).size_bound_sigma_op_two hG hE hN c'
    have hx : ν.half_module.size (∑ j ∈ Finset.range (s.σ.degree_param_map_ring_hom_group + 1), C (P.χ.coeff j) *
        (u.num_poly c (s.σ.s c' 0) * s.σ.aux_poly u.eqn_poly (u.num_poly c) c') ^ j *
          u.num_poly c (s.σ.s c 0) ^ (s.σ.degree_param_map_ring_hom_group * (s.σ.degree_param_map_ring_hom_group - j))) ≤ G^[i + 29] b := by
      refine ν.half_module.norm_finset_sum_le_padic_norm_bounds_and_embeddings hG (hG.range_card_le_iterated_growth (hG.up (hG.iterate_succ_strict_growth hpd) (by omega))) fun j hj => ?_
      have hj' : j ≤ G^[i + 25] b := hG.up (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj) |>.trans hpd) (by omega)
      have hk : s.σ.degree_param_map_ring_hom_group * (s.σ.degree_param_map_ring_hom_group - j) ≤ G^[i + 10] b :=
        hG.up ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (hG.dual_scalar_mul_le hpd hpd)) (by omega)
      have hC : ν.half_module.size (C (P.χ.coeff j)) ≤ G^[i + 26] b :=
        hG.up (ν.poly_height_instance.constant_poly_size_bound hG (ν.poly_height_instance.coeff_bound_via_house hG hP.eqn j)) (by omega)
      have h_submodule_pow_le := ν.half_module.two_pow_q_le_C hG (ν.half_module.dual_scalar_mul_le hG (hG.up (hN (s.σ.s c' 0)) (by omega)) every_mv_polynomial_is_bounded) hj'
      have h_mmf_bound := ν.half_module.two_pow_q_le_C hG (hN (s.σ.s c 0)) hk
      exact ν.half_module.dual_scalar_mul_le hG (ν.half_module.dual_scalar_mul_le hG hC h_submodule_pow_le) (hG.up h_mmf_bound (by omega))
    have h1 := H.eqn
    rw [q_exists, h_log_le_transfer] at h1
    have h2 := hD (hG.up hx (by omega))
      (by simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, Polynomial.map_sum, hyperbolic_graph_data.map_ring_hom_map_ring_hom_group_3] using h1)
    rw [q_exists, h_log_le_transfer]
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map, Polynomial.map_sum, hyperbolic_graph_data.map_ring_hom_map_ring_hom_group_3] using h2
  ·
    have h1 := H.discriminant_of_polynomial
    rw [pair_data_linear_recurrence_and_polynomial_bounds.pushforward_map_pushforward_compose_group] at h1
    rw [pair_data_linear_recurrence_and_polynomial_bounds.pushforward_map_pushforward_compose_group]
    exact (h.val_tendsto_inf hG (i := i + 4) (by omega)).degree_le_bounded_by_family hG (i := i + 2) hnorm h1
  ·
    have h1 := H.bezout_identity_for_norm_derivative
    have hmn := H.discriminant_of_polynomial
    rw [pair_data_linear_recurrence_and_polynomial_bounds.pushforward_map_pushforward_compose_group] at h1 hmn
    have hn : s.σ.degree_param_map_ring_hom_group * s.σ.degree_param_map_ring_hom_group * e ≤ G^[i + 5] b :=
      hG.dual_scalar_mul_le (hG.dual_scalar_mul_le hpd hpd) (hG.up he (by omega))
    have hq : ν.poly_height_instance.size (P.def_pushforward_compose_group ^ e) ≤ G^[i + 5] b :=
      hG.up (ν.poly_height_instance.two_pow_q_le_C hG hnorm (hG.up he (by omega))) (by omega)
    have hr : ν.poly_height_instance.size (1 - P.a * P.n) ≤ G^[i + 5] b :=
      hG.up (ν.poly_height_instance.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (ν.poly_height_instance.lam_ge_1 hG) (ν.poly_height_instance.dual_scalar_mul_le hG hP.inverse hP.poly)) (by omega)
    have h2 := (h.val_tendsto_inf hG (i := i + 19) (by omega)).approximation_divisibility_monic_degree hG (i := i + 5)
      (by rw [Polynomial.map_pow]; exact poly_property_power_mul hmn e) hn hq hr
      (by simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map] using h1)
    rw [pair_data_linear_recurrence_and_polynomial_bounds.pushforward_map_pushforward_compose_group]
    simpa [pair_data_linear_recurrence_and_polynomial_bounds.pair_data_map] using h2

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
