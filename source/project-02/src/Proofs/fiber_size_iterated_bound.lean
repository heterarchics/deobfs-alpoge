module
public import Proofs.iterated_size_bounds
public import Proofs.polynomial_size_bounds_2
public import Proofs.trivial_size_measure
public import Proofs.cone_polynomial_bound

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (basis_count_formula s.σ.g d) → X.K} {C : global_covering_structure la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (h : C.bounded_approximation_structure J b)
  {A B : s.σ.Γ} {P : pair_data_linear_recurrence_and_polynomial_bounds X.F} (hP : C.structure_main_properties A B P)
include hG hs h

theorem bounded_approximation_structure.size_bound_for_remainder_modulo {f : fiber_index_type s.σ.g → X.K} {t : coefficient_data s X.F} (ht : C.ring_aut_extension_structure f t)
    (hf : ∀ a, X.membership_with_approximation J e (la s.σ.base_point_of_sigma) a.1.1 b (f a)) (A : s.σ.Γ) (a : fiber_index_type s.σ.g) :
    (make_size_from_height_scaled X.F J).half_module.size (t.index_zero_index_type_constructors_3 A (s.basis a) %ₘ t.eqn_poly A) ≤ iterated_99_composition^[4] G b := by
  rw [ht.eqn_poly A]
  set N := t.index_zero_index_type_constructors_3 A (s.basis a)
  have hu : aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) N = (C.build_frame (.inl A)).triv a.1.1 (f a) := by
    have h1 := ht.index_zero_index_type_constructors_3 A a
    obtain ⟨-, hinv⟩ := C.frame_valuation_at_x (.inl A)
    change _ = f a * (C.jensen_bihomomorphism A ^ s.σ.degree_param_map_ring_hom_group * dual_derivation X.F (C.eval_at_gamma A) X.x) ^ a.1.1
    change dual_derivation X.F (C.eval_at_gamma A) X.x * dual_derivation X.F X.x (C.eval_at_gamma A) = 1 at hinv
    calc aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) N
        = aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) N *
            (dual_derivation X.F (C.eval_at_gamma A) X.x * dual_derivation X.F X.x (C.eval_at_gamma A)) ^ a.1.1 := by
          rw [hinv, one_pow, mul_one]
      _ = (aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) N * dual_derivation X.F X.x (C.eval_at_gamma A) ^ a.1.1) *
            dual_derivation X.F (C.eval_at_gamma A) X.x ^ a.1.1 := by ring
      _ = f a * C.jensen_bihomomorphism A ^ (a.1.1 * s.σ.degree_param_map_ring_hom_group) * dual_derivation X.F (C.eval_at_gamma A) X.x ^ a.1.1 := by rw [h1]
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm s.σ.degree_param_map_ring_hom_group]; ring
  have hk : a.1.1 ≤ G^[5] b := leading_exponent_weight_max hG (i := 0) hs.model.genus_2 a.1
  have w_lower_bound : b ≤ G^[5] b := hG.le_iterate_self 5 b
  have posDef_trivial_identity := bounded_approximation_structure.triv hG (hs.mono w_lower_bound) (h.mono w_lower_bound) A (.inl A) hk ((hf a).mono w_lower_bound)
  have hH := hG.iterate_pair_distinct 3
  have h5 : G^[5] b ≤ iterated_99_composition^[3] G b := hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) (hG.bounded_iterate_implies_one_step (n := 5) (by norm_num) le_rfl) (by norm_num)
  have hmono : iterated_99_composition^[3] G (G^[5] b) ≤ (iterated_99_composition^[3] G)^[2] b := by
    exact hH.1 h5
  have h_j_bound_5 : C.bounded_approximation_predicate J A ((iterated_99_composition^[3] G)^[2] b) (aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) N) := by
    rw [hu]
    exact posDef_trivial_identity.mono hmono
  have h_main_bound_4 := bounded_approximation_structure.size_bound_single_iteration hG (h.mono (hH.le_iterate_self 2 b)) (C.mod_G_satisfies A N) h_j_bound_5
  exact hG.bounded_composite_iterate_bound (n := 3) (by norm_num) (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 1) (by norm_num) h_main_bound_4)

include hP

theorem bounded_approximation_structure.size_bound_fiber_power : (make_size_from_height_scaled X.F J).half_module.size P.bivariate_poly ≤ iterated_99_composition^[5] G b := by
  have hH := hG.iterate_pair_distinct 4
  have hn : (make_size_from_height_scaled X.F J).product_ball.size P.n ≤ (iterated_99_composition^[4] G)^[1] b :=
    hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) (bounded_approximation_structure.n_size_bound hG hs h hP) (by norm_num)
  have hpn : (make_size_from_height_scaled X.F J).product_ball.size (P.def_pushforward_compose_group ^ s.four_sigma_squared) ≤ (iterated_99_composition^[4] G)^[1] b :=
    bounded_approximation_structure.power_size_bound_perturbed_var_map_bounds hG hs h hP
  have hden : (make_size_from_height_scaled X.F J).half_module.size P.den ≤ (iterated_99_composition^[4] G)^[1] b :=
    hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 2) (bounded_approximation_structure.denominator_size_bound hG h hP) (by norm_num)
  have hnum : (make_size_from_height_scaled X.F J).half_module.size P.num ≤ (iterated_99_composition^[4] G)^[1] b :=
    hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 2) (bounded_approximation_structure.numerator_size_bound hG h hP) (by norm_num)
  have hE : (make_size_from_height_scaled X.F J).half_module.size (C.G A) ≤ (iterated_99_composition^[4] G)^[1] b := hG.base_bound_implies_iterate_bound 4 (h.eqn_poly A)
  have hW := (make_size_from_height_scaled X.F J).ternary_operation_size_bound hH hE hden hnum
  have hp := (make_size_from_height_scaled X.F J).product_ball.entropy_subadditive hH hn hpn
  have hx : approximable_by_bounded_polys X.F J (C.eval_at_gamma A) (C.eval2_at_gamma A) ((iterated_99_composition^[4] G)^[1 + 1] b) (C.eval_at_gamma A) :=
    approximable_by_bounded_polys.left hH
  have ha := approximable_by_bounded_polys.aeval hH hx hp
  have hw : approximable_by_bounded_polys X.F J (C.eval_at_gamma A) (C.eval2_at_gamma A) ((iterated_99_composition^[4] G)^[1 + 20] b)
      (aevalAeval (C.eval_at_gamma A) (C.eval2_at_gamma A) (ternary_op (C.G A) P.den P.num)) :=
    approximable_by_bounded_polys.eval hW
  have hd := approximable_by_bounded_polys.property_closed_under_division hH (approximable_by_bounded_polys.up hH ha (by norm_num : 1 + 1 + 5 ≤ 1 + 20)) hw
  have h_main_bound_4 := bounded_approximation_structure.size_bound_single_iteration hG (h.mono (hH.le_iterate_self _ b)) hP.wronskian hd
  exact hG.bounded_composite_iterate_bound (n := 1 + 20 + 1 + 1) (by norm_num) (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 1) (by norm_num) h_main_bound_4)

theorem bounded_approximation_structure.size_bound_monic_fiber (hm : (C.abbrev_scaled_polynomial A B).Monic) : (make_size_from_height_scaled X.F J).product_ball.size P.a ≤ iterated_99_composition^[5] G b := by
  have hH := hG.iterate_pair_distinct 4
  have h_nat_degree_bound_3 : (P.def_pushforward_compose_group ^ s.four_sigma_squared).Monic := by
    rw [hP.cone_projection_eq]
    exact hm.pow _
  have hn : (make_size_from_height_scaled X.F J).product_ball.size P.n ≤ (iterated_99_composition^[4] G)^[1] b :=
    hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) (bounded_approximation_structure.n_size_bound hG hs h hP) (by norm_num)
  have hpn : (make_size_from_height_scaled X.F J).product_ball.size (P.def_pushforward_compose_group ^ s.four_sigma_squared) ≤ (iterated_99_composition^[4] G)^[1] b :=
    bounded_approximation_structure.power_size_bound_perturbed_var_map_bounds hG hs h hP
  exact hG.bounded_composite_iterate_bound (n := 1 + 16) (by norm_num) (size_bound_of_modular_inverse hH h_nat_degree_bound_3 hP.degree_lt hP.bezout_identity_polynomial hpn hn)

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
