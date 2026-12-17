module
public import Proofs.iterate_approximation_relation
public import Proofs.line_bundle_size_bounds
public import Proofs.monotone_bound_tower_ext
public import Proofs.approximation_step_up
public import Proofs.monotone_existence_bounds
public import Proofs.bounded_model_cocycle
import all Proofs.monotone_existence_bounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open bounded_height_framework.V.algebraic_independence_bounding
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace global_covering_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (quadratic_in_m_t s.σ.g d) → X.K} {C : global_covering_structure la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : good_function_structure_probabilistic_independence_bounds G) (hs : s.model_bounded b) (h : C.bounded_approximation_structure J b)
include hG hs h

theorem bounded_approximation_structure.existence_lattice_point_bound (hT : combined_properties_bundle_structure) (hd : d ≤ b) (he : X.bounded_generation_structure J e) (left_kernel_of_one_minus_eps : X.size ≤ J)
    (k : valuation_subring_structure s.σ.g) :
    ∃ (f : Fin (fiber_dim_formula s.σ.g k.1) → X.K) (lam : Fin (fiber_dim_formula s.σ.g k.1) → ℝ),
      reduced_basis_structure (X.core_K_indexed k.1) ((C.build_covering_data hT).closure_system_sublattice (X.core_K_indexed k.1) k.1) ((C.build_covering_data hT).norm s.local_height_error_bound k.1)
        ((iterated_99_composition^[5] G b : ℕ) * ((discr X.F).natAbs : ℝ) ^ iterated_99_composition^[5] G b) f lam ∧
      ∀ a, X.membership_with_approximation J e (la s.σ.base_point_of_sigma) k.1 (iterated_99_composition^[5] G b) (f a) ∧ 0 < lam a ∧
        |Real.log (lam a)| ≤ (iterated_99_composition^[5] G b : ℕ) * J := by
  classical
  have hg : 2 ≤ s.σ.g := s.σ.two_le
  have hk := Finset.mem_Icc.1 k.2
  set H := iterated_99_composition^[4] G with h_height_def_2
  have hH : good_function_structure_probabilistic_independence_bounds H := hG.iterate_f_omega_is_fast_growing 4
  have bound_monotone_exponent : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ H^[n] b → x ≤ iterated_99_composition^[5] G b := fun n hn hx =>
    hG.bounded_composite_iterate_bound (k := 4) hn hx
  have hGH : ∀ {x : ℕ} (n : ℕ), n ≤ 10 ^ 9 → x ≤ G^[n] b → x ≤ H b := fun n hn hx =>
    hG.iterate_bound_monotone_fast_growing_iterate_bounds_3 (k := 1) (hG.bounded_iterate_implies_one_step hn hx) (by norm_num)
  have h_height_def_3 : ∀ {i j : ℕ}, i ≤ j → H^[i] b ≤ H^[j] b := fun hij => hH.lift_iterate_monotone hij le_rfl
  have one_le_h : ∀ {j : ℕ}, 1 ≤ j → H b ≤ H^[j] b := fun hj => hH.lift_iterate_monotone (i := 1) hj le_rfl
  have hg0 : s.σ.g ≤ G^[0] b := hs.model.genus_2
  have hgb : s.σ.g ≤ G^[5] b := hG.weight_dominate 5 hs.model.genus_2
  have hdb : d ≤ G^[5] b := hG.weight_dominate 5 hd
  have hcb : degree_bound_polynomial_linear_recurrence_and_polynomial_bounds s.σ.g ≤ G^[5] b := degree_bound_polynomial_iterate_upper_bound hG (i := 0) hg0
  have diophantine_approximation_property_holds_integral_extension_auto : k.1 ≤ G^[5] b := exp_decay_monotone_bound hG (i := 0) hg0 k
  obtain ⟨u, hu, hli, h_deformation⟩ : ∃ u : Fin (fiber_dim_formula s.σ.g k.1) → X.K,
      (∀ a, X.membership_with_approximation J e (la s.σ.base_point_of_sigma) k.1 (G^[5 + 140] b) (u a)) ∧
      LinearIndependent X.F u ∧ Submodule.span X.F (Set.range u) = X.core_K_indexed k.1 :=
    geometric_setup_linear_recurrence_and_polynomial_bounds.good_polynomial_condition_diophantine_approximation_bounds_5.linear_independent_approximation hG hg hgb hdb hcb he (C.affine_open_contains_evaluation_range (s.σ.base 0)) (C.affine_open_contains_evaluation_range (s.σ.base 1))
      C.covers (by omega) diophantine_approximation_property_holds_integral_extension_auto
  have hs0 : s.model_bounded (G^[0] b) := hs
  have hm : fiber_dim_formula s.σ.g k.1 ≤ H b := hGH 9 (by norm_num) (fiber_dim_formula_iterate_upper_bound hG hgb diophantine_approximation_property_holds_integral_extension_auto)
  have hΦ : Nat.card s.extended_vertex_type ≤ H b := hGH 4 (by norm_num) (hs0.extended_vertex_type_card_bound hG)
  have hB : s.local_height_error_bound ≤ H b := hGH 20 (by norm_num) (hs0.auxiliary_card_degree_expr_bounded_by_iterate hG)
  have hn : s.σ.degree_param_map_ring_hom_group * s.β.d ≤ H b :=
    hGH 4 (by norm_num) (hG.dual_scalar_mul_le (hs.model.degree_param_bound hG (i := 0)) (hG.weight_dominate 3 hs.branch.degree))
  have scaled_k_pow8_eq : k.1 ≤ H b := hGH 5 (by norm_num) diophantine_approximation_property_holds_integral_extension_auto
  have h_b_dvd_h : b ≤ H b := hH.le_iterate_self 1 b
  have h_n_le_d : s.σ.degree_param_map_ring_hom_group * s.β.d * (k.1 * s.auxiliary_degree_sq_plus_r) ≤ s.local_height_error_bound := by
    have hk' : k.1 ≤ 8 * s.σ.degree_param_map_ring_hom_group + 2 := by
      unfold hyperbolic_graph_data.degree_param_map_ring_hom_group
      omega
    have hF : 0 < Fintype.card (extended_fiber_index s.σ.g) := Fintype.card_pos
    unfold graph_data_with_weight_condition.local_height_error_bound graph_data_with_weight_condition.degree_bound_extended_vertex_fiber_types
    calc s.σ.degree_param_map_ring_hom_group * s.β.d * (k.1 * s.auxiliary_degree_sq_plus_r)
        ≤ (s.σ.degree_param_map_ring_hom_group * s.β.d + 1) * ((8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r) :=
          Nat.mul_le_mul (Nat.le_succ _) (Nat.mul_le_mul_right _ hk')
      _ ≤ Fintype.card (extended_fiber_index s.σ.g) * (s.σ.degree_param_map_ring_hom_group * s.β.d + 1) *
          ((8 * s.σ.degree_param_map_ring_hom_group + 2) * s.auxiliary_degree_sq_plus_r) := by
        rw [mul_assoc]
        exact Nat.le_mul_of_pos_left _ hF
  have hdisc : Real.log ((discr X.F).natAbs : ℝ) ≤ max 1 J := by
    have h1 := X.degree_le_size
    simp only [bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system] at h1
    rw [Nat.cast_natAbs]
    push_cast
    linarith [le_max_right 1 J]
  have h1 : C.bounded_approximation_structure J (H^[2] b) := h.mono (h_b_dvd_h.trans (one_le_h (by norm_num)))
  have hu1 : ∀ a, X.membership_with_approximation J e (la s.σ.base_point_of_sigma) k.1 (H b) (u a) := fun a =>
    (hu a).mono (hGH 145 (by norm_num) le_rfl)
  have posDef_trivial_identity : ∀ (η : s.extended_vertex_type) a,
      C.bounded_approximation_predicate J (s.vertex_projection η) (H^[2] b) (((C.build_covering_data hT).frame η).triv k.1 (u a)) :=
    fun η a => ((h.mono h_b_dvd_h).triv hG (hs.mono h_b_dvd_h) (s.vertex_projection η) η scaled_k_pow8_eq (hu1 a)).mono
      (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 3) (l := 4) (i := 1) (by norm_num) le_rfl)
  have card_ge_two : ∀ vertex_fiber_bound : s.extended_vertex_type, Nat.card (Fin (fiber_dim_formula s.σ.g k.1)) ≤ H^[2] b := fun _ => by
    rw [Nat.card_fin]; exact hm.trans (one_le_h (by norm_num))
  have pred_trace : ∀ η (γ : Fin (fiber_dim_formula s.σ.g k.1) → ℕ), ∑ a, γ a ≤ s.σ.degree_param_map_ring_hom_group * s.β.d →
      (make_size_from_height_scaled X.F J).poly_height_instance.size (((C.build_covering_data hT).frame η).trace_polynomial
        (∏ a, ((C.build_covering_data hT).frame η).triv k.1 (u a) ^ γ a)) ≤ H^[3] b := fun η γ hγ =>
    (h1.size_bound_product_elements hG η (κ := Fin (fiber_dim_formula s.σ.g k.1)) (card_ge_two η)
      (posDef_trivial_identity η) (fun a => ((C.filtration_bound hT k.1).isBounded η (u a) (hu a).mem).1)
      fun a => ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hγ).trans
        (hn.trans (one_le_h (by norm_num)))).trans
      (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 2) (l := 4) (i := 2) (by norm_num) le_rfl)
  have h3 : ∀ {x : ℕ}, x ≤ H b → x ≤ H^[3] b := fun hx => hx.trans (one_le_h (by norm_num))
  obtain ⟨f, lam, P, h_main_bound_3, hf, hP, is_homogeneous_3⟩ := frame_indexing_data.main_existence_theorem_linear_recurrence_and_polynomial_bounds_2 hG (b := H^[3] b)
    (Φ := s.extended_vertex_type) (S := C.build_covering_data hT) (E := X.core_K_indexed k.1) (k := k.1) (u := u) (B := s.local_height_error_bound)
    (h3 hΦ) (h3 hm) (h3 hn) (h3 hB) (h3 (by rw [X.finrank_eq]; exact hd.trans h_b_dvd_h)) h_n_le_d hdisc (C.filtration_bound hT k.1) hli h_deformation pred_trace
  have hQ : iterated_99_composition^[2] G (H^[3] b) ≤ iterated_99_composition^[5] G b :=
    bound_monotone_exponent 4 (by norm_num) (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 2) (l := 4) (i := 3) (by norm_num) le_rfl)
  have hJ1 : 1 ≤ J := X.size_L_at_least_one.trans left_kernel_of_one_minus_eps
  have hD1 : (1 : ℝ) ≤ ((discr X.F).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero X.F)
  refine ⟨f, lam, monotone_in_Q_preserves_structure h_main_bound_3 ?_ fun v x => frame_indexing_data.norm_nonneg_schneider_lakserman_estimate x, fun a => ⟨?_, ?_⟩⟩
  · exact mul_le_mul (by exact_mod_cast hQ) (pow_le_pow_right₀ hD1 hQ)
      (pow_nonneg (zero_le_one.trans hD1) _) (Nat.cast_nonneg _)
  · rw [hf a]
    have h_fourth_chosen : ∀ c, (make_size_from_height_scaled X.F J).size (P a c) ≤ H^[4] b := fun c =>
      (hP a c).trans (hG.iterate_composition_bound_fast_growing_iterate_bounds_3 (k := 2) (l := 4) (i := 3) (by norm_num) le_rfl)
    refine (geometric_setup_linear_recurrence_and_polynomial_bounds.membership_with_approximation.orbit_sum_scaling_identity hG (i := 0) (b := H^[4] b)
      (by rw [Nat.card_fin]; exact hm.trans (one_le_h (by norm_num))) h_fourth_chosen fun c => (hu1 c).mono (one_le_h (by norm_num))).mono ?_
    refine bound_monotone_exponent 5 (by norm_num) ?_
    rw [Function.iterate_succ_apply']
    exact (hG.bounded_iterate_implies_one_step (n := 2) (by norm_num) le_rfl).trans (hG.iterate_f_omega_monotone 1 3 _)
  · obtain ⟨hpos, nonvanishing_log_representation⟩ := is_homogeneous_3 a
    refine ⟨hpos, nonvanishing_log_representation.trans ?_⟩
    rw [max_eq_right hJ1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (zero_le_one.trans hJ1)

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
