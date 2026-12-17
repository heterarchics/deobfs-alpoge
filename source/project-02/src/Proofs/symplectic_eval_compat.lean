module
public import Proofs.weight_ring_hom_compat
public import Proofs.field_adjoin_transcendence

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {k K : Type} [Field k] [Field K] [Algebra k K] {b : coefficient_data s k} {η : s.extended_vertex_type} {x y : K}
  {sc : extended_fiber_index s.σ.g → k}

namespace coefficient_data

theorem eval_of_b_eq_aeval (b : coefficient_data s k) (sc : extended_fiber_index s.σ.g → k) (η : s.extended_vertex_type) (x : K) :
    (b.build_frame sc η).mv_polynomial_var_image x = aeval x (b.shifted_branch_polynomial η) := rfl

theorem inr_true_formula : (b.build_frame sc η).gen_element_of_index_schanuel_main_existence x y (.inr true) =
    algebraMap k K (sc (.inr true)) * aevalAeval x y (b.auxiliary_polynomial_pair η) := by
  simp [hilbert_iancu_data.gen_element_of_index_schanuel_main_existence, build_frame, graph_data_with_weight_condition.fiber_to_nat]

theorem inr_false_formula : (b.build_frame sc η).gen_element_of_index_schanuel_main_existence x y (.inr false) = algebraMap k K (sc (.inr false)) * y := by
  simp [hilbert_iancu_data.gen_element_of_index_schanuel_main_existence, build_frame, graph_data_with_weight_condition.fiber_to_nat]

theorem derivation_of_aeval_formula_ring_homomorphism_compatibility (D : Derivation k K K) : D (aeval x (b.shifted_branch_polynomial η)) =
    algebraMap k K (b.branch_inverse_value η) * aeval x (derivative (b.branch_polynomial_map η)) * D x := by
  rw [Derivation.map_aeval, shifted_branch_polynomial, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
    derivative_C, sub_zero, map_mul, aeval_C, smul_eq_mul]

theorem b_eq_at_q (h : tower_data_linear_recurrence_and_polynomial_bounds.tower_solution b.branch b.core) {q : gowers_sphere_energy_bounds (Fin s.β.r)} (hq : q.2.2.1 ≠ q.2.2.2) :
    b.ratio_def q = tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple b.gen_element_of_index_schanuel_main_existence q := by
  have hi := h.inverse _ _ hq
  have kernel_nonzero : b.gen_element_of_index_schanuel_main_existence q.2.2.1 - b.gen_element_of_index_schanuel_main_existence q.2.2.2 ≠ 0 := left_ne_zero_of_mul_eq_one hi
  rw [ratio_def, tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple, eq_div_iff kernel_nonzero, mul_assoc, mul_comm (b.branch _), gen_element_of_index_schanuel_main_existence, gen_element_of_index_schanuel_main_existence, hi, mul_one]

theorem eq_ring_homomorphism_compatibility_3 (h : tower_data_linear_recurrence_and_polynomial_bounds.tower_solution b.branch b.core) (v : derivative_condition (Fin s.β.r)) :
    pair_polynomial_construction b.ratio_def v = pair_polynomial_construction (tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple b.gen_element_of_index_schanuel_main_existence) v := by
  obtain ⟨⟨T, i, j⟩, hij, h_mem_subring, h_j_not_mem_t⟩ := v
  simp only [pair_polynomial_construction, tree_data_witt_verschiebung_filtration_2.eval_to_away, tree_data_witt_verschiebung_filtration_2.branch_polynomial_from_map]
  refine Finset.prod_congr rfl fun l _ => ?_
  split_ifs with hl
  · rw [b_eq_at_q h (Ne.symm hij)]
  · rw [b_eq_at_q h (q := (j, i, l, i)) fun e => hl (by rw [show l = i from e]; exact h_mem_subring)]

theorem aeval_inr_partial_fraction (h : tower_data_linear_recurrence_and_polynomial_bounds.tower_solution b.branch b.core) (v : derivative_condition (Fin s.β.r)) (x : K) :
    aeval x (b.shifted_branch_polynomial (.inr v)) = (aeval x (tower_data_linear_recurrence_and_polynomial_bounds.tower_polynomial_pi b.branch) - algebraMap k K (b.gen_element_of_index_schanuel_main_existence v.1.2.1)) /
      algebraMap k K (b.gen_element_of_index_schanuel_main_existence v.1.2.2 - b.gen_element_of_index_schanuel_main_existence v.1.2.1) := by
  have hi := h.inverse _ _ (Ne.symm v.2.1)
  have kernel_nonzero : b.gen_element_of_index_schanuel_main_existence v.1.2.2 - b.gen_element_of_index_schanuel_main_existence v.1.2.1 ≠ 0 := left_ne_zero_of_mul_eq_one hi
  rw [eq_div_iff ((_root_.map_ne_zero _).2 kernel_nonzero), shifted_branch_polynomial, map_mul, aeval_C, map_sub, aeval_C]
  simp only [branch_inverse_value, sequence_term, branch_polynomial_map, Sum.elim_inr]
  rw [mul_comm, ← mul_assoc, ← map_mul, gen_element_of_index_schanuel_main_existence, gen_element_of_index_schanuel_main_existence, hi, map_one, one_mul]

theorem aevalAeval_inr_composition (v : derivative_condition (Fin s.β.r)) (x y : K) :
    aevalAeval x y (b.auxiliary_polynomial_pair (.inr v)) = aeval (aeval x (b.shifted_branch_polynomial (.inr v))) (pair_polynomial_construction b.ratio_def v) := by
  rw [auxiliary_polynomial_pair, aevalAeval_C, aeval_comp]

private theorem validity_conditions_ring_homomorphism_compatibility.denom_ne_zero_2 (hb : b.validity_conditions_ring_homomorphism_compatibility) : b.denom η ≠ 0 := by
  intro h0
  have h1 := hb.nonzero η
  rw [product_coeff_one, h0, mul_zero, coeff_zero] at h1
  exact zero_ne_one h1

variable (hb : b.validity_conditions_ring_homomorphism_compatibility) (hxy : transcendental_pair_structure x y (b.eqn_poly (s.vertex_projection η)))
  (hG : aevalAeval x y (derivative (b.eqn_poly (s.vertex_projection η))) ≠ 0)
include hb hxy

theorem validity_conditions_ring_homomorphism_compatibility.transcendental_aeval : Transcendental k (aeval x (b.shifted_branch_polynomial η)) :=
  (scaled_branch_condition hb.branch (fun _ => 0) η).transcendental_aeval (s.weight_positive_linear_recurrence_and_polynomial_bounds η) hxy

theorem validity_conditions_ring_homomorphism_compatibility.nested_aeval_denom_ne_zero : aeval (aeval x (b.shifted_branch_polynomial η)) (b.denom η) ≠ 0 := fun h0 =>
  hb.denom_ne_zero_2 (transcendental_iff.1 (hb.transcendental_aeval hxy) _ h0)

theorem validity_conditions_ring_homomorphism_compatibility.t_maps_to_aeval {t : hilbert_iancu_auxiliary_data (extended_fiber_index s.σ.g) s.degree_bound_extended_vertex_fiber_types k}
    (ht : t.triple_lattice_condition (b.build_frame sc η) s.σ.degree_param_map_ring_hom_group (s.weight_map_extended_vertex_fiber_types η)) :
    t.adjoin_simple_condition (aeval x (b.shifted_branch_polynomial η)) ((b.build_frame sc η).gen_element_of_index_schanuel_main_existence x y) :=
  ((hilbert_iancu_auxiliary_data.t_property_iff_degree_and_vanishing (scaled_branch_condition hb.branch sc η) (by have := hyperbolic_graph_data.sigma_field_degree_at_least_eight s.σ; omega)
    (s.weight_positive_linear_recurrence_and_polynomial_bounds η) hxy (hb.denom_ne_zero_2)).1 ht).2

private theorem validity_conditions_ring_homomorphism_compatibility.aeval_product_identity :
    aevalAeval x y (b.product_except_index η) * (aevalAeval x y (derivative (b.eqn_poly (s.vertex_projection η))) ^ s.σ.degree_param_map_ring_hom_group *
      aeval x (derivative (b.branch_polynomial_map η))) = algebraMap k K (b.aux_diameter_fn η) * aevalAeval x y (b.auxiliary_polynomial_pair η) *
        aeval (aeval x (b.shifted_branch_polynomial η)) (b.denom η) := by
  have h := map_dvd (aevalAeval x y) (hb.product_except_index η)
  rw [hxy.aeval_eq_zero, zero_dvd_iff, map_sub, sub_eq_zero] at h
  simpa only [map_mul, map_pow, aevalAeval_C, aeval_C, aeval_comp] using h

include hG

theorem validity_conditions_ring_homomorphism_compatibility.aeval_ne_zero : aevalAeval x y (b.auxiliary_polynomial_pair η) ≠ 0 := by
  rcases η with c | v
  · show aevalAeval x y (derivative (b.eqn_poly c) ^ s.σ.degree_param_map_ring_hom_group) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ hG
  · rw [aevalAeval_inr_composition]
    refine fun h0 => ?_
    have hp := transcendental_iff.1 (hb.transcendental_aeval hxy) _ h0
    simp only [pair_polynomial_construction, tree_data_witt_verschiebung_filtration_2.eval_to_away, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and] at hp
    obtain ⟨l, hl⟩ := hp
    unfold tree_data_witt_verschiebung_filtration_2.branch_polynomial_from_map at hl
    split_ifs at hl
    · exact X_sub_C_ne_zero _ hl
    · have := congrArg (coeff · 0) hl
      simp at this

theorem validity_conditions_ring_homomorphism_compatibility.derivation_aeval_ne_zero {D : Derivation k K K} (hD : D x ≠ 0) :
    D (aeval x (b.shifted_branch_polynomial η)) ≠ 0 := by
  have hunit : b.aux_diameter_fn η * b.branch_inverse_value η = 1 := (scaled_branch_condition hb.branch (fun _ => 0) η).unit
  have hρ : b.aux_diameter_fn η ≠ 0 := left_ne_zero_of_mul_eq_one hunit
  have h_roots_4 : b.branch_inverse_value η ≠ 0 := right_ne_zero_of_mul_eq_one hunit
  have hr : aevalAeval x y (b.product_except_index η) * (aevalAeval x y (derivative (b.eqn_poly (s.vertex_projection η))) ^
      s.σ.degree_param_map_ring_hom_group * aeval x (derivative (b.branch_polynomial_map η))) ≠ 0 := by
    rw [hb.aeval_product_identity hxy]
    exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 hρ) (hb.aeval_ne_zero hxy hG))
      (hb.nested_aeval_denom_ne_zero hxy)
  rw [derivation_of_aeval_formula_ring_homomorphism_compatibility]
  exact mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero _).2 h_roots_4) (right_ne_zero_of_mul (right_ne_zero_of_mul hr))) hD

theorem validity_conditions_ring_homomorphism_compatibility.derivation_power_identity_ring_homomorphism_compatibility (D : Derivation k K K) (i : fiber_index_type s.σ.g) {h : K}
    (hh : aevalAeval x y (b.index_zero_index_type_constructors_3 (s.vertex_projection η) (s.basis i)) * D x ^ i.1.1 =
      h * aevalAeval x y (derivative (b.eqn_poly (s.vertex_projection η))) ^ (i.1.1 * s.σ.degree_param_map_ring_hom_group)) :
    (b.build_frame sc η).gen_element_of_index_schanuel_main_existence x y (.inl i) * D (aeval x (b.shifted_branch_polynomial η)) ^ i.1.1 =
      algebraMap k K (sc (.inl i)) * h * aevalAeval x y (b.auxiliary_polynomial_pair η) ^ i.1.1 := by
  have hunit : b.aux_diameter_fn η * b.branch_inverse_value η = 1 := (scaled_branch_condition hb.branch (fun _ => 0) η).unit
  have h_norm_bound_6 := hb.nested_aeval_denom_ne_zero hxy (η := η)
  have he := hb.aeval_product_identity hxy
  set diophantine_approx_class := aeval (aeval x (b.shifted_branch_polynomial η)) (b.denom η)
  set conjunction_prop_special_vectors_and_weights := aevalAeval x y (derivative (b.eqn_poly (s.vertex_projection η)))
  set cof := aevalAeval x y (b.product_except_index η)
  set P := aeval x (derivative (b.branch_polynomial_map η))
  set μ := aevalAeval x y (b.auxiliary_polynomial_pair η)
  have key : conjunction_prop_special_vectors_and_weights ^ s.σ.degree_param_map_ring_hom_group * (cof * algebraMap k K (b.branch_inverse_value η) * P / diophantine_approx_class) = μ := by
    rw [← mul_div_assoc, div_eq_iff h_norm_bound_6]
    calc conjunction_prop_special_vectors_and_weights ^ s.σ.degree_param_map_ring_hom_group * (cof * algebraMap k K (b.branch_inverse_value η) * P)
        = algebraMap k K (b.branch_inverse_value η) * (cof * (conjunction_prop_special_vectors_and_weights ^ s.σ.degree_param_map_ring_hom_group * P)) := by ring
      _ = algebraMap k K (b.aux_diameter_fn η * b.branch_inverse_value η) * μ * diophantine_approx_class := by rw [he, map_mul]; ring
      _ = μ * diophantine_approx_class := by rw [hunit, map_one, one_mul]
  have frame_derivative_formula : (b.build_frame sc η).gen_element_of_index_schanuel_main_existence x y (.inl i) =
      algebraMap k K (sc (.inl i)) * aevalAeval x y (b.index_zero_index_type_constructors_3 (s.vertex_projection η) (s.basis i)) * cof ^ i.1.1 /
        diophantine_approx_class ^ i.1.1 := by
    rw [hilbert_iancu_data.gen_element_of_index_schanuel_main_existence, eval_of_b_eq_aeval]
    simp [build_frame, graph_data_with_weight_condition.fiber_to_nat, diophantine_approx_class, cof, mul_assoc]
  rw [frame_derivative_formula, derivation_of_aeval_formula_ring_homomorphism_compatibility, ← key]
  calc algebraMap k K (sc (.inl i)) * aevalAeval x y (b.index_zero_index_type_constructors_3 (s.vertex_projection η) (s.basis i)) * cof ^ i.1.1 /
        diophantine_approx_class ^ i.1.1 * (algebraMap k K (b.branch_inverse_value η) * P * D x) ^ i.1.1
      = algebraMap k K (sc (.inl i)) * (aevalAeval x y (b.index_zero_index_type_constructors_3 (s.vertex_projection η) (s.basis i)) * D x ^ i.1.1) *
          (cof * algebraMap k K (b.branch_inverse_value η) * P / diophantine_approx_class) ^ i.1.1 := by ring
    _ = _ := by rw [hh, mul_comm (i.1.1 : ℕ), pow_mul]; ring

end coefficient_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
