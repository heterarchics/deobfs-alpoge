import Proofs.hyperbola_witness_exists
import Proofs.char_two_valuation_identities

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open bounded_height_framework.derivation_valuation_complex

theorem binomial_eighth_power_factorization {B : Type} [CommRing B] (m s t : B) (h : 2 = m ^ 4 * 1 ^ 8) :
    ∃ W, (t + m * s) ^ 8 - t ^ 8 = m ^ 8 * ((s ^ 2 + s * t) ^ 4 + m ^ 2 * s ^ 2 * t ^ 6 + m ^ 4 * W) :=
  ⟨m * s * t ^ 7 + 3 * m ^ 2 * s ^ 2 * t ^ 6 + 7 * m ^ 3 * s ^ 3 * t ^ 5 + 17 * s ^ 4 * t ^ 4 + 7 * m ^ 5 * s ^ 5 * t ^ 3 +
    7 * m ^ 2 * s ^ 6 * t ^ 2 + m ^ 7 * s ^ 7 * t - (2 * s ^ 7 * t + 3 * s ^ 6 * t ^ 2 + 2 * s ^ 5 * t ^ 3), by
    linear_combination ((m * s * t ^ 7 + 3 * m ^ 2 * s ^ 2 * t ^ 6 + 7 * m ^ 3 * s ^ 3 * t ^ 5 + 7 * m ^ 5 * s ^ 5 * t ^ 3 +
      m ^ 7 * s ^ 7 * t) * (4 + 2 * m ^ 4 + m ^ 8) + (m ^ 2 * s ^ 2 * t ^ 6 + 17 * m ^ 4 * s ^ 4 * t ^ 4 +
      7 * m ^ 6 * s ^ 6 * t ^ 2) * (2 + m ^ 4) + m ^ 4 * s ^ 4 * t ^ 4 -
      m ^ 8 * (2 * s ^ 7 * t + 3 * s ^ 6 * t ^ 2 + 2 * s ^ 5 * t ^ 3)) * h⟩
theorem char_two_polynomial_identity {B : Type} [CommRing B] (two : (2 : B) = 0) {m s r t k l y G i h n N : B}
    (h1 : s ^ 2 + s = k * t ^ 2 + l + y * G) (h2 : (r ^ 2 + r * t) ^ 2 - (s ^ 2 + s) ^ 2 - m * (s + r * t ^ 3) = m ^ 2 * n)
    (h3 : k ^ 2 + l ^ 2 = y ^ 2 * i) (h4 : m = y ^ 2 * h) (hN : N = (t + m * r) * (1 + m * s)) (g1 : y ^ 2 * m = 0)
    (g2 : m ^ 2 = 0) : (s * (1 + t) + 1 * (r - s) * (t + m * s)) ^ 4 * N =
      y ^ 2 * (i * t ^ 5 + (1 + t) ^ 4 * G ^ 2 * t + h * (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5)) +
      t ^ 7 * (r ^ 2 + k ^ 2 * t * N + m * (r ^ 2 * s + r * t)) + (s ^ 2 * t + l ^ 2 * N + m * s ^ 2 * r) := by
  have a1 : (s * (1 + t) + 1 * (r - s) * (t + m * s)) ^ 4 = s ^ 2 + r ^ 2 * t ^ 6 + m * t ^ 4 * (s + r * t ^ 3) +
      k ^ 2 * t ^ 8 + l ^ 2 + y ^ 2 * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2) := by
    c2 two, (1 + t) ^ 4 * (s ^ 2 + s + k * t ^ 2 + l + y * G) * h1 + t ^ 4 * h2 + t ^ 4 * h3 +
      (t ^ 4 * n + m ^ 2 * ((r + s) * s) ^ 4) * g2
  have a2 : N = t + m * (s * t + r) := by linear_combination hN + r * s * g2
  rw [a1]
  linear_combination (s ^ 2 + r ^ 2 * t ^ 6 + m * t ^ 4 * (s + r * t ^ 3) + y ^ 2 * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2)) * a2 +
    (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5) * h4 + (s * t + r) * (i * t ^ 4 + (1 + t) ^ 4 * G ^ 2) * g1 +
    (s * t + r) * t ^ 4 * (s + r * t ^ 3) * g2
theorem valuation_structure_valuation_derivation_core.existence_of_c_in_conic {κ : Type} [Field κ] {G : valuation_structure_valuation_derivation_core κ} {t s r k i h g y y' u u' : κ} (ht : t ∉ G.C) (hk : k ∈ G.C)
    (drop_first_var_aeval : k ≠ 0) (hi : i ∈ G.C) (hh' : h ∈ G.C) (hs : G.H t 1 s) (hr : G.H t 1 r) (hg : G.H t 2 g) (hy : G.H t 3 y)
    (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u') (e_image_finset : s ^ 2 + s = k * (1 + t) ^ 2)
    (scaled_lambda : r ^ 2 + r * t = k * (1 + t) ^ 2)
    (e1 : i * t ^ 5 + (1 + t) ^ 4 * g ^ 2 * t + h * (s ^ 3 * t + r ^ 3 * t ^ 6 + s * t ^ 5) = t ^ 7 * y + y')
    (e2 : g ^ 4 * t = t ^ 7 * u + u') : ∃ c ∈ G.C, h = 0 ∧ g ^ 2 = c * t ^ 4 + (c + i) ∧ u = c ^ 2 * t ^ 2 := by
  have two := G.two
  obtain ⟨a, b, ha, hb, rfl, -, ratio_bilinear_derivation_difference⟩ := valuation_structure_valuation_derivation_core.height_2_decomposition ht hg hu hu' e2
  rw [ratio_bilinear_derivation_difference] at e1
  obtain ⟨z, hz⟩ : ∃ z, z = i * t + a + t * b + t ^ 4 * a + t ^ 3 * y + h * (s * t + r ^ 3 * t ^ 2) := ⟨_, rfl⟩
  have degree_shifted_map : G.H t 6 z := by rw [hz]; hh
  have h1 := (valuation_structure_valuation_derivation_core.Top_H_cancel (G := G) (t := t) (k := 7) (j := 0) (x := h * k * s + t * z)
    (y := y' + t * b + h * (s * t + k * t + k * t ^ 3 + k * s * t)) (valuation_structure_valuation_derivation_core.Top_t_pow_t 3) (by hh) (by hh)
    (by c2 two, e1 + t ^ 4 * hz + h * t * (s + 1) * e_image_finset)).toC
  obtain ⟨c, hc⟩ : ∃ c, c = h * k * s + t * z := ⟨_, rfl⟩
  rw [← hc] at h1
  have h2 := (valuation_structure_valuation_derivation_core.Top_H_cancel (G := G) (t := t) (j := 0) (y := c + h * k * s) (valuation_structure_valuation_derivation_core.Top_t_pow_t 1) degree_shifted_map (by hh) (by c2 two, hc)).toC
  have hw := mul_mem hh' hk
  obtain ⟨-, g23_has_valuation_one, product_le_exponential⟩ := valuation_structure_valuation_derivation_core.ite_one_zero ht (add_mem (add_mem (pow_mem h1 2) (mul_mem hw h1)) (mul_mem (pow_mem hw 2) hk))
    (mul_mem hw h2) (add_mem (pow_mem h2 2) (mul_mem (pow_mem hw 2) hk))
    (by c2 two, (h * k) ^ 2 * e_image_finset + (c + h * k * s + t * z + h * k) * hc)
  obtain rfl : h = 0 := by
    have : h ^ 4 * k ^ 5 = 0 := by linear_combination (h * k) ^ 2 * product_le_exponential - h * k * z * g23_has_valuation_one
    exact pow_eq_zero_iff four_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right (pow_ne_zero 5 drop_first_var_aeval))
  obtain ⟨d, hd, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication⟩ := valuation_structure_valuation_derivation_core.linear_2 ht ha hb hh' hi hh' (valuation_structure_valuation_derivation_core.height_2_forces_zero (y := y + t * a) (y' := y' + t * b) ht (by hh) (by hh) (by hh)
    (by c2 two, e1))
  exact ⟨d, hd, rfl, by rw [ratio_bilinear_derivation_difference, bounded_rational_projection_from_linear_map, bounded_height_and_index_main_implication]; ring, by rw [bounded_rational_projection_from_linear_map]; ring⟩

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [approximation_class_valuation_derivation_core K t]
local notation "T" => twentieth_root_of_J K t
theorem solution_structure_valuation_derivation_core.main_comparison {C : descent_data_structure_valuation_derivation_core_2 K t} {m s r : unit_ball_subring_valuation_derivation_core K t} (N : solution_structure_valuation_derivation_core C m 1 s (r - s)) (full_step_window_sub : mem_gauss_valuation_set 1 r) : cross_pair_norm (r ^ 2 + r * T) < 1 := by
  by_contra tail_span
  have log2_color_count := N.ga; have cm := N.h_homogeneous_dynamics; have := C.nested_aeval_evaluation_map; have := C.degree_shifted_map; have := C.gp; have := C.h_renaming_exists_2; have := C.h_renaming_exists_3
  have m0 := N.mu_is_nonzero
  have hx : C.x = T + m * r := by linear_combination N.hx
  have hm : cross_pair_norm m < 1 := lt_of_pow_lt_pow_left₀ 4 zero_le_one (by
    rw [← norm_pow_valuation_derivation_core, show m ^ 4 = 2 by linear_combination -N.two, C.norm_of_two_eq_half]; norm_num)
  have rho_x_equals_T : ∀ (R : data_struct K t) v, R.ρ v C.x = R.T v := fun R v => by rw [hx, map_add, map_mul, R.z hm, zero_mul, add_zero]
  have rho_z_equals_one : ∀ (R : data_struct K t) v, R.ρ v C.z = 1 := fun R v => by
    rw [N.hz, map_add, map_mul, R.z hm, zero_mul, add_zero, map_one]
  have rho_p_equals_T : ∀ (R : data_struct K t) v, R.ρ v C.p = R.T v := fun R v => by
    have := R.z C.speed v
    rwa [map_sub, map_mul, rho_x_equals_T, rho_z_equals_one, mul_one, sub_eq_zero] at this
  obtain ⟨W, hW⟩ := binomial_eighth_power_factorization m s 1 N.two
  obtain ⟨W', hW'⟩ := binomial_eighth_power_factorization m r T N.two
  rw [← N.hz, one_pow, one_pow, mul_one, mul_one] at hW
  rw [← hx] at hW'
  obtain ⟨n, hn, -⟩ := (cm.pow 2).factor_unit_valuation_le (g := (r ^ 2 + r * T) ^ 2 - (s ^ 2 + s) ^ 2 - m * (s + r * T ^ 3))
    (norm_le_of_pow_norm_le two_ne_zero (by
      obtain ⟨B, _, ψ, g1, hψ⟩ := minimal_element_ring_homomorphism_existence ((m ^ 2) ^ 2)
      have a0 := congrArg ψ N.two
      have a1 := congrArg ψ (mul_left_cancel₀ (pow_ne_zero 8 m0) (hW.symm.trans
        ((show C.z ^ 8 - 1 = C.x ^ 8 - T ^ 8 by linear_combination -C.eq).trans hW')))
      refine hψ _ ?_
      generalize r ^ 2 + r * T = x at *
      generalize s ^ 2 + s = y at *
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 a0 a1 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + g1
      c2 two, a1 + (ψ W + ψ W') * g1))
  have gb_result : ∀ (R : data_struct K t) v, R.ρ v s ^ 2 + R.ρ v s = R.ρ v r ^ 2 + R.ρ v r * R.T v := fun R v => by
    have := congrArg (R.ρ v) hn
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [R.z hm] at this
    exact (R.G v).sq_eq_sq_implies_eq_quartic_decomposition_identities (by linear_combination -this)
  have logHeight_ratio_bound_triple : mem_gauss_valuation_set 3 (0 : unit_ball_subring_valuation_derivation_core K t) := (mem_gauss_valuation_set.count_ones element_in_image_of_embedding.zero_2).mono (by decide)
  obtain ⟨k, pair_eliminate, hk⟩ : ∃ k, element_in_image_of_embedding k ∧ cross_pair_norm (s ^ 2 + s - k ^ 2 * (1 + T) ^ 2) < 1 := by
    obtain ⟨u, u', unit_determinant_in_group, h_int_div_coe_div, e2⟩ := C.valuation_power_monotone (s := (s ^ 2 + s) ^ 4 * C.p) (cm.pow 8) logHeight_ratio_bound_triple logHeight_ratio_bound_triple
      ((congrArg cross_pair_norm (by rw [hW]; ring)).trans_lt ((cm.pow 8).lower_tail_sup (pow_ne_zero 8 m0)
        ((valuation_mul_le_left m (m * (s ^ 2 + m ^ 2 * W) * C.p)).trans_lt hm)))
    obtain ⟨R, ⟨o, main_composite_vanishing_transfer, hs, hr, hu, hu'⟩, y, y', hy, hy', e1⟩ := N.existence_of_solution_decomposition [(1, s), (1, r), (3, u), (3, u')]
      (s := (s * (1 + T) + 1 * (r - s) * (T + m * s)) ^ 4 * C.p) ⟨log2_color_count, full_step_window_sub, unit_determinant_in_group, h_int_div_coe_div⟩ element_in_image_of_embedding.one_2
      (by rw [norm_of_one, one_pow, one_mul, pow_two]; exact (valuation_mul_le_left _ _).trans_lt hm) logHeight_ratio_bound_triple logHeight_ratio_bound_triple (by simp [norm_of_zero_valuation_derivation_core, norm_of_one])
    replace hs : R.valuation_structure_valuation_core_properties 1 fun v => R.ρ v s := hs
    replace hu : R.valuation_structure_valuation_core_properties 3 fun v => R.ρ v u := hu
    have h_good_func_transfer : R.valuation_structure_valuation_core_properties 1 fun v => R.T v := main_composite_vanishing_transfer
    choose c hc ratio_bilinear_derivation_difference bounded_rational_projection_from_linear_map using fun v => valuation_structure_valuation_derivation_core.existence_of_witness_in_G_C (s := R.ρ v s) (s' := R.ρ v r) (u := R.ρ v u) (u' := R.ρ v u') (R.theta_diff_in_valuation_subring v)
      (hs.1 v) (hr.1 v) (hy.1 v) (hy'.1 v) (hu.1 v) (hu'.1 v) (gb_result R v) (by
        have := e1 v
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
        rw [R.z hm, rho_p_equals_T] at this
        linear_combination this) (by
        have := e2 R v
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
        rwa [rho_p_equals_T] at this)
    obtain ⟨d, cd, hd⟩ := data_struct.existence_from_shifted_elements (j := 3) (k := 8) (y := fun v => R.T v ^ 2) o main_composite_vanishing_transfer hc 1 1 (by kernel_induced_distance o)
      (fun v d b => valuation_structure_valuation_derivation_core.valuation_t_squared_equals_one d b) (hu.congr fun v => (ratio_bilinear_derivation_difference v).symm) (data_struct.valuation_structure_valuation_core_properties.congr (by kernel_induced_distance o) fun v => (bounded_rational_projection_from_linear_map v).symm)
    obtain ⟨k, pair_eliminate, rfl⟩ := cd.H_sq_root four_pos
    refine ⟨k, pair_eliminate, (R.ker _).2 fun v => ?_⟩
    have := bounded_rational_projection_from_linear_map v
    rw [hd v] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.2 (data_struct.iterated_frobenius (R.G v) 2 _ _ (by linear_combination this))
  have e_image_finset : ∀ (R : data_struct K t) v, R.ρ v s ^ 2 + R.ρ v s = R.ρ v (k ^ 2) * (1 + R.T v) ^ 2 := fun R v => by
    have := R.z hk v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.1 this
  obtain ⟨R₀, -⟩ := C.red [] trivial
  have hk' : cross_pair_norm (r ^ 2 + r * T - k ^ 2 * (1 + T) ^ 2) < 1 := (R₀.ker _).2 fun v => by
    have := e_image_finset R₀ v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    linear_combination this - gb_result R₀ v
  have noetherian_implies_factorization_opaque : cross_pair_norm k = 1 := le_antisymm (norm_le_one_valuation_derivation_core _) (le_of_not_gt fun b => tail_span ((congrArg cross_pair_norm (by ring)).trans_lt
    (valuation_add_lt_max hk' ((valuation_mul_le_left k (k * (1 + T) ^ 2)).trans_lt b))))
  obtain ⟨j, multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, hj⟩ : ∃ j, element_in_image_of_embedding j ∧ cross_pair_norm (C.p - j * C.x * C.z) ≤ cross_pair_norm (m ^ 2) := by
    have index_three : cross_pair_norm (m * k) = cross_pair_norm m := by rw [cm.valuation_mul_nonneg, noetherian_implies_factorization_opaque, mul_one]
    have g23_has_valuation_one := (C.valuation_bound_sum_T7 (y := -(C.z * (T * C.x' - C.x * C.t'))) (y' := C.x * C.z') (by gg) (by gg)).trans
      ((congrArg cross_pair_norm (by rw [← C.diff_eighth_powers, hW]; ring)).trans_le
        (valuation_mul_le_left (m * m ^ 2) (m ^ 5 * ((s ^ 2 + s) ^ 4 + m ^ 2 * s ^ 2 + m ^ 4 * W) * C.p)))
    rw [norm_neg_eq_norm_valuation_derivation_core, C.unit_mul_preserves_order fun R v => by rw [rho_z_equals_one]; exact one_ne_zero,
      C.unit_mul_preserves_order fun R v => by rw [rho_x_equals_T]; exact valuation_structure_valuation_derivation_core.t_ne_zero_lemma (R.theta_diff_in_valuation_subring v), max_le_iff] at g23_has_valuation_one
    have product_le_exponential : ∀ {x y : unit_ball_subring_valuation_derivation_core K t}, x = m ^ 2 * y → cross_pair_norm y < 1 → cross_pair_norm x < cross_pair_norm (m * k) ^ 2 := fun e h => by
      rw [index_three, ← norm_pow_valuation_derivation_core, e]; exact (cm.pow 2).lower_tail_sup (pow_ne_zero 2 m0) h
    obtain ⟨j, multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, hj⟩ := C.approximation_bound_exists_multi_function_approximation (cm.mul pair_eliminate) cm element_in_image_of_embedding.zero_2 element_in_image_of_embedding.zero_2 (ne_zero_of_norm_pos ((norm_pos_of_ne_zero_valuation_derivation_core m0).trans_eq index_three.symm)) index_three.ge (norm_nonneg_valuation_derivation_core _)
      (product_le_exponential (by rw [N.hz]; ring) hk) (product_le_exponential (by rw [hx]; ring) hk') (by simpa using g23_has_valuation_one.1) (by simpa using g23_has_valuation_one.2)
    rw [index_three, cm.valuation_mul_nonneg, mul_div_cancel_left₀ _ (norm_pos_of_ne_zero_valuation_derivation_core m0).ne', add_zero, sub_zero] at hj
    exact ⟨j, multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, hj⟩
  have sep : ∀ (n : ℕ) (R : data_struct K t) w, ∀ x ∈ (R.G w).C, ∀ y ∈ (R.G w).C, x * R.T w ^ (n + 1) + y = 0 →
      x = 0 ∧ y = 0 := fun n R w x hx y hy e => by
    obtain ⟨g23_has_valuation_one, product_le_exponential⟩ := valuation_structure_valuation_derivation_core.zero' (R.theta_diff_in_valuation_subring w) hy ((valuation_structure_valuation_derivation_core.H.case_analysis_map hx).mul (valuation_structure_valuation_derivation_core.H.twentieth_root_of_J.pow n)) (by c2 (R.G w).two, e)
    exact ⟨(mul_eq_zero.1 product_le_exponential).resolve_right (pow_ne_zero n (valuation_structure_valuation_derivation_core.t_ne_zero_lemma (R.theta_diff_in_valuation_subring w))), g23_has_valuation_one⟩
  obtain ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm, c1, matrix_divisibility_implies_subspace_preservation, -, -, ho⟩ := C.two_function_approximation (k := 2) (f := T ^ 2) (f' := 1) (g := s ^ 2 + s) (by gg) (by gg)
    (fun R w x hx y hy e => sep 1 R w x hx y hy (by rwa [map_pow, map_one, mul_one] at e)) (by gg)
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + s - (product_le_c_m_sq_both_le_m * T ^ 2 + product_le_c_m_sq_one_le_cm * 1) = g := ⟨_, rfl⟩
  have energy_function_graded_submodule_complex_bounds : mem_gauss_valuation_set 2 g := by rw [← hg]; gg
  obtain ⟨L1, -, e1⟩ := exists_unit_with_max_valuation (g ^ 2) (product_le_c_m_sq_both_le_m ^ 2 + product_le_c_m_sq_one_le_cm ^ 2)
  obtain ⟨L, supported_by_K_only, eL⟩ := exists_unit_with_max_valuation L1 m
  rw [e1] at eL
  obtain ⟨y, cayley_transform_cayley_transform_exponential, rfl⟩ := supported_by_K_only.H_sq_root two_pos
  have card_le_two_pow_threshold := (le_max_right _ _).trans eL.ge
  have p0 := (norm_pos_of_ne_zero_valuation_derivation_core m0).trans_le card_le_two_pow_threshold
  have residual_vector := ne_zero_of_norm_pos p0
  have m1 : cross_pair_norm (m ^ 2) < cross_pair_norm (y ^ 2) := ((congrArg cross_pair_norm (pow_two m)).trans_lt (cm.lower_tail_sup m0 hm)).trans_le card_le_two_pow_threshold
  obtain ⟨G, rfl, -, h_remainder_4⟩ := cayley_transform_cayley_transform_exponential.factor_unit_valuation_le (norm_le_of_pow_norm_le two_ne_zero (((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge))
  replace energy_function_graded_submodule_complex_bounds := h_remainder_4 2 energy_function_graded_submodule_complex_bounds
  obtain ⟨i, hi, ci, -⟩ := supported_by_K_only.factor_unit_valuation_le (((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge)
  obtain ⟨h, hh', ch, -⟩ := supported_by_K_only.factor_unit_valuation_le card_le_two_pow_threshold
  replace ci := ci (by cn)
  replace ch := ch cm
  have hg' : s ^ 2 + s = product_le_c_m_sq_both_le_m * T ^ 2 + product_le_c_m_sq_one_le_cm + y * G := by linear_combination hg
  obtain ⟨u, u', unit_determinant_in_group, h_int_div_coe_div, e2⟩ := C.valuation_power_monotone (π := m ^ 8 * (y ^ 2) ^ 2) (s := G ^ 4 * C.p) (y := m ^ 8 * (product_le_c_m_sq_both_le_m ^ 4 * T * C.p))
    (y' := m ^ 8 * (product_le_c_m_sq_one_le_cm ^ 4 * C.p + m ^ 2 * s ^ 2 * T)) (by cn) (by gg) (by gg)
    ((congrArg cross_pair_norm (by rw [hW]; ring)).trans_lt (N.up 8 (f := ((s ^ 2 + s) ^ 4 + m ^ 2 * s ^ 2 + m ^ 4 * W) * C.p -
      (y ^ 2) ^ 2 * (G ^ 4 * C.p) - T ^ 7 * (product_le_c_m_sq_both_le_m ^ 4 * T * C.p) - (product_le_c_m_sq_one_le_cm ^ 4 * C.p + m ^ 2 * s ^ 2 * T)) (by
      obtain ⟨B, _, ψ, hψ⟩ := ramsey_all_set_countable (K := K) (t := t) (norm_pos_of_ne_zero_valuation_derivation_core (pow_ne_zero 2 residual_vector))
      have g1 := (hψ _).2 (norm_mul_lt_sq_of_lt_le m1 m1.le)
      have g2 := (hψ _).2 (norm_mul_lt_sq_of_lt_le ((cm.lower_tail_sup (g := C.p - T) m0 ((R₀.ker _).2 fun v => by
        rw [map_sub, rho_p_equals_T, sub_self])).trans_le card_le_two_pow_threshold) card_le_two_pow_threshold)
      have a0 := congrArg ψ N.two
      rw [← hψ, hg']
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + g1
      c2 two, ψ W * ψ C.p * g1 + ψ s ^ 2 * g2)))
  obtain ⟨R, ⟨o, main_composite_vanishing_transfer, hs, hr, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.existence_of_solution_decomposition [(1, s), (1, r), (2, G), (3, u), (3, u')]
    (s := j * (i * T ^ 5 + (1 + T) ^ 4 * G ^ 2 * T + h * (s ^ 3 * T + r ^ 3 * T ^ 6 + s * T ^ 5)))
    (y₀ := j * (r ^ 2 + product_le_c_m_sq_both_le_m ^ 2 * T * (C.x * C.z) + m * (r ^ 2 * s + r * T)))
    (y₁ := j * (s ^ 2 * T + product_le_c_m_sq_one_le_cm ^ 2 * (C.x * C.z) + m * s ^ 2 * r)) ⟨log2_color_count, full_step_window_sub, energy_function_graded_submodule_complex_bounds, unit_determinant_in_group, h_int_div_coe_div⟩ supported_by_K_only
    (by rwa [one_pow, one_mul]) (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := ramsey_all_set_countable (K := K) (t := t) p0
      have g1 := (hψ _).2 (supported_by_K_only.lower_tail_sup residual_vector hm)
      have g2 := (hψ _).2 m1
      have unit_valuation_of_u3 := (hψ _).2 (hj.trans_lt m1)
      have a0 := congrArg ψ N.two
      have a1 := congrArg ψ hg'
      have a2 := congrArg ψ hn
      have a3 := congrArg ψ hi
      have a_le_t_minus_invR_times_J_with_Q := congrArg ψ hh'
      have ackermann_bound_by_A := congrArg ψ (congrArg₂ (· * ·) hx N.hz)
      rw [← hψ]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 unit_valuation_of_u3 a0 a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ m ^ 2 * g2
      have := char_two_polynomial_identity two a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A g1 g2
      generalize (ψ s * (1 + ψ T) + 1 * (ψ r - ψ s) * (ψ T + ψ m * ψ s)) ^ 4 = q at this ⊢
      linear_combination ψ j * this + q * unit_valuation_of_u3)
  replace hG : R.valuation_structure_valuation_core_properties 2 fun v => R.ρ v G := hG
  replace hu : R.valuation_structure_valuation_core_properties 3 fun v => R.ρ v u := hu
  have h_good_func_transfer : R.valuation_structure_valuation_core_properties 1 fun v => R.T v := main_composite_vanishing_transfer
  choose d hd ratio_bilinear_derivation_difference bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication using fun v => valuation_structure_valuation_derivation_core.existence_of_c_in_conic (s := R.ρ v s) (r := R.ρ v r) (g := R.ρ v G) (u := R.ρ v u)
    (u' := R.ρ v u') (R.theta_diff_in_valuation_subring v) (data_struct.case_analysis_map (pair_eliminate.pow 2) v) (R.nz (pair_eliminate.pow 2) (by rw [norm_pow_valuation_derivation_core, noetherian_implies_factorization_opaque, one_pow]) v) (data_struct.case_analysis_map ci v)
    (data_struct.case_analysis_map ch v) (hs.1 v) (hr.1 v) (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (e_image_finset R v)
    ((gb_result R v).symm.trans (e_image_finset R v)) (by
      have a1 := R.z ((hj.trans_lt m1).trans_le (norm_le_one_valuation_derivation_core _)) v
      have a2 := e1 v
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2
      rw [rho_p_equals_T, rho_x_equals_T, rho_z_equals_one] at a1
      rwa [mul_right_cancel₀ (valuation_structure_valuation_derivation_core.t_ne_zero_lemma (R.theta_diff_in_valuation_subring v)) (show R.ρ v j * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, rho_p_equals_T] at this)
  obtain ⟨d', cd, hd'⟩ := data_struct.existence_from_shifted_elements (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o main_composite_vanishing_transfer hd 1 0 (by kernel_induced_distance o)
    (fun v d b => valuation_structure_valuation_derivation_core.valuation_t_squared_equals_one d b) (hu.congr fun v => (bounded_height_and_index_main_implication v).symm)
    (data_struct.valuation_structure_valuation_core_properties.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i) (by kernel_induced_distance o) fun v => by c2 (R.G v).two, bounded_rational_projection_from_linear_map v)
  obtain ⟨d1, four_element_fin_vector, f1⟩ := cd.H_sq_root two_pos
  obtain ⟨d2, shifted_cl_index, f2⟩ := (cd.add ci).H_sq_root two_pos
  have norm_squared_bound := ho y G d1 d2 cayley_transform_cayley_transform_exponential (left_ne_zero_of_mul (pow_two y ▸ residual_vector)) hg four_element_fin_vector shifted_cl_index ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have a_le_t_minus_invR_times_J_with_Q := bounded_rational_projection_from_linear_map v
    rw [hd' v] at a_le_t_minus_invR_times_J_with_Q
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 a_le_t_minus_invR_times_J_with_Q ⊢
    exact sub_eq_zero.2 ((R.G v).sq_eq_sq_implies_eq_quartic_decomposition_identities (by c2 (R.G v).two, a_le_t_minus_invR_times_J_with_Q + R.T v ^ 4 * a1 + a2)))
  have a_le_t_minus_invR_times_J_with_Q := bounded_rational_projection_from_linear_map R.root
  rw [R.z norm_squared_bound, zero_pow two_ne_zero] at a_le_t_minus_invR_times_J_with_Q
  obtain ⟨derivation_pair_in_closure, total_scale⟩ := sep 3 R _ _ (hd _) _ (add_mem (hd _) (data_struct.case_analysis_map ci _)) a_le_t_minus_invR_times_J_with_Q.symm
  rw [derivation_pair_in_closure, zero_add] at total_scale
  refine (max_lt (max_lt ?_ ?_) ?_).ne eL.symm
  · rw [mul_pow]; exact supported_by_K_only.lower_tail_sup residual_vector ((congrArg cross_pair_norm (pow_two G)).trans_lt ((valuation_mul_le_left _ _).trans_lt norm_squared_bound))
  · rw [hi]; exact supported_by_K_only.lower_tail_sup residual_vector (R.scale_selection_lt_one _ ci _ total_scale)
  · exact (congrArg cross_pair_norm hh').trans_lt (supported_by_K_only.lower_tail_sup residual_vector (R.scale_selection_lt_one _ ch _ (ratio_bilinear_derivation_difference R.root)))

end bounded_height_framework.valuation_derivation_core
