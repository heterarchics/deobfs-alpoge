module
public import Proofs.polynomial_eval_homogeneity
public import Proofs.bounded_degree_representative
public import Proofs.smul_module_decomposition
public import Proofs.valuation_transcendental_degree

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [transcendental_extension_class_valuation_derivation_degree k K] {σ : hyperbolic_graph_data} {ξ υ : K}
  {G : σ.Γ → k[X][Y]} {N : σ.poly_degree_bound_structure → k[X][Y]}

private theorem valuation_of_inverse_power (x : K) (P : place_type_measure_minkowski_constructions k K) : (monomial_weight k x)⁻ P = max (-P.valuation_log_val x) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply, valuation_of_element]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem divisor_degree_bound_linear_recurrence_and_polynomial_bounds_3 {D : derivation_structure_standard_etale_charts k K} (h : 0 ≤ D) (P : place_type_measure_minkowski_constructions k K) : D P ≤ D.degree := by
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => by simpa using Finsupp.le_def.1 h Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => by simpa using Finsupp.le_def.1 h Q

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem char_zero_of_bounded_positive_int {n : ℕ} (hk : char_not_divides_up_to_c k n) {e : ℤ} (h0 : 0 < e) (hn : e ≤ n) :
    (e : k) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0.le
  rw [Int.cast_natCast]
  exact hk m (by omega) (by omega)

private theorem transcendental_pair_structure.auxiliary_valuation_bound_small {x y : K} {G : k[X][Y]} (h : transcendental_pair_structure x y G)
    (hk : char_not_divides_up_to_c k G.natDegree) {P : place_type_measure_minkowski_constructions k K} (hx : P.1 x ≤ 1) :
    0 < P.valuation_log_val (x - algebraMap k K (P.ev x)) ∧ P.valuation_log_val (x - algebraMap k K (P.ev x)) ≤ G.natDegree ∧
      valuation_via_derivation k x P = P.valuation_log_val (x - algebraMap k K (P.ev x)) - 1 := by
  set t := x - algebraMap k K (P.ev x)
  have height_of_finite_family_nonneg : t ≠ 0 := fun e => h.transcendental (by
    rw [show x = algebraMap k K (P.ev x) by rw [← sub_eq_zero]; exact e]; exact isAlgebraic_algebraMap _)
  have hpos : 0 < P.valuation_log_val t := (P.valuation_of_over_prime_positive height_of_finite_family_nonneg).2 (place_type_measure_minkowski_constructions.ring_hom_to_spec_construction P hx)
  have hle : P.valuation_log_val t ≤ G.natDegree := by
    rw [h.natDegree_eq]; exact transcendental_shift_bound h.transcendental P _
  refine ⟨hpos, hle, ?_⟩
  have hd : dual_derivation k P.u x = dual_derivation k P.u t := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
  rw [valuation_via_derivation, hd, (valuation_shift_nonzero_and_val P height_of_finite_family_nonneg (char_zero_of_bounded_positive_int hk hpos hle)).2]

private theorem transcendental_pair_structure.auxiliary_valuation_bound_large {x y : K} {G : k[X][Y]} (h : transcendental_pair_structure x y G)
    (hk : char_not_divides_up_to_c k G.natDegree) {P : place_type_measure_minkowski_constructions k K} (hx : ¬P.1 x ≤ 1) :
    0 < -P.valuation_log_val x ∧ -P.valuation_log_val x ≤ G.natDegree ∧ valuation_via_derivation k x P = P.valuation_log_val x - 1 := by
  have hx0 : x ≠ 0 := fun e => hx (by simp [e])
  have hpos : 0 < -P.valuation_log_val x := by
    have := (P.valuation_le_one_implies_int_val_nonneg x).not.2 hx; omega
  have hle : -P.valuation_log_val x ≤ G.natDegree := by
    have := divisor_degree_bound_linear_recurrence_and_polynomial_bounds_3 (negPart_nonneg (monomial_weight k x)) P
    rw [transcendental_negative_degree h.transcendental, valuation_of_inverse_power, ← h.natDegree_eq] at this
    omega
  refine ⟨hpos, hle, ?_⟩
  rw [valuation_via_derivation, (valuation_shift_nonzero_and_val P hx0 (by
    rw [show P.valuation_log_val x = -(-P.valuation_log_val x) by ring, Int.cast_neg, neg_ne_zero]
    exact char_zero_of_bounded_positive_int hk hpos hle)).2]

private theorem transcendental_pair_structure.derivative_power_membership_linear_recurrence_and_polynomial_bounds_3 {x y : K} {G : k[X][Y]} (h : transcendental_pair_structure x y G)
    (hd : poly_degree_le G.natDegree G) (hk : char_not_divides_up_to_c k G.natDegree) (hsep : dual_separation_condition k x) {w : ℕ} (hw : 0 < w)
    {s : K} (hs : s ∈ def_zsmul_submodule k x w) :
    s * aevalAeval x y (derivative G) ^ (w * G.natDegree - 1) ∈
      bounded_element_submodule ((((w * G.natDegree - 1) * (G.natDegree - 1) : ℕ) : ℤ) • (monomial_weight k x)⁻) := by
  set n := G.natDegree
  set g := aevalAeval x y (derivative G)
  have hg : g ≠ 0 := h.minimal_poly_derivative_nonzero_iff.2 hsep
  have hx0 : x ≠ 0 := fun e => h.transcendental (e ▸ isAlgebraic_zero)
  have g_in_closure : g ∈ bounded_element_submodule (((n - 1 : ℕ) : ℤ) • (monomial_weight k x)⁻) :=
    aeval_preserves_valuation_ball hx0 (monic_root_in_valuation_ball hx0 h.monic hd h.aeval_eq_zero) hd.bounded_poly_derivative
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  refine (mem_bounded_iff_valuation_lower_bound (mul_ne_zero hs0 (pow_ne_zero _ hg))).2 fun P => ?_
  have h1 := (mem_bounded_iff_valuation_lower_bound hs0).1 hs P
  have h2 := (mem_bounded_iff_valuation_lower_bound hg).1 g_in_closure P
  have quadratic_form_real_part_nonnegativity : 0 < n := h.power_basis_setup_degree_positive
  set W := w * n - 1 with hW
  simp only [Finsupp.smul_apply, smul_eq_mul, eq_char_p_frobenius_coefficients hsep, valuation_of_inverse_power] at h1 h2 ⊢
  rw [P.valuation_mul_brunn_minkowski_lattice hs0 (pow_ne_zero _ hg), ← zpow_natCast, P.valuation_pow_additive_valuation_derivation_degree]
  have hn1 : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  have h_w_nonneg : (0 : ℤ) ≤ W := by positivity
  rw [hn1] at h2
  push_cast [hn1]
  by_cases hx : P.1 x ≤ 1
  · have hxo : 0 ≤ P.valuation_log_val x := (P.valuation_le_one_implies_int_val_nonneg x).2 hx
    rw [max_eq_right (by omega)]
    have hy := valuation_y_bound_from_monic_poly P h.monic h.aeval_eq_zero hx
    have hg1 : 0 ≤ P.valuation_log_val g := (P.valuation_le_one_implies_int_val_nonneg _).2 (valuation_le_one_on_aevalAeval P hx hy _)
    obtain ⟨he0, lift_zeros_mod_nilpotent, hdx⟩ := h.auxiliary_valuation_bound_small hk hx
    rcases hg1.eq_or_lt with hg0 | hg0
    · have cone_satisfaction_2 : valuation_derivative_bound_linear_recurrence_and_polynomial_bounds x y G P := ⟨hx, by rw [P.v_as_polynomial_in_V hg, ← hg0, neg_zero, WithZero.exp_zero]⟩
      have := cone_satisfaction_2.implies_zero_linear_recurrence_and_polynomial_bounds h.monic h.aeval_eq_zero h.adjoin_conjugate_ranges_is_top
      rw [this] at h1
      rw [← hg0]
      simp only [mul_zero, neg_zero, add_zero] at h1 ⊢
      exact h1
    · have h_w_none_eq : (W : ℤ) = w * n - 1 := by
        have : 1 ≤ w * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hw.ne' quadratic_form_real_part_nonnegativity.ne')
        omega
      rw [hdx] at h1
      nlinarith [mul_nonneg h_w_nonneg (show (0:ℤ) ≤ P.valuation_log_val g - 1 by omega),
        mul_nonneg (show (0:ℤ) ≤ w by positivity) (show (0:ℤ) ≤ n - P.valuation_log_val (x - algebraMap k K (P.ev x)) by omega)]
  · obtain ⟨he0, lift_zeros_mod_nilpotent, hdx⟩ := h.auxiliary_valuation_bound_large hk hx
    rw [max_eq_left (by omega)] at h2 ⊢
    rw [hdx] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 h_w_nonneg, show (0:ℤ) ≤ w by positivity]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem power_membership_scaled_ideal {A : derivation_structure_standard_etale_charts k K} {u : K} (hu : u ∈ bounded_element_submodule A) (j : ℕ) : u ^ j ∈ bounded_element_submodule ((j : ℤ) • A) := by
  induction j with
  | zero => simp [mem_bounded_iff_valuation_bound]
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact valuation_set_mul_closed_valuation_derivation_degree ih hu

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k K] in
private theorem sum_distributive {α : Type} (s : Finset α) (x y : K) (G : k[X][Y]) (n w : ℕ) (u : α → k[X][Y]) :
    aeval_ratio_derivative_power x y G n w (∑ a ∈ s, u a) = ∑ a ∈ s, aeval_ratio_derivative_power x y G n w (u a) := by
  simp only [aeval_ratio_derivative_power, map_sum, Finset.sum_div]

private theorem quotient_membership {ξ t : K} (hξ : dual_separation_condition k ξ) (ht : dual_separation_condition k t) {w : ℕ} {s : K}
    (hs : s ∈ def_zsmul_submodule k ξ w) : s / dual_derivation k ξ t ^ w ∈ def_zsmul_submodule k t w := by
  have hD : dual_derivation k ξ t ≠ 0 := (tangent_vector_iff_differential_nonzero hξ).1 ht
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  rw [def_zsmul_submodule, mem_divisor_module_iff hs0] at hs
  rw [def_zsmul_submodule, mem_divisor_module_iff (div_ne_zero hs0 (pow_ne_zero _ hD)), additive_char_p_frobenius_coefficients_2 hξ ht, div_eq_mul_inv,
    p_adic_val_times_p_pow_m hs0 (inv_ne_zero (pow_ne_zero _ hD)), ← zpow_natCast, ← zpow_neg, valuation_pow_valuation_derivation_degree]
  convert hs using 1
  rw [smul_add, neg_smul]
  abel

private theorem neg_scaled_valuation_le {x : K} (hx : dual_separation_condition k x) (P : place_type_measure_minkowski_constructions k K) : -(2 * (monomial_weight k x)⁻ P) ≤ valuation_via_derivation k x P := by
  rw [valuation_of_inverse_power]
  by_cases h1 : P.1 x ≤ 1
  · have := (P.valuation_le_one_implies_int_val_nonneg x).2 h1
    have h0 : 0 ≤ valuation_via_derivation k x P := (P.valuation_le_one_implies_int_val_nonneg _).2 (residue_valuation_le_one P h1)
    rw [max_eq_right (by omega)]
    omega
  · have hneg : P.valuation_log_val x < 0 := by have := (P.valuation_le_one_implies_int_val_nonneg x).not.2 h1; omega
    have hx0 : x ≠ 0 := fun e => h1    (by simp [e])
    have hd : dual_derivation k P.u x ≠ 0 :=   (tangent_vector_iff_differential_nonzero (underlying_element_is_tangent_vector P)).1 hx
    have boolean_component_weight := valuation_shift_bound_char_p_frobenius_coefficients            P hx0
    rw [P.v_as_polynomial_in_V hd, WithZero.exp_le_exp] at boolean_component_weight
    rw [max_eq_left (by omega), valuation_via_derivation]
    omega

theorem transcendental_pair_structure.exists_poly_decomposition {x y : K} {G : k[X][Y]} {n : ℕ} (h : transcendental_pair_structure x y G)
    (hn : G.natDegree = n) (hd : poly_degree_le n G) (hk : char_not_divides_up_to_c k n) {w : ℕ} (hw : 0 < w) {s : K}
    (hs : s ∈ def_zsmul_submodule k x w) : ∃ u : k[X][Y], u.degree < n ∧ poly_degree_le (w * n ^ 2) u ∧ s = aeval_ratio_derivative_power x y G n w u := by
  subst hn
  have quadratic_form_real_part_nonnegativity := h.power_basis_setup_degree_positive
  have hsep : dual_separation_condition k x := finite_dim_implies_predicate h.transcendental h.adjoin_conjugate_ranges_is_top
    (by rw [← h.natDegree_eq]; exact hk _ quadratic_form_real_part_nonnegativity le_rfl)
  have hg := h.minimal_poly_derivative_nonzero_iff.2 hsep
  obtain ⟨q, h_fourth_component_3, hqt, hq⟩ := h.frame_derivative_decomposition hd hsep (h.derivative_power_membership_linear_recurrence_and_polynomial_bounds_3 hd hk hsep hw hs)
  have hwn : 1 ≤ w * G.natDegree := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hw.ne' quadratic_form_real_part_nonnegativity.ne')
  refine ⟨q, h_fourth_component_3, hqt.mono ?_, ?_⟩
  · obtain ⟨b, hb⟩ : ∃ b, G.natDegree = b + 1 := ⟨_, (Nat.sub_add_cancel quadratic_form_real_part_nonnegativity).symm⟩
    rw [hb] at hwn ⊢
    obtain ⟨a, ha⟩ : ∃ a, w * (b + 1) = a + 1 := ⟨_, (Nat.sub_add_cancel hwn).symm⟩
    rw [ha]
    simp only [Nat.add_sub_cancel]
    have e : a * b + (b + 1) - 1 = a * b + b := by omega
    rw [e, sq, ← mul_assoc, ha]
    nlinarith
  · rw [aeval_ratio_derivative_power, ← hq, eq_div_iff (pow_ne_zero _ hg), mul_assoc, ← pow_succ, Nat.sub_add_cancel hwn]

namespace hyperbolic_graph_data

theorem good_polynomial_conditions_map_ring_hom_group.exists_poly_decomposition_sigma (h : σ.good_polynomial_conditions_map_ring_hom_group ξ υ G N) (hk : char_not_divides_up_to_c k σ.degree_param_map_ring_hom_group) (c : σ.Γ) {w : ℕ}
    (hw : 0 < w) {s : K} (hs : s ∈ def_zsmul_submodule k ξ w) :
    ∃ u : k[X][Y], poly_degree_le (w * σ.degree_param_map_ring_hom_group ^ 2) u ∧ s = σ.evaluate_polynomial_at_point ξ υ G N c w u := by
  obtain ⟨-, hξ, -⟩ := h.consequences_map_ring_hom_group
  have hxc := h.coordinate_field_transcendental_separable c
  have hD : dual_derivation k ξ (σ.eval_at_gamma ξ υ G N c) ≠ 0 := (tangent_vector_iff_differential_nonzero hξ).1 hxc
  obtain ⟨u, -, hu, e⟩ := (h.half_module c).exists_poly_decomposition (h.natDegree_eq c) (h.poly_degree_le_2 c) hk hw
    (quotient_membership hξ hxc hs)
  refine ⟨u, hu, ?_⟩
  rw [evaluate_polynomial_at_point, ← e, div_mul_cancel₀ _ (pow_ne_zero _ hD)]

private theorem extended_polynomial_valuation_conditions.unit_valuation_one_in_H (h : σ.extended_polynomial_valuation_conditions ξ υ G N) (c : σ.Γ) :
    dual_derivation k ξ (σ.eval_at_gamma ξ υ G N c) ^ 4 / σ.triple_section_aeval_ratio ξ υ G N c 0 ∈
      bounded_element_submodule (((9 : ℕ) : ℤ) • (monomial_weight k (σ.eval_at_gamma ξ υ G N c))⁻) := by
  obtain ⟨-, hξ, -⟩ := h.core_evaluation_step.consequences_map_ring_hom_group
  have hc := h.adjoin_subalgebra c
  have hxc : dual_separation_condition k (σ.eval_at_gamma ξ υ G N c) := hc.coordinate_field_transcendental_separable
  have hD : dual_derivation k ξ (σ.eval_at_gamma ξ υ G N c) ≠ 0 := (tangent_vector_iff_differential_nonzero hξ).1 hxc
  have hs0 := hc.ne_zero_of_equiv.1
  refine (mem_bounded_iff_valuation_lower_bound (div_ne_zero (pow_ne_zero _ hD) hs0)).2 fun P => ?_
  have e1 := congrArg (· P) hc.divisor_identity
  have e2 := congrArg (· P) (additive_char_p_frobenius_coefficients_2 hξ hxc)
  have eval_rename_sum_inr_eq_aeval_map := neg_scaled_valuation_le hxc P
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, valuation_of_element, eq_char_p_frobenius_coefficients hxc] at e1 e2 ⊢
  rw [div_eq_mul_inv, P.valuation_mul_brunn_minkowski_lattice (pow_ne_zero _ hD) (inv_ne_zero hs0), ← zpow_natCast, P.valuation_pow_additive_valuation_derivation_degree,
    ← zpow_neg_one, P.valuation_pow_additive_valuation_derivation_degree]
  push_cast at e1 ⊢
  linarith

theorem extended_polynomial_valuation_conditions.divisibility_derivative_remainder (h : σ.extended_polynomial_valuation_conditions ξ υ G N) (c : σ.Γ) {u : k[X][Y]}
    (hu : σ.triple_section_aeval_ratio ξ υ G N c 0 = σ.evaluate_polynomial_at_point ξ υ G N c 4 u) :
    ∃ V : k[X][Y], poly_degree_le (σ.degree_param_map_ring_hom_group + 8) V ∧ G c ∣ derivative (G c) ^ (4 * σ.degree_param_map_ring_hom_group + 1) - u * V := by
  obtain ⟨-, hξ, -⟩ := h.core_evaluation_step.consequences_map_ring_hom_group
  have hc := h.adjoin_subalgebra c
  have hp := hc.half_module
  have hD : dual_derivation k ξ (σ.eval_at_gamma ξ υ G N c) ≠ 0 := (tangent_vector_iff_differential_nonzero hξ).1 hc.coordinate_field_transcendental_separable
  have hs0 := hc.ne_zero_of_equiv.1
  have hg := hp.minimal_poly_derivative_nonzero_iff.2 hc.coordinate_field_transcendental_separable
  obtain ⟨q, -, hq, e⟩ := hp.frame_derivative_decomposition hc.poly_degree_le_2 hc.coordinate_field_transcendental_separable (h.unit_valuation_one_in_H c)
  rw [h.natDegree_eq c] at hq
  refine ⟨q, hq.mono (by omega), ?_⟩
  rw [evaluate_polynomial_at_point, aeval_ratio_derivative_power, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hg)] at hu
  rw [← hp.dual_vanishing_equivalence, map_sub, map_mul, map_pow, ← e, sub_eq_zero, div_mul_eq_mul_div,
    mul_div_assoc', eq_div_iff hs0]
  linear_combination aevalAeval (σ.eval_at_gamma ξ υ G N c) (σ.eval2_at_gamma ξ υ G N c) (derivative (G c)) * hu

theorem extended_polynomial_valuation_conditions.finite_sum_divisibility (h : σ.extended_polynomial_valuation_conditions ξ υ G N) (c : σ.Γ) (j : Fin 3) :
    ∃ A : Fin 2 → k[X][Y], (∀ b, poly_degree_le (3 * σ.degree_param_map_ring_hom_group + 1) (A b)) ∧
      G σ.base_point_of_sigma ∣ N (σ.s c j) ^ (4 * σ.degree_param_map_ring_hom_group + 1) -
        ∑ b, σ.transition_poly N (σ.base b) (3 * σ.degree_param_map_ring_hom_group + 1) (A b) *
          (N (σ.s (σ.base b) 0) * σ.aux_poly G N (σ.base b)) := by
  have hpc := h.core_evaluation_step
  obtain ⟨hp, hξ, -⟩ := hpc.consequences_map_ring_hom_group
  have hA : (((4 : ℕ) : ℤ) • finsupp_valuation k ξ).degree = σ.degree_param_map_ring_hom_group := by
    have := (h.adjoin_subalgebra c).nat_degree_equals_A_degree
    rw [h.natDegree_eq c] at this
    exact this.symm
  have hg : 2 * genus_2 k K + 1 ≤ σ.degree_param_map_ring_hom_group := by
    rw [h.different_exponent_formula, degree_param_map_ring_hom_group]
    have := σ.two_le
    omega
  obtain ⟨q, q', hq, hq', e⟩ := eval_decomposition_product_form (h.adjoin_subalgebra (σ.base 0)) (h.adjoin_subalgebra (σ.base 1)) hA hg h.cover
    le_rfl (power_membership_scaled_ideal ((h.adjoin_subalgebra c).mem j) (4 * σ.degree_param_map_ring_hom_group + 1))
  have hm : 4 * σ.degree_param_map_ring_hom_group + 1 - σ.degree_param_map_ring_hom_group = 3 * σ.degree_param_map_ring_hom_group + 1 := by omega
  rw [hm] at hq hq' e
  refine ⟨![q, q'], fun b => by fin_cases b <;> assumption, ?_⟩
  rw [← hp.eval_eq_iff_divisibility hξ σ.degree_param_map_ring_hom_group ((4 * σ.degree_param_map_ring_hom_group + 1) * 4), eval_pow_decomposition, sum_distributive,
    Fin.sum_univ_two]
  have e0 := hpc.eval_degree_four_times_d (σ.base 0) (3 * σ.degree_param_map_ring_hom_group + 1) q
  have e1 := hpc.eval_degree_four_times_d (σ.base 1) (3 * σ.degree_param_map_ring_hom_group + 1) q'
  have p0 := hpc.eval_degree_four_identity (σ.base 0)
  have p1 := hpc.eval_degree_four_identity (σ.base 1)
  unfold specialized_aeval_ratio at e0 e1 p0 p1
  have hw : (4 * σ.degree_param_map_ring_hom_group + 1) * 4 = 4 * (3 * σ.degree_param_map_ring_hom_group + 1) + 4 * σ.degree_param_map_ring_hom_group := by ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hw, eval_mul_decomposition, e0, e1, p0, p1]
  exact e

theorem extended_polynomial_valuation_conditions.exists_upper_inf (h : σ.extended_polynomial_valuation_conditions ξ υ G N) :
    ∃ α ∈ def_zsmul_submodule k ξ 40, ∃ γ ∈ def_zsmul_submodule k ξ 40, σ.triple_section_aeval_ratio ξ υ G N (σ.base 1) 0 ^ 19 =
      α * σ.triple_section_aeval_ratio ξ υ G N σ.base_point_of_sigma 0 ^ 9 + γ * σ.triple_section_aeval_ratio ξ υ G N σ.base_point_of_sigma 0 ^ 8 := by
  obtain ⟨-, hξ, -⟩ := h.core_evaluation_step.consequences_map_ring_hom_group
  have hc0 := h.adjoin_subalgebra σ.base_point_of_sigma
  have hs0 := hc0.ne_zero_of_equiv.1
  have h_second_component_4 := hc0.divisor_identity
  have hx : ratio_first_second (σ.triple_section_aeval_ratio ξ υ G N σ.base_point_of_sigma) = ξ := h.eval_at_gamma_eq
  rw [hx] at h_second_component_4
  set W := finsupp_valuation k ξ with h_span
  set s0 := σ.triple_section_aeval_ratio ξ υ G N σ.base_point_of_sigma 0 with s0_def
  have hloc : ∀ P : place_type_measure_minkowski_constructions k K, (P.1 ξ ≤ 1 → 0 ≤ W P ∧ P.valuation_log_val s0 = -(4 * W P)) ∧
      (¬P.1 ξ ≤ 1 → W P = -2 ∧ P.valuation_log_val s0 = 1 - 4 * W P) := by
    intro P
    have e := congrArg (· P) h_second_component_4
    have hW : W P = valuation_via_derivation k ξ P := eq_char_p_frobenius_coefficients hξ P
    simp only [valuation_of_inverse_power, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, valuation_of_element] at e
    push_cast at e
    constructor
    · intro hx1
      have := (P.valuation_le_one_implies_int_val_nonneg ξ).2 hx1
      have h0 : 0 ≤ valuation_via_derivation k ξ P := (P.valuation_le_one_implies_int_val_nonneg _).2 (residue_valuation_le_one P hx1)
      rw [max_eq_right (by omega)] at e
      omega
    · intro hx1
      have hneg : P.valuation_log_val ξ < 0 := by have := (P.valuation_le_one_implies_int_val_nonneg ξ).not.2 hx1; omega
      have h1 : P.valuation_log_val ξ = -1 := by have := h.valuation_extension_implies_opaque_prop P; omega
      have xi_ne_zero : ξ ≠ 0 := fun e0 => hx1 (by simp [e0])
      have hd := (valuation_shift_nonzero_and_val P xi_ne_zero (by rw [h1]; simp)).2
      rw [max_eq_left (by omega)] at e
      have inv_decomp_hypotheses : W P = -2 := by rw [hW, valuation_via_derivation, hd, h1]; norm_num
      exact ⟨inv_decomp_hypotheses, by omega⟩
  have ord_pow : ∀ (P : place_type_measure_minkowski_constructions k K) (m : ℕ), P.valuation_log_val (s0 ^ m) = m * P.valuation_log_val s0 := fun P m => by
    rw [← zpow_natCast, P.valuation_pow_additive_valuation_derivation_degree]
  have hmem : ∀ m : ℕ, 8 ≤ m → m ≤ 9 → s0 ^ m ∈ bounded_element_submodule ((36 : ℤ) • W) := fun m hm hm' =>
    (mem_bounded_iff_valuation_lower_bound (pow_ne_zero _ hs0)).2 fun P => by
      rw [ord_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hx1 : P.1 ξ ≤ 1
      · obtain ⟨h0, h1⟩ := (hloc P).1 hx1
        rw [h1]
        have : (m : ℤ) ≤ 9 := by exact_mod_cast hm'
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ 9 - m by omega) h0]
      · obtain ⟨h0, h1⟩ := (hloc P).2 hx1
        rw [h1, h0]
        have : (8 : ℤ) ≤ m := by exact_mod_cast hm
        nlinarith
  have h_generic : ∀ P, valuation_exponential_condition ((36 : ℤ) • W) (s0 ^ 9) P ∨ valuation_exponential_condition ((36 : ℤ) • W) (s0 ^ 8) P := fun P => by
    rw [relation_iff_eval_eq_neg (pow_ne_zero _ hs0), relation_iff_eval_eq_neg (pow_ne_zero _ hs0), ord_pow, ord_pow,
      Finsupp.smul_apply, smul_eq_mul]
    by_cases hx1 : P.1 ξ ≤ 1
    · left
      rw [((hloc P).1 hx1).2]
      push_cast
      ring
    · right
      obtain ⟨h0, h1⟩ := (hloc P).2 hx1
      rw [h1, h0]
      norm_num
  have hA : (((4 : ℕ) : ℤ) • W).degree = σ.degree_param_map_ring_hom_group := by
    have := hc0.nat_degree_equals_A_degree
    rw [h.natDegree_eq] at this
    exact this.symm
  have total_coeff_degree : 2 * (genus_2 k K : ℤ) - 1 ≤ ((76 : ℤ) • W - (36 : ℤ) • W - (36 : ℤ) • W).degree := by
    have e : (76 : ℤ) • W - (36 : ℤ) • W - (36 : ℤ) • W = ((4 : ℕ) : ℤ) • W := by
      rw [← sub_smul, ← sub_smul]
      norm_num
    rw [e, hA, h.different_exponent_formula, degree_param_map_ring_hom_group]
    have := σ.two_le
    omega
  have hw : σ.triple_section_aeval_ratio ξ υ G N (σ.base 1) 0 ^ 19 ∈ bounded_element_submodule ((76 : ℤ) • W) := by
    have := power_membership_scaled_ideal ((h.adjoin_subalgebra (σ.base 1)).mem 0) 19
    rwa [smul_smul] at this
  obtain ⟨_, ⟨f, hf, rfl⟩, _, ⟨f', hf', rfl⟩, e⟩ := Submodule.mem_sup.1
    ((kernel_decomposition_via_covers (hmem 9 (by norm_num) le_rfl) (hmem 8 le_rfl (by norm_num)) (pow_ne_zero _ hs0) (pow_ne_zero _ hs0)
      h_generic total_coeff_degree).le hw)
  have h_bound_73 : (76 : ℤ) • W - (36 : ℤ) • W = ((40 : ℕ) : ℤ) • W := by
    rw [← sub_smul]
    norm_num
  rw [h_bound_73] at hf hf'
  refine ⟨f, hf, f', hf', ?_⟩
  rw [← e]
  simp only [LinearMap.mulLeft_apply]
  ring

end hyperbolic_graph_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
