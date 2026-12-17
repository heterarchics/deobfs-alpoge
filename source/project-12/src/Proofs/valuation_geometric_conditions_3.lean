import Proofs.valuation_geometric_conditions_4

noncomputable section
namespace bounded_height_framework.valuation_geometric_conditions
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main valuation_derivation_core

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D E : Derivation K F F} {S : complex_structure_derivation_valuation_complex 2 K F D}
  {u θ η : Fin 4 → F} {q : S.Dir → F → F}
local notation "ι" => algebraMap K F
variable (E S u θ η q) in
structure main_hypothesis_structure_valuation_geometric_conditions_3 : Prop where
  pt : main_hypothesis_structure_valuation_geometric_conditions_2 E u θ η S.base_valuation 1
  hz : S.base_valuation (1 ^ 7 * test_polynomial E u θ) ≤ S.base_valuation 8
  fr : ∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)
  hs : ∃ (s : Fin 4 → F) (k : Fin 4 → K), ∀ d i, s i * s i = θ i - θ 3 ∧
    2 * s i * S.δ d (s i) = η i - η 3 + 2 * ι (k i) ∧ ι (k i) ∈ S.base_valuation.valuationSubring
  hH : ∀ d, S.base_valuation (submodule_x E (S.δ d) (q d) (neg_u_ratio u 0) (neg_u_ratio u 1)) < 1 ∧ S.base_valuation (submodule_x E (S.δ d) (q d) (neg_u_ratio u 1) (neg_u_ratio u 2)) < 1
  residue_ball_center : ∀ i, ∃ c, θ i - θ 3 = ι c
  mv : ∃ i j, ∀ c, ¬ S.base_valuation (u j / u i - ι c) < 1
omit [CharZero F] in
theorem unit_inverse_product_one_valuation_geometric_conditions {x : F} (h : S.base_valuation x = 1) : int_to_zmod_reduction S x⁻¹ * int_to_zmod_reduction S x = 1 := by
  rw [← residue_map_mul_valuation_derivation_core (unit_valuation_inverse_in_subring h) h.le, inv_mul_cancel₀ fun z => by simp [z] at h, residue_map_one_valuation_derivation_core]
omit [CharZero F] in
theorem product_identity_under_m (hu : ∀ i, u i ≠ 0) : ∀ m, neg_u_ratio u 0 * neg_u_ratio u 1 * neg_u_ratio u 2 =
    neg_u_ratio (permute_fin4 m u) 0 * neg_u_ratio (permute_fin4 m u) 1 * neg_u_ratio (permute_fin4 m u) 2 * neg_u_ratio u (permute_fin4 m id 3) ^ 4 := by
  have := hu 0; have := hu 1; have := hu 2; have := hu 3
  refine all_four_holds ?_ ?_ ?_ ?_ <;> simp only [permute_fin4, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, neg_u_ratio, id] <;> field_simp
namespace main_hypothesis_structure_valuation_geometric_conditions_3
variable (h : main_hypothesis_structure_valuation_geometric_conditions_3 E S u θ η q)
include h
omit [CharZero F] in
theorem theta_diff_in_valuation_subring (i : Fin 4) (hi : i ≠ 3) : int_to_zmod_reduction S (θ i - θ 3) ∈ subfield_x S := by
  obtain ⟨c, e⟩ := h.residue_ball_center i
  exact ⟨c, e ▸ (h.pt.un i 3 hi).le, by rw [e]⟩
omit [CharZero F] in
theorem unit_valuation_of_u3 : int_to_zmod_reduction S (neg_u_ratio u 3) = 1 := by
  rw [neg_u_ratio, neg_div, div_self (h.pt.ne 3), ← zero_sub, subtractive_valuation_geometric_conditions (zero_mem _) (one_mem _), zero_eq_zero_valuation_geometric_conditions, residue_map_one_valuation_derivation_core]
  c2 (two_eq_zero_in (S := S)), (two_eq_zero_in (S := S))
omit [CharZero F] in
theorem z_not_in_set_given_conditions {z : eta_inequality_chain_bound S} (int_mv_polynomial_eval : ∀ i, i ≠ 3 → int_to_zmod_reduction S (θ i - θ 3) ≠ 0 ∧ int_to_zmod_reduction S (neg_u_ratio u i) = 1 + int_to_zmod_reduction S (θ i - θ 3) * z) :
    z ∉ subfield_x S := fun hz => by
  obtain ⟨i, j, mv⟩ := h.mv
  have u1 := (product_space_construction h.pt).1
  have c : ∀ i, int_to_zmod_reduction S (neg_u_ratio u i) ∈ subfield_x S := fun i => by
    rcases eq_or_ne i 3 with rfl | hi
    · rw [h.unit_valuation_of_u3]; exact one_mem _
    · rw [(int_mv_polynomial_eval i hi).2]; exact add_mem (one_mem _) (mul_mem (h.theta_diff_in_valuation_subring i hi) hz)
  obtain ⟨k, product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm⟩ := mul_mem (c j) (inv_mem (c i))
  rw [← eq_inv_of_mul_eq_one_left (unit_inverse_product_one_valuation_geometric_conditions (u1 i)), ← residue_map_mul_valuation_derivation_core (u1 j).le (unit_valuation_inverse_in_subring (u1 i))] at product_le_c_m_sq_one_le_cm
  have := h.pt.ne i; have := h.pt.ne 3
  refine mv k ?_
  rw [show u j / u i = neg_u_ratio u j * (neg_u_ratio u i)⁻¹ by simp only [neg_u_ratio]; field_simp]
  exact (residue_map_eq_iff_lt_one (le_triple_mul_bound (u1 j).le (unit_valuation_inverse_in_subring (u1 i))) product_le_c_m_sq_both_le_m).1 product_le_c_m_sq_one_le_cm.symm
theorem valuation_bounds_for_delta_expressions {Y : Γ} (d : S.Dir) (h2 : S.base_valuation 2 ≤ Y) (hL : S.base_valuation (lambda_squared_times_ratio E u θ η (S.δ d)) ≤ Y) :
    S.base_valuation (finsupp_zmod_p_pow E u θ η (S.δ d) 1) ≤ Y ∧ S.base_valuation (expression_valuation_geometric_conditions_5 E u θ η (S.δ d) - lambda_squared_times_ratio E u θ η (S.δ d)) < Y := by
  have a : S.base_valuation (finsupp_zmod_p_pow E u θ η (S.δ d) 1) ≤ Y := le_of_not_gt fun c => by
    have p := zero_le'.trans_lt c
    have n : finsupp_zmod_p_pow E u θ η (S.δ d) 1 ≠ 0 := S.base_valuation.ne_zero_iff.1 p.ne'
    have char_coeff_map_range : ∀ {x}, S.base_valuation x ≤ Y → S.base_valuation (x * (finsupp_zmod_p_pow E u θ η (S.δ d) 1)⁻¹) < 1 := fun b => by
      rw [← div_eq_mul_inv, map_div₀, div_lt_one₀ p]; exact b.trans_lt c
    obtain ⟨s, k, hs⟩ := h.hs
    obtain ⟨z, e0, int_mv_polynomial_eval⟩ := span_single h.pt
    have := eval_polynomial_in_mv (k := fun i => ι (k i)) (delta_weight_additive S d) (quasimorphism_bound_transfer S d (h.fr d)) h.pt h.hz (hs d) (h.hH d) e0 int_mv_polynomial_eval (char_coeff_map_range h2).le
      (char_coeff_map_range hL).le (by rw [mul_inv_cancel₀ n]; exact one_mem _)
    rw [residue_map_of_lt_one (char_coeff_map_range h2), residue_map_of_lt_one (char_coeff_map_range hL), mul_inv_cancel₀ n, residue_map_one_valuation_derivation_core] at this
    exact pow_ne_zero 2 (mul_ne_zero (fun c : z = 0 => h.z_not_in_set_given_conditions int_mv_polynomial_eval (by rw [c]; exact zero_mem _)) (mul_ne_zero (mul_ne_zero (int_mv_polynomial_eval 0 (by decide)).1
      (int_mv_polynomial_eval 1 (by decide)).1) (int_mv_polynomial_eval 2 (by decide)).1)) (by linear_combination -this)
  obtain ⟨r, hr, e, -⟩ := cross_product_residue_identity (η := η) (quasimorphism_bound_transfer S d (h.fr d)) h.pt (by decide) (by decide) (h.hH d).1
  have b := S.base_valuation.map_add_le ((le_of_log_le_log hr e).trans h2) ((le_of_log_le_log ((product_space_construction h.pt).2 0 (by decide)).2.1.le rfl).trans a)
  rw [sub_add_cancel, map_mul, h.pt.g13_has_valuation_one, mul_one] at b
  obtain ⟨g, hg, eg⟩ := valuation_le_implies_subring_multiple h.pt.poly_grade
  refine ⟨a, (le_of_log_le_log (y := 2 * finsupp_zmod_p_pow E u θ η (S.δ d) 0) (mul_mem (mul_mem (h.pt.gram_determinant_properties h.hz).le hg) h.pt.seven_inverse_in_valuation_subring)
    (by rw [expression_valuation_geometric_conditions_5]; linear_combination cross_diff_1_2 E u * finsupp_zmod_p_pow E u θ η (S.δ d) 0 / 7 * eg)).trans_lt ?_⟩
  rw [map_mul]
  exact (mul_le_mul' le_rfl b).trans_lt (mul_lt_of_lt_one_left
    ((zero_lt_iff.2 (S.base_valuation.ne_zero_iff.2 two_ne_zero)).trans_le h2) h.pt.two)
theorem delta_symbol_half (d : S.Dir) : S.w d (majorant_and_smoothness E u (S.δ d)) ≤ S.w d 2 := by
  obtain ⟨u1, primrec_snd_unpair⟩ := product_space_construction h.pt
  have a : ∀ i, i ≠ 3 → S.w d (q d (neg_u_ratio u i) / neg_u_ratio u i ^ 2) ≤ 1 ∧ difference_of_coordinate_projections E u i 3 ∈ (S.w d).valuationSubring := fun i hi => by
    obtain ⟨c, e⟩ := h.residue_ball_center i
    refine ⟨?_, (of_target S d (((primrec_snd_unpair i hi).1.trans_lt h.pt.two).trans_eq (h.pt.un i 3 hi).symm)).trans_le ?_⟩
    · rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 (h.pt.tofour_element_configuration.permuted_u_nonzero i))) 2)]
      exact (h.fr d).bound _
    · rw [e, weight_eq_on_algebra_map, ← e]; exact (h.pt.un i 3 hi).le
  have H := weight_lt_of_val_zero_lt S d one_valuation_int_part_algebraic_laws (h.hH d).1
  rw [submodule_x, h.pt.tofour_element_configuration.eval_of_permuted_equals_coefficient, h.pt.tofour_element_configuration.eval_of_permuted_equals_coefficient] at H
  obtain ⟨a1, a2⟩ := a 0 (by decide)
  obtain ⟨a3, a_le_t_minus_invR_times_J_with_Q⟩ := a 1 (by decide)
  have := h.pt.tofour_element_configuration.permuted_u_nonzero 0; have := h.pt.tofour_element_configuration.permuted_u_nonzero 1
  refine le_of_log_le_log (r := valuation_dichotomy_main.delta_symbol_half E (S.δ d) (neg_u_ratio u 0) (neg_u_ratio u 1)) (alg_closed_sqrt_in_base ((congrArg (S.w d) (by ring)).trans_le
    ((S.w d).map_sub_le H.le (add_mem (s := (S.w d).valuationSubring) (add_mem (mul_mem a1 (pow_mem a_le_t_minus_invR_times_J_with_Q 2))
      (mul_mem a3 (pow_mem a2 2))) (mul_mem a2 a_le_t_minus_invR_times_J_with_Q))))) ?_
  simp only [majorant_and_smoothness, valuation_dichotomy_main.delta_symbol_half, symbol, h.pt.tofour_element_configuration.eval_permuted_u_factorization]
  field_simp
theorem exit (cm : set_derivative_valuation_condition S ∅) {y : K} {L : F} (h2 : 2 * ι y ∈ S.base_valuation.valuationSubring) (hL : L ∈ S.base_valuation.valuationSubring)
    (h0 : S.base_valuation (2 * ι y) = 1 ∨ S.base_valuation L = 1) (hl : ∀ d, S.base_valuation (lambda_squared_times_ratio E u θ η (S.δ d) * ι y - L) < 1)
    (hA : ∀ d, (∀ i, S.w d (neg_u_ratio u i) = 1) → S.w d L ≤ 1 ∧ S.w d (finsupp_zmod_p_pow E u θ η (S.δ d) 1 * ι y) ≤ 1)
    (hP : ∀ d, ∃ j, S.w d (neg_u_ratio u 0 * neg_u_ratio u 1 * neg_u_ratio u 2 * L ^ 4) ≤ S.w d (neg_u_ratio u j) ^ 4) :
    ∃ d i, S.w d (neg_u_ratio u i) < 1 ∧ (∀ j, S.w d (neg_u_ratio u j) ≤ 1) ∧ 1 ≤ S.w d (neg_u_ratio u 0 * neg_u_ratio u 1 * neg_u_ratio u 2 * L ^ 4) := by
  obtain ⟨u1, primrec_snd_unpair⟩ := product_space_construction h.pt
  obtain ⟨s, k, hs⟩ := h.hs
  obtain ⟨z, e0, int_mv_polynomial_eval⟩ := span_single h.pt
  have two := two_eq_zero_in (S := S)
  have permuted_u_nonzero : neg_u_ratio u 0 ∈ S.base_valuation.valuationSubring := (u1 0).le
  have g1 : neg_u_ratio u 1 ∈ S.base_valuation.valuationSubring := (u1 1).le
  have g2 : neg_u_ratio u 2 ∈ S.base_valuation.valuationSubring := (u1 2).le
  have p_ne_o : neg_u_ratio u 0 * neg_u_ratio u 1 * neg_u_ratio u 2 * L ^ 4 ∈ S.base_valuation.valuationSubring := by vr
  have injective_power_product_identity : ∀ d i, val d (int_to_zmod_reduction S (neg_u_ratio u i)) = S.w d (neg_u_ratio u i) := fun d i => valuation_aux_unit d (u1 i)
  have c0 : int_to_zmod_reduction S (θ 0 - θ 3) ∈ (tovaluation_structure_valuation_derivation_core cm).C := h.theta_diff_in_valuation_subring 0 (by decide)
  have c1 : int_to_zmod_reduction S (θ 1 - θ 3) ∈ (tovaluation_structure_valuation_derivation_core cm).C := h.theta_diff_in_valuation_subring 1 (by decide)
  have matrix_divisibility_implies_subspace_preservation : int_to_zmod_reduction S (θ 2 - θ 3) ∈ (tovaluation_structure_valuation_derivation_core cm).C := h.theta_diff_in_valuation_subring 2 (by decide)
  have cayley_transform_cayley_transform_exponential : int_to_zmod_reduction S (2 * ι y) ∈ (tovaluation_structure_valuation_derivation_core cm).C := ⟨2 * y, by rwa [map_mul, map_ofNat], by rw [map_mul, map_ofNat]⟩
  have pair_eliminate : ∀ i, int_to_zmod_reduction S (ι (k i)) ∈ (tovaluation_structure_valuation_derivation_core cm).C := fun i => by
    by_cases c : S.base_valuation (ι (k i)) ≤ 1
    exacts [⟨_, c, rfl⟩, by rw [int_to_zmod_reduction, dif_neg c]; exact zero_mem _]
  have difference_times_scaled_square : ∀ d j, S.w d (neg_u_ratio u j) ≤ max 1 (val d z) := fun d j => by
    rw [← injective_power_product_identity]
    rcases eq_or_ne j 3 with rfl | hj
    · rw [h.unit_valuation_of_u3, map_one]; exact le_max_left _ _
    · have c : int_to_zmod_reduction S (θ j - θ 3) ∈ (tovaluation_structure_valuation_derivation_core cm).C := h.theta_diff_in_valuation_subring j hj
      rw [(int_mv_polynomial_eval j hj).2, ← pow_one (max _ _)]
      exact (show (tovaluation_structure_valuation_derivation_core cm).H z 1 (1 + int_to_zmod_reduction S (θ j - θ 3) * z) by hh) d
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : int_to_zmod_reduction S (cross_diff_1_2 E u)⁻¹ * (int_to_zmod_reduction S (θ 0 - θ 3) * int_to_zmod_reduction S (θ 1 - θ 3) * int_to_zmod_reduction S (θ 2 - θ 3)) = 1 := by
    have one_le_I1 : difference_of_coordinate_projections E u 1 3 ∈ S.base_valuation.valuationSubring := h.pt.g13_has_valuation_one.le
    have three_le_two_pow_I1 : difference_of_coordinate_projections E u 2 3 ∈ S.base_valuation.valuationSubring := h.pt.g23_has_valuation_one.le
    have monomial_order_type : cross_diff_1_2 E u ∈ S.base_valuation.valuationSubring := (h.pt.gram_determinant_properties h.hz).le
    have a := residue_map_of_lt_one ((h.pt.discriminant_like_expression_bounded h.hz).trans_lt h.pt.two)
    rw [sub_neg_eq_add] at a
    simp (disch := vr) only [additive_valuation_geometric_conditions, subtractive_valuation_geometric_conditions, multiplicative_valuation_geometric_conditions, pow_valuation_geometric_conditions, two_eq_zero_x, zero_eq_zero_valuation_geometric_conditions, residue_map_one_valuation_derivation_core] at a
    rw [(primrec_snd_unpair 1 (by decide)).2.2, (primrec_snd_unpair 2 (by decide)).2.2] at a
    rw [e0]
    c2 two, unit_inverse_product_one_valuation_geometric_conditions (h.pt.gram_determinant_properties h.hz) + int_to_zmod_reduction S (cross_diff_1_2 E u)⁻¹ * a
  have degree_triple := right_ne_zero_of_mul (derivation_mul_valuation_bound_valuation_quadratic_form_bounds.trans_ne one_ne_zero)
  have three : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i, P i := fun a b c i => by
    fin_cases i
    exacts [a, b, c]
  obtain ⟨d, i, g23_has_valuation_one, product_le_exponential⟩ := existence_valuation_divisor (G := tovaluation_structure_valuation_derivation_core cm) (P := int_to_zmod_reduction S (neg_u_ratio u 0 * neg_u_ratio u 1 * neg_u_ratio u 2 * L ^ 4))
    (t := ![int_to_zmod_reduction S (θ 0 - θ 3), int_to_zmod_reduction S (θ 1 - θ 3), int_to_zmod_reduction S (θ 2 - θ 3)]) (h.z_not_in_set_given_conditions int_mv_polynomial_eval)
    (three ⟨c0, (int_mv_polynomial_eval 0 (by decide)).1⟩ ⟨c1, (int_mv_polynomial_eval 1 (by decide)).1⟩ ⟨matrix_divisibility_implies_subspace_preservation, (int_mv_polynomial_eval 2 (by decide)).1⟩) e0
    (pow_mem (mul_mem (mul_mem cayley_transform_cayley_transform_exponential (mul_mem (mul_mem c0 c1) matrix_divisibility_implies_subspace_preservation)) (add_mem (add_mem (pair_eliminate 0) (pair_eliminate 1)) (pair_eliminate 2))) 4)
    (mul_mem (pow_mem cayley_transform_cayley_transform_exponential 2) (pow_mem (mul_mem (mul_mem c0 c1) matrix_divisibility_implies_subspace_preservation) 3))
    (fun (d : S.Dir) => by
      obtain ⟨j, hj⟩ := hP d
      exact ((valuation_aux_le d p_ne_o).trans hj).trans (pow_le_pow_left' (difference_times_scaled_square d j) 4))
    (by
      by_cases c : int_to_zmod_reduction S (2 * ι y) = 0
      · refine Or.inr ⟨by rw [c]; ring, fun c' => ((residue_map_eq_zero_iff_lt_one_valuation_derivation_core p_ne_o).1 c').ne ?_⟩
        rw [map_mul, map_mul, map_mul, map_pow, u1, u1, u1, h0.resolve_left ((residue_map_eq_zero_iff_lt_one_valuation_derivation_core h2).1 c).ne]; simp
      · exact Or.inl (mul_ne_zero (pow_ne_zero 2 c) (pow_ne_zero 3 degree_triple)))
    (fun (d : S.Dir) hd => by
      have hd' : val d z < 1 := hd
      have product_le_c_m_sq_both_le_m : ∀ {x}, x ∈ (tovaluation_structure_valuation_derivation_core cm).C → x ∈ (val d).valuationSubring := fun c => (tovaluation_structure_valuation_derivation_core cm).const d _ c
      have un : ∀ i, S.w d (neg_u_ratio u i) = 1 := fun i => by
        rw [← injective_power_product_identity]
        rcases eq_or_ne i 3 with rfl | hi
        · rw [h.unit_valuation_of_u3, map_one]
        · rw [(int_mv_polynomial_eval i hi).2]
          refine Valuation.map_one_add_of_lt _ ?_
          rw [mul_comm, map_mul]; exact mul_lt_one_of_lt_of_le hd' (product_le_c_m_sq_both_le_m (h.theta_diff_in_valuation_subring i hi))
      have product_le_c_m_sq_one_le_cm : ∀ {x}, S.w d x ≤ 1 → int_to_zmod_reduction S x ∈ (val d).valuationSubring := fun c => (valuation_aux_le d (weight_le_of_val_zero_le S d one_valuation_int_part_algebraic_laws c)).trans c
      have shifted_family := S.base_valuation.map_add_le (hl d).le hL
      rw [sub_add_cancel] at shifted_family
      have sc := eval_polynomial_in_mv (k := fun i => ι (k i)) (delta_weight_additive S d) (quasimorphism_bound_transfer S d (h.fr d)) h.pt h.hz (hs d) (h.hH d) e0 int_mv_polynomial_eval h2 shifted_family
        (weight_le_of_val_zero_le S d one_valuation_int_part_algebraic_laws (hA d un).2)
      rw [(residue_map_eq_iff_lt_one shifted_family hL).2 (hl d)] at sc
      have m1 := product_le_c_m_sq_one_le_cm (hA d un).1
      have max_val_second_pair := product_le_c_m_sq_one_le_cm (hA d un).2
      have implication_chain_2 := product_le_c_m_sq_one_le_cm (x := q d (neg_u_ratio u 1) * (neg_u_ratio u 1)⁻¹ ^ 2) (mul_mem (s := (S.w d).valuationSubring)
        (((h.fr d).bound _).trans (pow_le_one' (un 1).le 2)) (pow_mem (unit_valuation_inverse_in_subring (un 1)) 2))
      have galois_division_valuation := product_le_c_m_sq_both_le_m c1; have transfer_integral_closure := product_le_c_m_sq_both_le_m matrix_divisibility_implies_subspace_preservation; have galois_analytic_div := product_le_c_m_sq_both_le_m cayley_transform_cayley_transform_exponential
      have stabilizer_axioms := product_le_c_m_sq_both_le_m (pair_eliminate 0); have chart_existence := product_le_c_m_sq_both_le_m (pair_eliminate 1); have pair_descent := product_le_c_m_sq_both_le_m (pair_eliminate 2)
      have substitution_preserves_property : z ∈ (val d).valuationSubring := hd'.le
      have n1 := (int_mv_polynomial_eval 1 (by decide)).1
      show val d _ ≤ val d z ^ 4
      rw [← map_pow, multiplicative_valuation_geometric_conditions (by vr) (by vr), multiplicative_valuation_geometric_conditions (by vr) g2, multiplicative_valuation_geometric_conditions permuted_u_nonzero g1, pow_valuation_geometric_conditions hL]
      simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [(int_mv_polynomial_eval 0 (by decide)).2, (int_mv_polynomial_eval 1 (by decide)).2, (int_mv_polynomial_eval 2 (by decide)).2] at sc ⊢
      rw [e0] at sc derivation_mul_valuation_bound_valuation_quadratic_form_bounds ⊢
      generalize int_to_zmod_reduction S (θ 1 - θ 3) = t1, int_to_zmod_reduction S (θ 2 - θ 3) = t2, int_to_zmod_reduction S L = l, int_to_zmod_reduction S (2 * ι y) = e, int_to_zmod_reduction S (ι (k 0)) = drop_first_var_aeval,
        int_to_zmod_reduction S (ι (k 1)) = k1', int_to_zmod_reduction S (ι (k 2)) = action_intertwines_real, int_to_zmod_reduction S (finsupp_zmod_p_pow E u θ η (S.δ d) 1 * ι y) = x,
        int_to_zmod_reduction S (q d (neg_u_ratio u 1) * (neg_u_ratio u 1)⁻¹ ^ 2) = n, int_to_zmod_reduction S (cross_diff_1_2 E u)⁻¹ = m at sc derivation_mul_valuation_bound_valuation_quadratic_form_bounds m1 max_val_second_pair implication_chain_2 galois_division_valuation transfer_integral_closure galois_analytic_div stabilizer_axioms chart_existence pair_descent n1 ⊢
      obtain ⟨X, hX⟩ : ∃ X, X = ((t1 + t2) * t1 * t2) ^ 2 * (((t1 + t2) * t2) ^ 2 * (x ^ 2 + e ^ 2 * n) +
        e ^ 2 * ((t1 + t2) * t1 * t2 * t1 + (drop_first_var_aeval * (t1 + t2) + k1' * t1 + action_intertwines_real * t2) ^ 2)) := ⟨_, rfl⟩
      have x_in_subring : X ∈ (val d).valuationSubring := by rw [hX]; vr
      have s1 : ((1 + (t1 + t2) * z) * l) ^ 2 = z ^ 2 * X + e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 * z +
          (e * ((t1 + t2) * t1 * t2) * (drop_first_var_aeval + k1' + action_intertwines_real)) ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 n1) (by
        c2 two, ((t1 + t2) * t1 * t2) ^ 2 * sc + (t1 * z) ^ 2 * hX +
          (t1 * (1 + (t1 + t2) * z) * l) ^ 2 * (m * ((t1 + t2) * t1 * t2) + 1) * derivation_mul_valuation_bound_valuation_quadratic_form_bounds)
      have unit_submodule_one : e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 ∈ (val d).valuationSubring := by vr
      generalize e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 = b, e * ((t1 + t2) * t1 * t2) * (drop_first_var_aeval + k1' + action_intertwines_real) = a at s1 unit_submodule_one ⊢
      exact le_of_log_le_log (r := (1 + (t1 + t2) * z) * (1 + t1 * z) * (1 + t2 * z) * (X ^ 2 + (t1 + t2) ^ 4 * l ^ 4) +
        b ^ 2 * (t1 ^ 2 + t1 * t2 + t2 ^ 2 + (t1 + t2) * t1 * t2 * z)) (by vr) (by
        c2 two, (1 + (t1 + t2) * z) * (1 + t1 * z) * (1 + t2 * z) *
          (((1 + (t1 + t2) * z) * l) ^ 2 + z ^ 2 * X + b * z + a ^ 2) * s1))
  change S.Dir at d
  obtain ⟨j, hj, card_le_two_pow_threshold⟩ : ∃ j, j ≠ 3 ∧ val d (1 + int_to_zmod_reduction S (θ j - θ 3) * z) < 1 := by
    fin_cases i
    exacts [⟨0, by decide, g23_has_valuation_one⟩, ⟨1, by decide, g23_has_valuation_one⟩, ⟨2, by decide, g23_has_valuation_one⟩]
  have derivation_pair_in_closure := (val d).map_sub_le card_le_two_pow_threshold.le (val d).map_one.le
  rw [add_sub_cancel_left, map_mul, show val d (int_to_zmod_reduction S (θ j - θ 3)) = 1 from
    valuation_structure_valuation_derivation_core.stdBasis_x (G := tovaluation_structure_valuation_derivation_core cm) (h.theta_diff_in_valuation_subring j hj) (int_mv_polynomial_eval j hj).1 d, one_mul] at derivation_pair_in_closure
  rw [← (int_mv_polynomial_eval j hj).2, injective_power_product_identity] at card_le_two_pow_threshold
  exact ⟨d, j, card_le_two_pow_threshold, fun j => (difference_times_scaled_square d j).trans (max_le le_rfl derivation_pair_in_closure), product_le_exponential.ge.trans (valuation_aux_le d p_ne_o)⟩
end main_hypothesis_structure_valuation_geometric_conditions_3

end bounded_height_framework.valuation_geometric_conditions
