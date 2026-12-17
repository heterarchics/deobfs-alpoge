import Proofs.radical_mahler_measure
import Proofs.pairwise_root_product_bound
import Proofs.shifted_polynomial_homogenization
import Proofs.galois_roots_discriminant_height
import Proofs.vandermonde_divisibility
import Proofs.root_separation_bound
import Proofs.nonarchimedean_absval_divisibility
import Proofs.main_result_2
import Proofs.polynomial_root_approximation
import Proofs.roots_degree_combined
import Proofs.discriminant_height_conj
import Proofs.homogenization_discriminant
import Proofs.nonarchimedean_valuation_bounds_3
import Proofs.split_poly_discriminant
import Proofs.finite_place_valuation_lemma
import Proofs.place_multiplicity_product_formula
import Proofs.different_ideal_norm_bound
import Proofs.valuation_integral_element_2
import Proofs.unramified_valuation_criterion
import Proofs.dixon_vojta_bound
import Proofs.bivariate_poly_bounds
import Proofs.discriminant_ramified_bound
import Proofs.root_separation_lift

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.reduction_axioms

open NumberField Height Module Polynomial bounded_height_framework.V.algebraic_independence_bounding
open adelic_structure

namespace main_theorem_63

theorem g_dominates_identity_iterate_growth_dominance {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

theorem g_dominates_square {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b * b ≤ G b :=
  calc b * b ≤ (b + 2) ^ 2 := by nlinarith
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem two_pow_le_iterate_bound {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 2 ^ b ≤ G b :=
  calc 2 ^ b ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) b
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem iterate_ex_monotone_ex_growth_and_finite_set_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Monotone.monotone_iterate_of_le_map hG.1 (g_dominates_identity_iterate_growth_dominance hG b) h

theorem nat_exp_inequality_bound (d : ℕ) :
    2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤ 2 ^ (1 + 2 * d + (d + 2) ^ 4) := by
  have e1 : 2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) =
      2 * 3 ^ d * 2 ^ ((d + 2) ^ 3 * (d + 2)) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_add, pow_add]
    ring
  have e2 : 2 ^ (1 + 2 * d + (d + 2) ^ 4) = 2 * 4 ^ d * 2 ^ ((d + 2) ^ 3 * (d + 2)) := by
    rw [show 1 + 2 * d + (d + 2) ^ 4 = 1 + 2 * d + (d + 2) ^ 3 * (d + 2) by ring, pow_add,
      pow_add, pow_mul 2 2 d]
    norm_num
  rw [e1, e2]
  gcongr
  norm_num

theorem sum_log_terms_bounded {G G' : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hL : ∀ b, G^[99] b ≤ G' b) (d g : ℕ)
    (main_theorem_assembly_3 : d ≤ g) :
    2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤
      G' g := by
  have h1 : (g + 2) ^ 2 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 : (g + 2) ^ 4 ≤ G^[2] g := by
    calc (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
      _ ≤ G g * G g := Nat.mul_le_mul h1 h1
      _ ≤ G (G g) := g_dominates_square hG _
  have h3 : (g + 2) ^ 8 ≤ G^[3] g := by
    calc (g + 2) ^ 8 = (g + 2) ^ 4 * (g + 2) ^ 4 := by ring
      _ ≤ G^[2] g * G^[2] g := Nat.mul_le_mul h2 h2
      _ ≤ G (G^[2] g) := g_dominates_square hG _
      _ = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
  have hg' : (3 * d + 1) * (g + 1) ≤ G^[2] g := by
    refine le_trans ?_ h2
    have exponential_size_bound : (3 * d + 1) * (g + 1) ≤ (3 * g + 1) * (g + 1) := by gcongr
    have product_le_exponential : 4 ≤ (g + 2) ^ 2 := by nlinarith
    calc (3 * d + 1) * (g + 1) ≤ 4 * (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ 2 * (g + 2) ^ 2 := Nat.mul_le_mul_right _ product_le_exponential
      _ = (g + 2) ^ 4 := by ring
  have h_thousand_le : G ((3 * d + 1) * (g + 1)) ≤ G^[4] g := by
    calc G ((3 * d + 1) * (g + 1)) ≤ G (G^[2] g) := hG.1 hg'
      _ = G^[3] g := (Function.iterate_succ_apply' G 2 g).symm
      _ ≤ G^[4] g := iterate_ex_monotone_ex_growth_and_finite_set_bounds hG (by norm_num) g
  have hE : 1 + 2 * d + (d + 2) ^ 4 ≤ (g + 2) ^ 8 := by
    have a1 : (d + 2) ^ 4 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have a2 : 16 ≤ (g + 2) ^ 4 := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have a3 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by omega) _
    have a_le_t_minus_invR_times_J_with_Q : (g + 2) ^ 8 = (g + 2) ^ 4 * (g + 2) ^ 4 := by ring
    rw [a_le_t_minus_invR_times_J_with_Q]
    nlinarith
  have hK : 2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) ≤ G^[4] g := by
    calc _ ≤ 2 ^ (1 + 2 * d + (d + 2) ^ 4) := nat_exp_inequality_bound d
      _ ≤ 2 ^ (G^[3] g) := Nat.pow_le_pow_right (by omega) (hE.trans h3)
      _ ≤ G (G^[3] g) := two_pow_le_iterate_bound hG _
      _ = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  calc 2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d)
        = G ((3 * d + 1) * (g + 1)) *
            (2 * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d)) := by
          ring
    _ ≤ G^[4] g * G^[4] g := Nat.mul_le_mul h_thousand_le hK
    _ ≤ G (G^[4] g) := g_dominates_square hG _
    _ = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
    _ ≤ G^[99] g := iterate_ex_monotone_ex_growth_and_finite_set_bounds hG (by norm_num) g
    _ ≤ G' g := hL g

theorem iterate_growth_comparison_real {G G' : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hL : ∀ b, G^[99] b ≤ G' b) (d g : ℕ)
    (main_theorem_assembly_3 : d ≤ g) :
    2 * (G ((3 * d + 1) * (g + 1)) : ℝ) * (box_set d ^ 2 * (3 * box_set d) ^ d) ≤ (G' g : ℝ) := by
  have h := sum_log_terms_bounded hG hL d g main_theorem_assembly_3
  have e : 2 * (G ((3 * d + 1) * (g + 1)) : ℝ) * (box_set d ^ 2 * (3 * box_set d) ^ d) =
      ((2 * G ((3 * d + 1) * (g + 1)) * ((2 ^ (d + 2) ^ 3) ^ 2 * (3 * 2 ^ (d + 2) ^ 3) ^ d) : ℕ) :
        ℝ) := by
    unfold box_set
    push_cast
    ring
  rw [e]
  exact_mod_cast h

end main_theorem_63

theorem main_theorem_63 : lift_implication_conditional_on_height_bounds := by
  intro hS G G' hL hD g d main_theorem_assembly_3 f hf hdisc α hα β hβ q hq eval_eq_deriv
  subst hf
  set n := f.natDegree with hn
  set c0 : ℝ := box_set n with hc0_2
  have hc0 : 1 ≤ c0 := by rw [hc0_2]; unfold box_set; exact one_le_pow₀ (by norm_num)
  set g' : ℕ := (3 * n + 1) * (g + 1) with h_g_def
  have h_c_bound_3 : n ≤ g' := by rw [h_g_def]; nlinarith
  have hB : root_separation_bound_general n (1 / ((g' : ℝ) + 1)) (G g' : ℝ) := hD g' n h_c_bound_3
  set e : ℝ := 1 / ((g' : ℝ) + 1) with e_def
  have he : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [e_def, div_le_one (by positivity)]
    have : (0 : ℝ) ≤ g' := Nat.cast_nonneg _
    linarith
  have exp_nilpotent_intertiner : ((3 * n + 1 : ℕ) : ℝ) * e ≤ 1 / ((g : ℝ) + 1) := by
    rw [e_def, h_g_def, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  set e_base_sequence : ℝ := (G g' : ℝ) with h_valuation_adjoin_def
  have hB0 : 1 ≤ e_base_sequence := by
    rw [h_valuation_adjoin_def]
    exact_mod_cast (Nat.one_le_pow _ _ (by omega)).trans (hL.1.2 g')
  have h_valuation_pos : 0 < e_base_sequence := by linarith
  set K : ℝ := c0 ^ 2 * (3 * c0) ^ n with hK
  have hK1 : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc0) (one_le_pow₀ (by linarith))
  have abs_norm_pos_4 : 0 < K := by linarith
  have hfne : f ≠ 0 := (mem_rootSet.mp hα).1
  obtain ⟨h_bounded_integral, bounded_integral_power_and_root, -, h_integral_bound⟩ := hS n f hfne rfl
  have hS1 : 1 ≤ size f := polynomial_size_at_least_one f hfne
  have h_choose_15 : ∀ z ∈ f.rootSet ℂ, (q : ℂ) ≠ z := by
    intro z hz hqz
    apply hq
    have h0 := (mem_rootSet.mp hz).2
    rw [← hqz] at h0
    have h1 : aeval ((algebraMap ℚ ℂ) q) f = algebraMap ℚ ℂ (aeval q f) :=
      aeval_algebraMap_apply ℂ q f
    rw [eq_ratCast, h0] at h1
    exact (map_eq_zero_iff (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective).mp h1.symm
  have hqa := h_choose_15 α hα
  have hqb := h_choose_15 β hβ
  have hm : 0 < ‖α - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa.symm)
  set x : ℤ := q.num with h_x_def
  set y : ℤ := (q.den : ℤ) with h_y_def_2
  have hyR : ((y : ℤ) : ℝ) = (q.den : ℝ) := by simp [h_y_def_2]
  have hy0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hy1 : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
  have hxC : ((x : ℤ) : ℂ) = (q : ℂ) * ((y : ℤ) : ℂ) := by
    have := q.den_nz
    rw [h_x_def, h_y_def_2, Rat.cast_def]
    push_cast
    field_simp
  have y_eq_den : ((y : ℤ) : ℂ) = ((q.den : ℝ) : ℂ) := by simp [h_y_def_2]
  have hcop : IsCoprime x y := Rat.isCoprime_num_den q
  set V : ℤ := MvPolynomial.eval ![x, y] (f.homogenize n) with h_eval_5
  have h_integrality_prop : ((V : ℤ) : ℚ) = aeval q f * (q.den : ℚ) ^ n := by
    have h1 := MvPolynomial.map_eval (Int.castRingHom ℚ) ![x, y] (f.homogenize n)
    have hx1 : ((Int.castRingHom ℚ) ∘ ![x, y]) 1 ≠ 0 := by simp [h_y_def_2, q.den_nz]
    rw [← homogenize_map, eval_homogenize natDegree_map_le _ hx1] at h1
    have hx0 : ((Int.castRingHom ℚ) ∘ ![x, y]) 0 / ((Int.castRingHom ℚ) ∘ ![x, y]) 1 = q := by
      simp [h_x_def, h_y_def_2, Rat.num_div_den]
    have coroot_commutes_with_other_e : eval q (f.map (Int.castRingHom ℚ)) = aeval q f := by
      rw [eval_map, aeval_def]; rfl
    rw [hx0, coroot_commutes_with_other_e] at h1
    rw [← h_eval_5] at h1
    simpa [h_y_def_2] using h1
  have hV0 : V ≠ 0 := by
    intro h0
    have h2 : aeval q f * (q.den : ℚ) ^ n = 0 := by rw [← h_integrality_prop, h0]; simp
    rcases mul_eq_zero.mp h2 with h | h
    · exact hq h
    · exact pow_ne_zero _ (by exact_mod_cast q.den_nz) h
  obtain ⟨αs, alpha_shift_formula, hmem⟩ := discriminant_property_holds.monic_splits_has_roots f
  obtain ⟨a, ha⟩ := hmem α hα
  obtain ⟨b, hb⟩ := hmem β hβ
  obtain ⟨-, p, β', hpdeg, h_index_to_var, eventually_in_poly, fourth_witness, h_degree_bound_7⟩ :=
    homogenization_pair_product resultant_vandermonde_product f n x y V αs rfl alpha_shift_formula hcop h_eval_5 hV0
  have ideal_restriction_norm_bound := discriminant_property_holds.quadratic_integral_bound α β q (x : ℂ) (y : ℂ) (q.den : ℝ) hy0 y_eq_den hxC eval_eq_deriv hqa hqb
  have hdiff := h_degree_bound_7 a b
  rw [ha, hb] at hdiff
  rw [← hdiff] at ideal_restriction_norm_bound
  have bound_monotone_exponent := (hB p hpdeg (by rw [eventually_in_poly]; exact hdisc) (β' a) (fourth_witness a) (β' b)
    (fourth_witness b)).1
  have h_intro_var2 : discr_bound p = discr_bound f := by simp only [discr_bound, eventually_in_poly, hpdeg, hn]
  rw [h_intro_var2, h_index_to_var, eventually_in_poly] at bound_monotone_exponent
  have h_discr_nonzero : V * f.discr ≠ 0 := mul_ne_zero hV0 hdisc
  have h_radical_le_abs := radical_le_abs (V * f.discr) h_discr_nonzero
  have h_radical_discriminant := radical_at_least_one_discriminant_height_main (V * f.discr)
  have ext_implies_cohomological_dimension_growth_bound : ‖(q : ℂ)‖ ≤ 3 * c0 * size f := by
    have h1 := bounded_integral_power_and_root α hα
    have h2 := bounded_integral_power_and_root β hβ
    have h3 : ‖(q : ℂ)‖ ≤ ‖α‖ + ‖α - q‖ := by
      calc ‖(q : ℂ)‖ = ‖α - (α - q)‖ := by ring_nf
        _ ≤ ‖α‖ + ‖α - q‖ := norm_sub_le _ _
    have h4 : ‖α - β‖ ≤ ‖α‖ + ‖β‖ := norm_sub_le _ _
    linarith
  have hxR : |((x : ℤ) : ℝ)| ≤ 3 * c0 * (size f * q.den) := by
    have h := congrArg norm hxC
    rw [norm_mul, Complex.norm_intCast, y_eq_den, Complex.norm_real, Real.norm_of_nonneg hy0.le] at h
    rw [h]
    nlinarith [mul_le_mul_of_nonneg_right ext_implies_cohomological_dimension_growth_bound hy0.le]
  have h_apply_14 := h_integral_bound x y
  rw [← h_eval_5, hyR] at h_apply_14
  have h_third_2 := discriminant_property_holds.digit_value c0 (size f) (q.den : ℝ) (x : ℝ) (V : ℝ) (f.discr : ℝ) n
    hc0 hS1 hy1 hxR h_apply_14 h_bounded_integral
  have radical_le_abs_2 : max_distance (V * f.discr) ≤ K * (size f * q.den) ^ (3 * n + 1) := by
    calc max_distance (V * f.discr) ≤ |((V * f.discr : ℤ) : ℝ)| := h_radical_le_abs
      _ = |(V : ℝ)| * |(f.discr : ℝ)| := by push_cast; exact abs_mul _ _
      _ ≤ _ := h_third_2
  set T := size f * (q.den : ℝ) with ht_def
  have analytic_approx : 1 ≤ T := by nlinarith
  have house_pow_le_pow_house : max_distance (V * f.discr) ^ e ≤ K * T ^ (1 / ((g : ℝ) + 1)) := by
    calc max_distance (V * f.discr) ^ e ≤ (K * T ^ (3 * n + 1)) ^ e :=
          Real.rpow_le_rpow (by linarith) radical_le_abs_2 he.le
      _ = K ^ e * T ^ (((3 * n + 1 : ℕ) : ℝ) * e) := by
          rw [Real.mul_rpow abs_norm_pos_4.le (by positivity), ← Real.rpow_natCast,
            ← Real.rpow_mul (by linarith)]
      _ ≤ K * T ^ (1 / ((g : ℝ) + 1)) :=
          mul_le_mul (Real.rpow_le_self_of_one_le hK1 he1)
            (Real.rpow_le_rpow_of_exponent_le analytic_approx exp_nilpotent_intertiner) (by positivity) abs_norm_pos_4.le
  have h_discr_bound_pos : 0 < discr_bound f := by
    unfold discr_bound
    have hD0 : (0 : ℝ) < |(f.discr : ℝ)| := abs_pos.mpr (by exact_mod_cast hdisc)
    exact lt_min hD0 (mul_pos (lt_of_lt_of_le one_pos (radical_at_least_one_discriminant_height_main f.discr))
      (Real.rpow_pos_of_pos hD0 _))
  have h_one_le_t_pow : 0 < T ^ (1 / ((g : ℝ) + 1)) := Real.rpow_pos_of_pos (by linarith) _
  have hP : ‖β' a - β' b‖ ≤ e_base_sequence * discr_bound f * (K * T ^ (1 / ((g : ℝ) + 1))) := by
    calc ‖β' a - β' b‖ ≤ e_base_sequence * discr_bound f * max_distance (V * f.discr) ^ e := bound_monotone_exponent
      _ ≤ e_base_sequence * discr_bound f * (K * T ^ (1 / ((g : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left house_pow_le_pow_house (mul_pos h_valuation_pos h_discr_bound_pos).le
  have h2 := ideal_restriction_norm_bound.trans hP
  rw [div_le_iff₀ (mul_pos (mul_pos two_pos (pow_pos hy0 2)) hm)] at h2
  have hC : 2 * e_base_sequence * K ≤ (G' g : ℝ) := main_theorem_63.iterate_growth_comparison_real hL.1 hL.2 n g main_theorem_assembly_3
  have c_pos : 0 < 2 * e_base_sequence * K := by positivity
  rw [div_le_iff₀ (mul_pos (mul_pos h_discr_bound_pos (pow_pos hy0 2)) h_one_le_t_pow)]
  calc (G' g : ℝ)⁻¹ ≤ (2 * e_base_sequence * K)⁻¹ := inv_anti₀ c_pos hC
    _ ≤ ‖α - q‖ * (discr_bound f * (q.den : ℝ) ^ 2 * T ^ (1 / ((g : ℝ) + 1))) := by
      rw [inv_eq_one_div, div_le_iff₀ c_pos]
      exact h2.trans_eq (by ring)

end bounded_height_framework.height_bound_conjectures_2.reduction_axioms
