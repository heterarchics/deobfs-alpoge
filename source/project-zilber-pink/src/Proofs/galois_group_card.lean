module
public import Proofs.galois_approximation_props
public import Proofs.galois_prime_sum_bound
public import Proofs.prime_weighted_sum_bound_2
public import Proofs.splitting_density_formula

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation

open Real Filter

theorem galois_group_card_eq_aut_card {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : main_construction_data_additive_combinatorics_sieve L) :
    (Fintype.card w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
  have h1 := Module.finrank_eq_card_basis w.ω
  rw [NumberField.RingOfIntegers.rank] at h1
  have h2 := IsGalois.card_aut_eq_finrank ℚ L
  rw [Fintype.card_eq_nat_card (α := L ≃ₐ[ℚ] L), h2, ← h1]

theorem galois_is_galois_instance (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : main_theorem_statement_additive_combinatorics_sieve L := by
  unfold main_theorem_statement_additive_combinatorics_sieve sieve_inequality_with_initial_segment
  intro hW hH h_span_ideal hC hR h_aux_construction_prop δ hδ hδ2
  obtain ⟨c, c', c_i_in_E, cH, hc, C, analytic_bound⟩ := prime_sum_log_inequality_field_galois_approximation L hH h_span_ideal hC hR h_aux_construction_prop
  obtain ⟨A, hA1, hP⟩ := exists_log_bound_for_prime_enumeration L hW c c' c_i_in_E cH hc
  refine ⟨(A : ℝ), by exact_mod_cast hA1, fun B => ?_⟩
  obtain ⟨D, hD⟩ := hP ⌈B⌉₊
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 hD
  have hb : 0 < 1 / 2 - δ := by linarith
  have nonvanishing_log_representation := (isLittleO_log_rpow_rpow_atTop ((2 * c + 8 : ℕ) : ℝ) hb).bound one_pos
  have h12 := (tendsto_rpow_atTop hb).eventually_ge_atTop 12
  have h_pow_pos_5 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop
    ((2 : ℝ) ^ (2 * A - 1))
  refine ⟨|C| * |D| ^ (2 * c + 8) + 24 * (8 * ⌈B⌉₊ + 10), ?_⟩
  filter_upwards [nonvanishing_log_representation, h12, h_pow_pos_5, eventually_ge_atTop (max (Real.exp 1) ((m₀ : ℝ) ^ 2)),
    eventually_ge_atTop (4 : ℝ)] with x hxl hx12 h_sq_pow_bound hx h_x_le_shift
  intro q hq h_coeff_bounded h_choose_property σ
  have he1 : Real.exp 1 ≤ x := le_trans (le_max_left _ _) hx
  have h_m0_sq_le_x : (m₀ : ℝ) ^ 2 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp zero_le_one) he1
  have hx0 : 0 < x := by linarith
  have h_log_lower_bound_3 : 1 ≤ log x := by rw [Real.le_log_iff_exp_le hx0]; exact he1
  have hs0 : 0 ≤ √x := sqrt_nonneg x
  have hs1 : 1 ≤ √x := one_le_sqrt.mpr hx1
  have hxx : √x * √x = x := mul_self_sqrt hx0.le
  have hsr : √x = x ^ (1 / 2 : ℝ) := sqrt_eq_rpow x
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈√x⌉₊ := ⟨_, rfl⟩
  have P_holds_for_algebra_map : √x ≤ m := hm ▸ Nat.le_ceil _
  have hms : (m : ℝ) < √x + 1 := hm ▸ Nat.ceil_lt_add_one hs0
  have hm0 : (0 : ℝ) < m := by linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have pfaffian_as_determinant_of_submatrix : 2 ≤ √x := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt h_x_le_shift
  have h_deriv_on_ratfunc : (m : ℝ) ≤ x := by nlinarith
  have approx_bounds : (m : ℝ) ≤ 2 * √x := by linarith
  have h_x_le_m_sq : x ≤ (m : ℝ) ^ 2 := by nlinarith
  have find_min_le : m₀ ≤ m := by
    have h : (m₀ : ℝ) ≤ √x := by
      rw [← sqrt_sq (Nat.cast_nonneg m₀)]
      exact sqrt_le_sqrt h_m0_sq_le_x
    exact_mod_cast h.trans P_holds_for_algebra_map
  have hqp : q.Prime := hq.1
  let q₀ : Nat.Primes := ⟨q, hqp⟩
  have hq₀ : ((q₀ : ℕ) : ℝ) = (q : ℝ) := rfl
  have norm_inv_two_rat_le_one : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
  have zero_character_bounded_denominator : (0 : ℝ) ≤ q := by linarith
  have hxA : x ^ (A : ℝ) = √x ^ (2 * A) := by
    rw [Real.rpow_natCast, pow_mul, sq_sqrt hx0.le]
  have hlo : (m : ℝ) ^ (2 * A - 1) ≤ q₀ := by
    rw [hq₀]
    refine le_trans ?_ (le_trans (le_of_eq hxA.symm) h_coeff_bounded)
    have hA' : 2 * A = (2 * A - 1) + 1 := by omega
    calc (m : ℝ) ^ (2 * A - 1) ≤ (2 * √x) ^ (2 * A - 1) := pow_le_pow_left₀ hm0.le approx_bounds _
      _ = (2 : ℝ) ^ (2 * A - 1) * √x ^ (2 * A - 1) := mul_pow _ _ _
      _ ≤ √x * √x ^ (2 * A - 1) :=
          mul_le_mul_of_nonneg_right (hsr ▸ h_sq_pow_bound) (pow_nonneg hs0 _)
      _ = √x ^ (2 * A) := by rw [← pow_succ', ← hA']
  have hxB : x ^ B ≤ (m : ℝ) ^ (2 * ⌈B⌉₊) := by
    calc x ^ B ≤ x ^ ((⌈B⌉₊ : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil B)
      _ = x ^ ⌈B⌉₊ := Real.rpow_natCast _ _
      _ ≤ ((m : ℝ) ^ 2) ^ ⌈B⌉₊ := pow_le_pow_left₀ hx0.le h_x_le_m_sq _
      _ = (m : ℝ) ^ (2 * ⌈B⌉₊) := (pow_mul _ _ _).symm
  have hhi : (q₀ : ℝ) ≤ (m : ℝ) ^ (2 * ⌈B⌉₊) := by rw [hq₀]; exact h_choose_property.trans hxB
  obtain ⟨w, P, h_bound_42⟩ := hm₀ m find_min_le q₀ hq hlo hhi
  have hw1 : (q : ℝ) * (1 - 6 / (m : ℝ)) ≤ Real.exp (P.Lp * P.g.η) := P.exp_bounds.1
  have exists_lift_with_decomposition : Real.exp (P.Lp * P.g.η) ≤ (q : ℝ) * (1 - 4 / (m : ℝ)) := P.exp_bounds.2
  have hxd : x * x ^ (-δ) = x ^ (1 / 2 - δ) * √x := by
    rw [hsr, ← rpow_add hx0, show (1 : ℝ) / 2 - δ + 1 / 2 = 1 + -δ by ring, rpow_add hx0, rpow_one]
  have reduction_coordinate_height_dichotomy : (q : ℝ) * (1 - 6 / (m : ℝ)) * (m : ℝ) ^ 2 = q * ((m : ℝ) ^ 2 - 6 * m) := by
    field_simp
  have h4 : (q : ℝ) * (1 - 4 / (m : ℝ)) * (m : ℝ) ^ 2 = q * ((m : ℝ) ^ 2 - 4 * m) := by
    field_simp
  have h_m_sq_bound_2 : ((m : ℝ) - √x) * ((m : ℝ) + √x) ≤ 1 * ((m : ℝ) + √x) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have exp_inv_level_two : (m : ℝ) ^ 2 - 4 * m ≤ x := by nlinarith
  have h_one_le_pow_19 : x - x * x ^ (-δ) ≤ (m : ℝ) ^ 2 - 6 * m := by
    rw [hxd]
    have power_sum_bound : 12 * √x ≤ x ^ (1 / 2 - δ) * √x := mul_le_mul_of_nonneg_right hx12 hs0
    linarith
  have h_qx_sq_bound : ((q : ℝ) * x) ^ 2 ≤ ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg zero_character_bounded_denominator hx0.le) (mul_le_mul_of_nonneg_left h_x_le_m_sq zero_character_bounded_denominator) 2
  refine ⟨((q : ℝ) * (m : ℝ) ^ 2) ^ 2, h_qx_sq_bound, Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2, ?_, ?_, ?_⟩
  · calc (q : ℝ) * x * (1 - x ^ (-δ)) = q * (x - x * x ^ (-δ)) := by ring
      _ ≤ q * ((m : ℝ) ^ 2 - 6 * m) := mul_le_mul_of_nonneg_left h_one_le_pow_19 zero_character_bounded_denominator
      _ = (q : ℝ) * (1 - 6 / (m : ℝ)) * (m : ℝ) ^ 2 := reduction_coordinate_height_dichotomy.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)
  · calc Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 ≤ (q : ℝ) * (1 - 4 / (m : ℝ)) * (m : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right exists_lift_with_decomposition (sq_nonneg _)
      _ = q * ((m : ℝ) ^ 2 - 4 * m) := h4
      _ ≤ q * x := mul_le_mul_of_nonneg_left exp_inv_level_two zero_character_bounded_denominator
  have h_approx_cond_3 : ∀ p, 0 ≤ arith_frob_density L σ p ∧ arith_frob_density L σ p ≤ 1 := fun p =>
    ⟨(additive_combinatorics_sieve.galois_sum_multiplicative L).1 σ p,
      le_trans (Finset.single_le_sum (fun c _ => (additive_combinatorics_sieve.galois_sum_multiplicative L).1 c p) (Finset.mem_univ σ))
        ((additive_combinatorics_sieve.galois_sum_multiplicative L).2.1 p)⟩
  have jac_det_field : 1 ≤ ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) * (m : ℝ) ^ 2 := by
      calc (1 : ℝ) ≤ 2 * 1 := by norm_num
        _ ≤ (q : ℝ) * (m : ℝ) ^ 2 := mul_le_mul norm_inv_two_rat_le_one (one_le_pow₀ hm1) zero_le_one zero_character_bounded_denominator
    exact one_le_pow₀ h1
  have homogeneous_component_preserved_under_move := prime_weighted_sum_approximation_bound (x' := Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2) h_approx_cond_3 hx1 P_holds_for_algebra_map hms jac_det_field
  have hat : ∑ p ∈ Finset.Iic ⌊((q : ℝ) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, arith_frob_density L σ p * Real.log p *
          (integrated_cutoff_function ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            integrated_cutoff_function (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 / (Fintype.card w.D : ℝ) * Real.log q + C * P.ℓ ^ (2 * c + 8) / m := analytic_bound w m q₀ P σ
  rw [galois_group_card_eq_aut_card w] at hat
  have height_bound_9 : 2 ≤ P.ℓ := P.ell_ge_two
  have pow_nonneg_2 : 0 ≤ P.ℓ ^ (2 * c + 8) := pow_nonneg (by linarith) _
  have h_coeff_bound_10 : P.ℓ ≤ |D| * log x :=
    h_bound_42.trans (mul_le_mul (le_abs_self D) (log_le_log hm0 h_deriv_on_ratfunc) (log_nonneg hm1) (abs_nonneg D))
  have hL : log x ^ (2 * c + 8) ≤ x ^ (1 / 2 - δ) := by
    have rank_subset_le : 0 ≤ log x := by linarith
    rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (pow_nonneg rank_subset_le _), abs_of_nonneg (rpow_nonneg hx0.le _)] at hxl
    exact hxl
  have house_pow_le_pow_house : P.ℓ ^ (2 * c + 8) ≤ |D| ^ (2 * c + 8) * x ^ (1 / 2 - δ) := by
    calc P.ℓ ^ (2 * c + 8) ≤ (|D| * log x) ^ (2 * c + 8) := pow_le_pow_left₀ (by linarith) h_coeff_bound_10 _
      _ = |D| ^ (2 * c + 8) * log x ^ (2 * c + 8) := mul_pow _ _ _
      _ ≤ |D| ^ (2 * c + 8) * x ^ (1 / 2 - δ) := mul_le_mul_of_nonneg_left hL (by positivity)
  have hsplit : ∀ a : ℝ, a * x ^ (1 / 2 - δ) / √x = a * x ^ (-δ) := by
    intro a
    rw [hsr, mul_div_assoc, ← rpow_sub hx0, show (1 : ℝ) / 2 - δ - 1 / 2 = -δ by ring]
  have h_derivation_4 : 0 < √x := by linarith
  have fourier_parity : C * P.ℓ ^ (2 * c + 8) / m ≤ |C| * |D| ^ (2 * c + 8) * x ^ (-δ) := by
    calc C * P.ℓ ^ (2 * c + 8) / m ≤ |C| * P.ℓ ^ (2 * c + 8) / √x :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) pow_nonneg_2) hm0.le).trans
            (div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg C) pow_nonneg_2) h_derivation_4 P_holds_for_algebra_map)
      _ ≤ |C| * (|D| ^ (2 * c + 8) * x ^ (1 / 2 - δ)) / √x := by gcongr
      _ = |C| * |D| ^ (2 * c + 8) * x ^ (-δ) := by rw [← mul_assoc, hsplit]
  have hqm : (q : ℝ) ≤ (m : ℝ) ^ (2 * ⌈B⌉₊) := h_choose_property.trans hxB
  have h_l_ne_zero_2 : log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ (4 * ⌈B⌉₊ + 4) * log x := by
    have h_le_to_nat : ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ (m : ℝ) ^ (4 * ⌈B⌉₊ + 4) := by
      calc ((q : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ ((m : ℝ) ^ (2 * ⌈B⌉₊) * (m : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hqm (sq_nonneg _)) 2
        _ = (m : ℝ) ^ (4 * ⌈B⌉₊ + 4) := by ring
    calc log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ log ((m : ℝ) ^ (4 * ⌈B⌉₊ + 4)) :=
          log_le_log (by linarith) h_le_to_nat
      _ = (4 * ⌈B⌉₊ + 4) * log m := by rw [Real.log_pow]; push_cast; ring
      _ ≤ (4 * ⌈B⌉₊ + 4) * log x := mul_le_mul_of_nonneg_left (log_le_log hm0 h_deriv_on_ratfunc) (by positivity)
  have h_main_goal : log x ≤ x ^ (1 / 2 - δ) := (le_self_pow₀ h_log_lower_bound_3 (by omega)).trans hL
  have implies_euclidean_plane : 24 * (2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
      24 * (8 * ⌈B⌉₊ + 10) * x ^ (-δ) := by
    calc 24 * (2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2) / √x ≤
          24 * (8 * ⌈B⌉₊ + 10) * x ^ (1 / 2 - δ) / √x := by
          refine div_le_div_of_nonneg_right ?_ hs0
          have hB0 : (0 : ℝ) ≤ ⌈B⌉₊ := Nat.cast_nonneg _
          have hb' : (8 * (⌈B⌉₊ : ℝ) + 10) * log x = 2 * ((4 * ⌈B⌉₊ + 4) * log x) + 2 * log x := by ring
          have ha : 2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2 ≤ (8 * (⌈B⌉₊ : ℝ) + 10) * log x := by
            rw [hb']
            linarith
          have hb2 : (8 * (⌈B⌉₊ : ℝ) + 10) * log x ≤ (8 * (⌈B⌉₊ : ℝ) + 10) * x ^ (1 / 2 - δ) :=
            mul_le_mul_of_nonneg_left h_main_goal (by positivity)
          calc 24 * (2 * log (((q : ℝ) * (m : ℝ) ^ 2) ^ 2) + 2) ≤
                24 * ((8 * (⌈B⌉₊ : ℝ) + 10) * x ^ (1 / 2 - δ)) := by linarith
            _ = 24 * (8 * ⌈B⌉₊ + 10) * x ^ (1 / 2 - δ) := by ring
      _ = 24 * (8 * ⌈B⌉₊ + 10) * x ^ (-δ) := hsplit _
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
