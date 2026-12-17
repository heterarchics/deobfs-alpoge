module
public import Proofs.algebraic_height_bounds_4
public import Proofs.embedding_height_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open NumberField Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding

private theorem exp_le_three_pow_bounded_polynomial_height (k : ℕ) : Real.exp k ≤ 3 ^ k := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le
    (Real.exp_one_lt_d9.le.trans (by norm_num)) k

private theorem comp_linear_preserves_nat_degree {p : ℚ[X]} {r : ℚ} (hr : r ≠ 0) :
    (p.comp (C r * X)).natDegree = p.natDegree := by
  rw [natDegree_comp, natDegree_C_mul_X r hr, mul_one]

private theorem height_bound_integer_minpoly (g : ℕ) {F : Type} [Field F] [NumberField F]
    (α : F) (hd : finrank ℚ F ≤ g) (hh : ht α ≤ g) :
    ∃ (f : ℤ[X]) (c : ℚ), c ≠ 0 ∧ f.natDegree ≤ g ∧
      (∀ k, |f.coeff k| ≤
        (((3 ^ (g * g) * 3 ^ (g * g)) ^ g * 2 ^ g * (3 ^ (g * g)) ^ g : ℕ) : ℤ)) ∧
      f.map (Int.castRingHom ℚ) = C c * minpoly ℚ α := by
  set N : ℕ := 3 ^ (g * g) with hN
  have finrank_pos_3 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (by norm_num)
  have nonvanishing_log_representation : Height.logHeight₁ α ≤ (g * g : ℕ) := by
    have h₁ : Height.logHeight₁ α ≤ g * finrank ℚ F := (div_le_iff₀ finrank_pos_3).1 hh
    have h₂ : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast hd
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) g]
  have exp_nilpotent_intertiner : Real.exp (Height.logHeight₁ α) ≤ N := by
    refine (Real.exp_le_exp.2 nonvanishing_log_representation).trans ?_
    rw [hN]
    exact_mod_cast exp_le_three_pow_bounded_polynomial_height (g * g)
  have hH : Height.mulHeight₁ α ≤ N := by
    rwa [Height.logHeight₁_eq_log_mulHeight₁, Real.exp_log (Height.mulHeight₁_pos α)] at exp_nilpotent_intertiner
  have h_alpha_exists (φ : F →+* ℂ) : ‖φ α‖ ≤ N := by
    have h := main_result_embedding_height_bound F φ α
    rw [ht, mul_div_cancel₀ _ finrank_pos_3.ne'] at h
    calc ‖φ α‖ ≤ max 1 ‖φ α‖ := le_max_right _ _
      _ = Real.exp (Real.log (max 1 ‖φ α‖)) :=
        (Real.exp_log (lt_max_of_lt_left one_pos)).symm
      _ ≤ N := (Real.exp_le_exp.2 h).trans exp_nilpotent_intertiner
  obtain ⟨n, quadratic_form_real_part_nonnegativity, nat_le_mul_height_2, hint⟩ := NumberField.exists_nat_le_mulHeight₁ α
  have hnN : n ≤ N := by exact_mod_cast nat_le_mul_height_2.trans hH
  set β : F := n * α with hβ
  have phi_ne_zero (φ : F →+* ℂ) : ‖φ β‖ ≤ ((N * N : ℕ) : ℝ) := by
    rw [hβ, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    push_cast
    exact mul_le_mul (by exact_mod_cast hnN) (h_alpha_exists φ) (norm_nonneg _) (by positivity)
  have h_minpoly_map : minpoly ℚ β = (minpoly ℤ β).map (Int.castRingHom ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint, algebraMap_int_eq]
  have h_deg_le : (minpoly ℤ β).natDegree ≤ g := by
    have h := minpoly.natDegree_le (A := ℚ) β
    rw [h_minpoly_map, (minpoly.monic hint).natDegree_map] at h
    exact h.trans hd
  have h_one_le_nn : (1 : ℝ) ≤ ((N * N : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  have hcoeff (k : ℕ) : |(minpoly ℤ β).coeff k| ≤ (((N * N) ^ g * 2 ^ g : ℕ) : ℤ) := by
    have h := NumberField.Embeddings.coeff_bdd_of_norm_le (A := ℂ) phi_ne_zero k
    rw [h_minpoly_map, coeff_map, max_eq_left h_one_le_nn] at h
    have h₀ : ‖((Int.castRingHom ℚ) ((minpoly ℤ β).coeff k) : ℚ)‖ =
        (|(minpoly ℤ β).coeff k| : ℝ) := by
      simp [Int.norm_eq_abs]
    have h₁ : ((N * N : ℕ) : ℝ) ^ finrank ℚ F ≤ ((N * N : ℕ) : ℝ) ^ g :=
      pow_le_pow_right₀ h_one_le_nn hd
    have h₂ : ((finrank ℚ F).choose (finrank ℚ F / 2) : ℝ) ≤ 2 ^ g := by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hd)
    have h₃ : (|(minpoly ℤ β).coeff k| : ℝ) ≤ ((N * N : ℕ) : ℝ) ^ g * 2 ^ g :=
      h₀ ▸ h.trans (mul_le_mul h₁ h₂ (by positivity) (by positivity))
    exact_mod_cast h₃
  have h_all_integral : IsIntegral ℚ α := .of_finite ℚ α
  have product_in_ideal_2 : IsIntegral ℚ β := .of_finite ℚ β
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast quadratic_form_real_part_nonnegativity
  set p : ℚ[X] := (minpoly ℚ β).comp (C (n : ℚ) * X) with hp
  have hp0 : p ≠ 0 := by
    rw [hp, Ne, comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hnq)]
    exact minpoly.ne_zero product_in_ideal_2
  have hpα : aeval α p = 0 := by
    rw [hp, aeval_comp, map_mul, aeval_C, aeval_X, eq_ratCast, Rat.cast_natCast, ← hβ,
      minpoly.aeval]
  have hαβ : (minpoly ℚ β).natDegree ≤ (minpoly ℚ α).natDegree := by
    have zero_character_bounded_denominator : (minpoly ℚ α).comp (C (n : ℚ)⁻¹ * X) ≠ 0 := by
      rw [Ne, comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hnq))]
      exact minpoly.ne_zero h_all_integral
    have coeff_zero_cond : aeval β ((minpoly ℚ α).comp (C (n : ℚ)⁻¹ * X)) = 0 := by
      have hn' : (n : F) ≠ 0 := by exact_mod_cast quadratic_form_real_part_nonnegativity
      rw [aeval_comp, map_mul, aeval_C, aeval_X, eq_ratCast, Rat.cast_inv, Rat.cast_natCast, hβ,
        inv_mul_cancel_left₀ hn', minpoly.aeval]
    have h := natDegree_le_of_dvd (minpoly.dvd ℚ β coeff_zero_cond) zero_character_bounded_denominator
    rwa [comp_linear_preserves_nat_degree (inv_ne_zero hnq)] at h
  have pair_eq_p : p = C p.leadingCoeff * minpoly ℚ α :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic h_all_integral)
      (minpoly.dvd ℚ α hpα) (by rw [hp, comp_linear_preserves_nat_degree hnq]; exact hαβ)
  refine ⟨(minpoly ℤ β).comp (C (n : ℤ) * X), p.leadingCoeff, leadingCoeff_ne_zero.2 hp0, ?_,
    fun k => ?_, ?_⟩
  · rw [natDegree_comp, natDegree_C_mul_X _ (by exact_mod_cast quadratic_form_real_part_nonnegativity), mul_one]
    exact h_deg_le
  · rw [comp_C_mul_X_coeff, abs_mul, abs_pow, Nat.abs_cast]
    rcases le_or_gt k (minpoly ℤ β).natDegree with hk | hk
    · have hnk : ((n ^ k : ℕ) : ℤ) ≤ ((N ^ g : ℕ) : ℤ) := by
        exact_mod_cast (Nat.pow_le_pow_left hnN k).trans
          (Nat.pow_le_pow_right hN1 (hk.trans h_deg_le))
      push_cast at hnk hcoeff ⊢
      exact mul_le_mul (hcoeff k) hnk (by positivity) (by positivity)
    · rw [coeff_eq_zero_of_natDegree_lt hk, abs_zero, zero_mul]
      positivity
  · rw [Polynomial.map_comp, ← h_minpoly_map, Polynomial.map_mul, map_C, map_X, eq_intCast,
      Int.cast_natCast, ← hp, ← pair_eq_p]

theorem lift_implies_height_bounded_minpoly_instance : lift_implies_height_bounded_minpoly := by
  intro G G' hL g F _ _ α hd hh
  obtain ⟨f, c, hc, total_coeff_degree, hcoeff, is_unit_preserved_under_ring_map⟩ := height_bound_integer_minpoly g α hd hh
  have hG := hL.1
  have h3 : 3 ≤ G^[2] g := le_trans (by norm_num) (hG.thousand_le_double_iterate g)
  have hgg : g * g ≤ G^[1] g := hG.entropy_subadditive (hG.le_iterate_self 0 g) (hG.le_iterate_self 0 g)
  have hN : 3 ^ (g * g) ≤ G^[3] g := hG.two_pow_q_le_C h3 (hG.up hgg (by norm_num))
  have hNN : 3 ^ (g * g) * 3 ^ (g * g) ≤ G^[4] g := hG.entropy_subadditive hN hN
  have hA : (3 ^ (g * g) * 3 ^ (g * g)) ^ g ≤ G^[5] g := hG.two_pow_q_le_C hNN (hG.le_iterate_self 4 g)
  have h2 : 2 ^ g ≤ G^[5] g := hG.up (hG.two_pow_leq_growth (hG.le_iterate_self 0 g)) (by norm_num)
  have hB : (3 ^ (g * g)) ^ g ≤ G^[6] g :=
    hG.up (hG.two_pow_q_le_C hN (hG.le_iterate_self 3 g)) (by norm_num)
  have hM := hL.le (hG.entropy_subadditive (hG.entropy_subadditive hA h2) hB) (by norm_num)
  refine ⟨f, c, hc, ⟨total_coeff_degree.trans (hL.le (hG.le_iterate_self 0 g) (by norm_num)), fun k => ?_⟩, is_unit_preserved_under_ring_map⟩
  exact (hcoeff k).trans (by exact_mod_cast hM)

end valuation_height_bounds_4.algebraic_height_bounds
