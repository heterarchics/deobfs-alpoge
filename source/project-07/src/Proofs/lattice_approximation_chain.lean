module
public import Proofs.mixed_partial_deriv
public import Proofs.diophantine_counting_bound_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
namespace diophantine_approximation_bounds_5
open MvPolynomial

theorem root_power_identities (M : ℝ) (n : ℕ) (hM : 1 ≤ M) (hn : 1 ≤ n) :
    1 ≤ M ^ (1 / (48 * n : ℝ)) ∧ M ^ (1 / (48 * n : ℝ)) ≤ (M ^ (1 / (48 * n : ℝ))) ^ n ∧
      M = ((M ^ (1 / (48 * n : ℝ))) ^ n) ^ 48 ∧
      ∀ j : ℕ, (M ^ j) ^ (1 / (48 * n : ℝ)) = (M ^ (1 / (48 * n : ℝ))) ^ j := by
  have omega1_relation : 0 ≤ M := by linarith
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 1 ≤ M ^ (1 / (48 * n : ℝ)) := Real.one_le_rpow hM (by positivity)
  refine ⟨hr, ?_, ?_, fun j => ?_⟩
  · calc M ^ (1 / (48 * n : ℝ)) = (M ^ (1 / (48 * n : ℝ))) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hr hn
  · rw [← pow_mul, ← Real.rpow_natCast (M ^ _) (n * 48), ← Real.rpow_mul omega1_relation]
    have h : (1 / (48 * n : ℝ)) * ((n * 48 : ℕ) : ℝ) = 1 := by
      push_cast
      field_simp
    rw [h, Real.rpow_one]
  · rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul omega1_relation, ← Real.rpow_mul omega1_relation,
      mul_comm]

theorem lattice_point_height_bound (a κ B : ℝ) (z : ℤ × ℤ) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ 1 / 4) (hB : 1 ≤ B)
    (h1 : B ≤ (z.2 : ℝ)) (h2 : (z.2 : ℝ) ≤ 2 * B) (h3 : |(z.1 : ℝ) - a * z.2| ≤ κ * z.2) :
    S_bound z ≤ (2 * |a| + 4) * B := by
  have boolean_component_weight : 0 ≤ (z.2 : ℝ) := by linarith
  have hu : |(z.1 : ℝ)| ≤ |(z.1 : ℝ) - a * z.2| + |a| * z.2 := by
    calc |(z.1 : ℝ)| = |((z.1 : ℝ) - a * z.2) + a * z.2| := by ring_nf
      _ ≤ |(z.1 : ℝ) - a * z.2| + |a * z.2| := abs_add_le _ _
      _ = |(z.1 : ℝ) - a * z.2| + |a| * z.2 := by rw [abs_mul, abs_of_nonneg boolean_component_weight]
  have ha : 0 ≤ |a| := abs_nonneg a
  unfold S_bound
  rw [abs_of_nonneg boolean_component_weight]
  nlinarith

theorem val_mul_multiplicative (g h : lie_adjoint_and_bilinear_forms) (z : ℤ × ℤ) : val (g * h) z = val g z * val h z := by
  simp [val, ev]

theorem mem_approximate_power_region_iff (a κ c : ℝ) (z : ℤ × ℤ) :
    ((z.1 : ℚ), (z.2 : ℚ)) ∈ approximate_power_region 1 a κ c ↔
      |(z.1 : ℝ) - a * z.2| ≤ κ * z.2 ∧ c < (z.2 : ℝ) := by
  simp [approximate_power_region]

end diophantine_approximation_bounds_5

open diophantine_approximation_bounds_5 in
theorem final_implication_chain_instance : final_implication_chain_hilbert_irreducibility_main := by
  intro h_intro_52 h_intro_var_29 h_intro_13 h_size_param mid_bound f k a b ha total_coeff_degree hk commute_bound
  obtain ⟨F, a', b', block_sign_matrix, hF, hsupp, htop, -⟩ := id commute_bound
  set n : ℕ := (4 * k + 2) * k with hn
  have hn1 : 1 ≤ n := by rw [hn]; nlinarith
  set ε : ℝ := 1 / (48 * n : ℝ) with h_epsilon_def
  have hε : 0 < ε := by positivity
  obtain ⟨H₁, C₁, hH₁, hC₁, hchain⟩ := h_intro_52 f ε hε
  obtain ⟨H₂, obtain_pair_2, hH₂, infinite_place_coefficient_data, c₀, h_second_component_4, hc₀, hsize⟩ := h_size_param f k a b ε hk hε commute_bound
  have hd : 0 < |a' - a| := abs_pos.mpr (sub_ne_zero.mpr block_sign_matrix)
  set κ : ℝ := min infinite_place_coefficient_data (min (1 / 4) (|a' - a| / 4)) with kappa_def_2
  have hκ : 0 < κ := lt_min h_second_component_4 (lt_min (by norm_num) (by positivity))
  have h_kappa_le : κ ≤ infinite_place_coefficient_data := min_le_left _ _
  have hκ₁ : κ ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  have h_kappa_eq_sum : κ ≤ |a' - a| / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  set c : ℝ := max c₀ 1 with h_c_def_2
  set algebraic_height_bounds_3 : ℝ := max obtain_pair_2 1 with algebraic_element
  have one_le_alg_elem : 1 ≤ algebraic_height_bounds_3 := le_max_right _ _
  set A₀ : ℝ := (|a'| + 1) / |a' - a| * C₁ with hA₀
  have h_abs_a0_mul_height : 0 ≤ A₀ := by positivity
  set c₂ : ℝ := 2 * |a| + 4 with hc₂
  have c2_pos : 0 < c₂ := by positivity
  set D₀ : ℝ := (c₂ * algebraic_height_bounds_3) ^ ε with h_eventually_2
  have h_common_denom : 0 ≤ D₀ := by positivity
  set Γ : ℝ := (A₀ * c₂ * D₀) ^ (k - 2) with hΓ
  obtain ⟨integral_valuation_lift, h_factorization_8⟩ := fiber_card F k a b a' b' κ algebraic_height_bounds_3 Γ hk ha total_coeff_degree block_sign_matrix hκ hκ₁ h_kappa_eq_sum hsupp htop mid_bound h_intro_13
  have hsub : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ approximate_power_region 1 a κ c →
      ((z.1 : ℚ), (z.2 : ℚ)) ∈ approximate_power_region 1 a infinite_place_coefficient_data c₀ := by
    intro z hz
    rw [mem_approximate_power_region_iff] at hz ⊢
    have boolean_component_weight : 0 ≤ (z.2 : ℝ) := by linarith [le_max_right c₀ 1, hz.2]
    exact ⟨le_trans hz.1 (mul_le_mul_of_nonneg_right h_kappa_le boolean_component_weight),
      lt_of_le_of_lt (le_max_left _ _) hz.2⟩
  refine ⟨κ, c, hκ, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  refine h_intro_var_29 f (H₁ * H₂) (approximate_power_region 1 a κ c) (1 / 8) (max algebraic_height_bounds_3 (2 * max integral_valuation_lift 0)) ((4 * k + 2 : ℕ) : ℝ)
    (mul_ne_zero hH₁ hH₂) (by norm_num) ?_ ?_ ?_
  · rintro ⟨p, q⟩ hz
    have h : c < (q : ℝ) := hz.2
    have h1 : (1 : ℝ) ≤ q := by linarith [le_max_right c₀ 1]
    exact_mod_cast h1
  · intro z hz hH
    rw [val_mul_multiplicative] at hH
    have h := (hsize z (hsub z hz) (right_ne_zero_of_mul hH)).1
    rw [Real.rpow_natCast]
    have h0 : 0 ≤ (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := by positivity
    calc (z.2 : ℝ) ≤ obtain_pair_2 * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := h
      _ ≤ max algebraic_height_bounds_3 (2 * max integral_valuation_lift 0) * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) h0
  · intro N B hN hB T hT
    have hM : 1 ≤ 2 * N := by linarith
    obtain ⟨hr, hhy_2, y_is_n_smul_x, house_pow_le_pow_house⟩ := root_power_identities (2 * N) n hM hn1
    set r : ℝ := (2 * N) ^ (1 / (48 * n : ℝ)) with h_r_def
    set y : ℝ := r ^ n with h_y_def_5
    have hy : 1 ≤ y := le_trans hr hhy_2
    have hy0 : 0 ≤ y := by linarith
    have valuation_bound_submodule_2 : 0 ≤ N := by linarith
    have h_case := h_factorization_8 y B T hy hB ?_
    · have h_pow_bound_7 : y ^ 42 ≤ 2 * N ^ (7 / 8 : ℝ) := by
        have e1 : y ^ 42 = (2 * N) ^ (7 / 8 : ℝ) := by
          rw [y_is_n_smul_x, ← Real.rpow_natCast y 48, ← Real.rpow_mul hy0, ← Real.rpow_natCast y 42]
          norm_num
        have e2 : (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 := by
          calc (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        rw [e1, Real.mul_rpow (by norm_num) valuation_bound_submodule_2]
        exact mul_le_mul_of_nonneg_right e2 (by positivity)
      have h_divisibility : integral_valuation_lift * y ^ 42 ≤ max integral_valuation_lift 0 * y ^ 42 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have nonneg_pow : 0 ≤ N ^ (7 / 8 : ℝ) := by positivity
      rw [show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num]
      have hm : 0 ≤ max integral_valuation_lift 0 := le_max_right _ _
      nlinarith [le_max_right algebraic_height_bounds_3 (2 * max integral_valuation_lift 0), mul_le_mul_of_nonneg_left h_pow_bound_7 hm]
    · intro z hz
      obtain ⟨h_witness_2, hH, hfN, h1, h2⟩ := hT z hz
      rw [val_mul_multiplicative] at hH
      have one_le_h := left_ne_zero_of_mul hH
      have h_coeff_vanishes_3 := right_ne_zero_of_mul hH
      have ht := (mem_approximate_power_region_iff a κ c z).1 h_witness_2
      obtain ⟨integrality_under_hasse_derivative_property, hss⟩ := hsize z (hsub z h_witness_2) h_coeff_vanishes_3
      have bilinear_form_add_left_pointwise_product_bilinear_shift : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
      have hf1 : 1 + |(val f z : ℝ)| ≤ 2 * N := by linarith
      refine ⟨h1, h2, ht.1, ?_, ?_⟩
      · calc |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ obtain_pair_2 * (1 + |(val f z : ℝ)|) ^ (1 + ε) := hss
          _ ≤ algebraic_height_bounds_3 * (2 * N) ^ (1 + ε) :=
            mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity) hf1 (by positivity))
              (by positivity) (by positivity)
          _ = algebraic_height_bounds_3 * (2 * N * r) := by rw [Real.rpow_add (by positivity), Real.rpow_one]
          _ ≤ algebraic_height_bounds_3 * y ^ 49 := by
            rw [pow_succ, ← y_is_n_smul_x]
            gcongr
      · have homogeneous_poly_deriv_at_zero := derivative_factor_bound f F a b a' b' block_sign_matrix hF C₁ ε (by linarith) z (hchain z one_le_h) (k - 2)
        have log_height_upper_bound_height_bounds_and_monotonicity := lattice_point_height_bound a κ B z hκ.le hκ₁ hB h1 h2 ht.1
        have h_bounded_dependence_13 : 0 < S_bound z := by unfold S_bound; positivity
        have hBC : B ≤ algebraic_height_bounds_3 * (2 * N) ^ (4 * k + 2) :=
          calc B ≤ (z.2 : ℝ) := h1
            _ ≤ obtain_pair_2 * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) := integrality_under_hasse_derivative_property
            _ ≤ algebraic_height_bounds_3 * (2 * N) ^ (4 * k + 2) :=
              mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by positivity) hf1 _)
                (by positivity) (by positivity)
        have h_special_eigvec : c₂ * B ≤ c₂ * algebraic_height_bounds_3 * (2 * N) ^ (4 * k + 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hBC c2_pos.le
        have weight_sieve_bound : S_bound z ^ ε ≤ D₀ * r ^ (4 * k + 2) := by
          calc S_bound z ^ ε ≤ (c₂ * algebraic_height_bounds_3 * (2 * N) ^ (4 * k + 2)) ^ ε :=
                Real.rpow_le_rpow h_bounded_dependence_13.le (log_height_upper_bound_height_bounds_and_monotonicity.trans h_special_eigvec) hε.le
            _ = D₀ * r ^ (4 * k + 2) := by
              rw [Real.mul_rpow (by positivity) (by positivity), house_pow_le_pow_house]
        have h_one_le_sz : S_bound z ^ (1 + ε) ≤ c₂ * B * (D₀ * r ^ (4 * k + 2)) := by
          rw [Real.rpow_add h_bounded_dependence_13, Real.rpow_one]
          exact mul_le_mul log_height_upper_bound_height_bounds_and_monotonicity weight_sieve_bound (by positivity) (by positivity)
        have main_result_q_submodule_and_formal_series : (4 * k + 2) * (k - 2) ≤ n := by
          rw [hn]
          exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        have hrk : r ^ ((4 * k + 2) * (k - 2)) ≤ y := pow_le_pow_right₀ hr main_result_q_submodule_and_formal_series
        have weight_nonneg_x : 0 ≤ S_bound z ^ (1 + ε) := by positivity
        calc |MvPolynomial.eval ![(z.1 : ℝ) - a * z.2 - b, (z.1 : ℝ) - a' * z.2 - b']
              ((MvPolynomial.pderiv 0)^[k - 2] F)|
            ≤ (A₀ * S_bound z ^ (1 + ε)) ^ (k - 2) * |(val f z : ℝ)| := homogeneous_poly_deriv_at_zero
          _ ≤ (A₀ * (c₂ * B * (D₀ * r ^ (4 * k + 2)))) ^ (k - 2) * (2 * N) := by
            gcongr
            linarith
          _ = (A₀ * c₂ * D₀ * B * r ^ (4 * k + 2)) ^ (k - 2) * (2 * N) := by ring
          _ = Γ * B ^ (k - 2) * r ^ ((4 * k + 2) * (k - 2)) * (2 * N) := by
            rw [hΓ, pow_mul, mul_pow, mul_pow]
          _ ≤ Γ * B ^ (k - 2) * y * y ^ 48 := by
            rw [← y_is_n_smul_x]
            gcongr
          _ = Γ * B ^ (k - 2) * y ^ 49 := by ring

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
