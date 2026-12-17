module

public import Proofs.prime_sum_integral
public import Proofs.harmonic_sum_bound
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds

set_option maxHeartbeats 800000 in
theorem sum_bound_by_quadratic_expression {R : ℕ} {Δ ε T c1 C1 δ : ℝ} (h_ne_zero_right : 0 < Δ) (abs_disc_ge_one : Δ ≤ 1 / 4) (hε0 : 0 < ε)
    (h_eps_lt : ε < 1 / 8) (hu0 : 1 ≤ 2 * ε * T) (hc1 : 0 < c1) (hδ : 0 ≤ δ)
    (hRT : (R : ℝ) * Δ ≤ T) :
    ∑ r ∈ Finset.range R, 730 * Δ ^ 2 / c1 ^ 2 *
        ((2 * ε * T / (2 * ε * T + r * Δ)) ^ 2 +
          ε * Real.exp (-(ε * T)) * Real.exp (-((r : ℝ) * Δ / 2))) *
        (|C1| * ((2 * ε * T + r * Δ) / 2 + Real.log (2 / ε)) + δ * T + 1) ≤
      6570 / c1 ^ 2 * ((2 * ε * T) ^ 2 * (|C1| * Real.log (1 + 1 / (2 * ε)) +
        δ * (1 + 1 / (2 * ε))) + (1 + |C1|) * (2 * ε * T)) := by
  have hT : 0 < T := by
    by_contra h
    push_neg at h
    nlinarith
  have rt_result : ((R : ℝ) - 1) * Δ ≤ T := by
    have : ((R : ℝ) - 1) * Δ = R * Δ - Δ := by ring
    linarith
  have h_mem_filter : T / (2 * ε * T) = 1 / (2 * ε) := by
    field_simp
  have h_eps_bound : 2 * ε * T ≤ T / 4 := by
    have := mul_lt_mul_of_pos_right h_eps_lt hT
    linarith
  have quadratic_form_bound_by_rank := harmonic_sum_bound (u0 := 2 * ε * T) (by linarith) h_ne_zero_right hT.le rt_result
  have hsq := squared_harmonic_sum_bound (u0 := 2 * ε * T) (by linarith) h_ne_zero_right R
  have orthogonal_bracket_yields_scalar := exp_decay_sum_bound h_ne_zero_right R
  rw [logarithmic_main_term, h_mem_filter] at quadratic_form_bound_by_rank
  set u0 := 2 * ε * T with h_u0_def
  set M := 1 + 1 / (2 * ε) with matrix_def_proof
  set l := Real.log M with h_l_eq
  set A := |C1| with ha_def_2
  set L := Real.log (2 / ε) with hessian_def
  set p := Real.exp (-(ε * T)) with poly_map_exists
  clear_value u0 M l A L p
  have h_pos_u0 : 0 < u0 := by linarith
  have hA : 0 ≤ A := by
    rw [ha_def_2]
    exact abs_nonneg _
  have hinv : 4 < 1 / (2 * ε) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h_total_coeff_degree : 5 < M := by
    rw [matrix_def_proof]
    linarith
  have m_pos_2 : 0 < M := by linarith
  have l_ne_one : 1 ≤ l := by
    have : Real.exp 1 ≤ M := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log M := Real.log_le_log (Real.exp_pos 1) this
      _ = l := h_l_eq.symm
  have hL2 : L ≤ 2 * l := by
    have h1 : 2 / ε ≤ M ^ 2 := by
      have : 2 / ε = 4 * (1 / (2 * ε)) := by
        field_simp
        norm_num
      rw [this, matrix_def_proof]
      nlinarith [sq_nonneg (1 / (2 * ε) - 1)]
    calc L = Real.log (2 / ε) := hessian_def
      _ ≤ Real.log (M ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * l := by
        rw [Real.log_pow, h_l_eq]
        push_cast
        ring
  have l_pos : 0 ≤ L := by
    rw [hessian_def]
    exact Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)
  have neg_eps_mem : ε * L ≤ 2 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 2 / ε by positivity)
    have h2 : ε * (2 / ε) = 2 := by field_simp
    rw [← hessian_def] at h1
    nlinarith
  have alt_path_symplectic : T ≤ u0 * M := by
    have : u0 * M = 2 * ε * T + T := by
      rw [h_u0_def, matrix_def_proof]
      field_simp
    rw [this]
    nlinarith
  have hp1 : p ≤ 1 := by
    rw [poly_map_exists]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hp0 : 0 < p := by
    rw [poly_map_exists]
    exact Real.exp_pos _
  have hxp : ε * T * p ≤ 1 := by
    have h1 := Real.add_one_le_exp (ε * T)
    have h2 : Real.exp (ε * T) * p = 1 := by
      rw [poly_map_exists, ← Real.exp_add]
      simp
    nlinarith
  have delta_le_one : Δ ≤ 1 := by linarith
  have log_height_bound : ∀ r ∈ Finset.range R,
      730 * Δ ^ 2 / c1 ^ 2 * ((u0 / (u0 + r * Δ)) ^ 2 + ε * p * Real.exp (-((r : ℝ) * Δ / 2))) *
        (A * ((u0 + r * Δ) / 2 + L) + δ * T + 1) ≤
      730 / c1 ^ 2 * (A * u0 / 2 * (Δ * (u0 / (u0 + r * Δ))) +
        (A * L + δ * T + 1) * (Δ * (u0 / (u0 + r * Δ)) ^ 2) +
        (3 * A + δ + 1) * (Δ * Real.exp (-((r : ℝ) * Δ / 2)))) := by
    intro r hr
    have hr' : (r : ℝ) + 1 ≤ R := by exact_mod_cast Finset.mem_range.mp hr
    have h_torsion_transfer : (r : ℝ) * Δ + Δ ≤ T := by
      have := mul_le_mul_of_nonneg_right hr' h_ne_zero_right.le
      have h2 : ((r : ℝ) + 1) * Δ = r * Δ + Δ := by ring
      linarith
    have h_nonempty_3 : 0 ≤ (r : ℝ) * Δ := by positivity
    set x := (r : ℝ) * Δ with h_x_def
    set b := u0 / (u0 + x) with b_def_3
    set q := Real.exp (-(x / 2)) with hq_def
    have corollary_Q : 0 ≤ b := by positivity
    have zero_character_bounded_denominator : 0 ≤ q := (Real.exp_pos _).le
    have hbx : b ^ 2 * (u0 + x) = u0 * b := by
      have : u0 + x ≠ 0 := by positivity
      rw [b_def_3]
      field_simp
    clear_value x b q
    have hK0 : 0 ≤ A * ((u0 + x) / 2 + L) + δ * T + 1 := by
      have := mul_nonneg hA (show 0 ≤ (u0 + x) / 2 + L by linarith)
      have := mul_nonneg hδ hT.le
      linarith
    have energy_eq : ε * p * (A * ((u0 + x) / 2 + L) + δ * T + 1) ≤ 3 * A + δ + 1 := by
      have h1 : (u0 + x) / 2 ≤ T := by linarith
      have hεp : 0 ≤ ε * p := mul_nonneg hε0.le hp0.le
      have h2 : ε * p * ((u0 + x) / 2) ≤ 1 := by
        calc ε * p * ((u0 + x) / 2) ≤ ε * p * T := mul_le_mul_of_nonneg_left h1 hεp
          _ = ε * T * p := by ring
          _ ≤ 1 := hxp
      have h3 : ε * p * L ≤ 2 := by
        have : 0 ≤ ε * L := mul_nonneg hε0.le l_pos
        calc ε * p * L = p * (ε * L) := by ring
          _ ≤ 1 * (ε * L) := mul_le_mul_of_nonneg_right hp1 this
          _ ≤ 2 := by linarith
      have h4 : ε * p * (δ * T) ≤ δ := by
        calc ε * p * (δ * T) = δ * (ε * T * p) := by ring
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hxp hδ
          _ = δ := by ring
      have h5 : ε * p ≤ 1 := by
        calc ε * p ≤ ε * 1 := mul_le_mul_of_nonneg_left hp1 hε0.le
          _ ≤ 1 := by linarith
      have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_left h2 hA
      have h7 := mul_le_mul_of_nonneg_left h3 hA
      have : ε * p * (A * ((u0 + x) / 2 + L) + δ * T + 1)
          = A * (ε * p * ((u0 + x) / 2)) + A * (ε * p * L) + ε * p * (δ * T) + ε * p := by ring
      rw [this]
      linarith
    have one_point_weighted_sum_probabilistic_independence_bounds : 0 ≤ (b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1) :=
      mul_nonneg (by positivity) hK0
    have key : Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) ≤
        A * u0 / 2 * (Δ * b) + (A * L + δ * T + 1) * (Δ * b ^ 2) + (3 * A + δ + 1) * (Δ * q) := by
      have h0 := mul_le_mul_of_nonneg_right delta_le_one (mul_nonneg h_ne_zero_right.le one_point_weighted_sum_probabilistic_independence_bounds)
      have h1 : Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) ≤
          Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) := by
        calc Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))
            = Δ * (Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))) := by ring
          _ ≤ 1 * (Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))) := h0
          _ = _ := one_mul _
      have h2 : Δ * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)) =
          A * Δ / 2 * (b ^ 2 * (u0 + x)) + (A * L + δ * T + 1) * (Δ * b ^ 2) +
            Δ * q * (ε * p * (A * ((u0 + x) / 2 + L) + δ * T + 1)) := by ring
      have h3 := mul_le_mul_of_nonneg_left energy_eq (show 0 ≤ Δ * q by positivity)
      rw [hbx] at h2
      have h4 : A * Δ / 2 * (u0 * b) = A * u0 / 2 * (Δ * b) := by ring
      have h5 : Δ * q * (3 * A + δ + 1) = (3 * A + δ + 1) * (Δ * q) := by ring
      linarith
    calc 730 * Δ ^ 2 / c1 ^ 2 * (b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1)
        = 730 / c1 ^ 2 * (Δ ^ 2 * ((b ^ 2 + ε * p * q) * (A * ((u0 + x) / 2 + L) + δ * T + 1))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left key (by positivity)
  have hsum := Finset.sum_le_sum log_height_bound
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  refine hsum.trans ?_
  have hc : 0 ≤ 730 / c1 ^ 2 := by positivity
  rw [show 6570 / c1 ^ 2 * (u0 ^ 2 * (A * l + δ * M) + (1 + A) * u0) =
    730 / c1 ^ 2 * (9 * (u0 ^ 2 * (A * l + δ * M) + (1 + A) * u0)) by ring]
  apply mul_le_mul_of_nonneg_left _ hc
  have norm_inv_two_complex_le_one : 0 ≤ A * L + δ * T + 1 := by
    have := mul_nonneg hA l_pos
    have := mul_nonneg hδ hT.le
    linarith
  have hc3 : 0 ≤ 3 * A + δ + 1 := by linarith
  have t1 := mul_le_mul_of_nonneg_left quadratic_form_bound_by_rank (show 0 ≤ A * u0 / 2 by positivity)
  have t2 := mul_le_mul_of_nonneg_left hsq norm_inv_two_complex_le_one
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := mul_le_mul_of_nonneg_left orthogonal_bracket_yields_scalar hc3
  rw [Finset.mul_sum] at t1 t2 bound_on_bind_one_pow_lie_lattice_entry_bounds
  refine le_trans (add_le_add (add_le_add t1 t2) bound_on_bind_one_pow_lie_lattice_entry_bounds) ?_
  have h_last_bound_3 : 0 ≤ l := by linarith
  have hul : u0 ≤ u0 * l := le_mul_of_one_le_right h_pos_u0.le l_ne_one
  have hs1 : Δ + u0 * l ≤ 5 / 4 * (u0 * l) := by linarith
  have u1 := mul_le_mul_of_nonneg_left hs1 (show 0 ≤ A * u0 / 2 by positivity)
  have a_jl_decomposition : A * L ≤ A * (2 * l) := mul_le_mul_of_nonneg_left hL2 hA
  have delta_in_t : δ * T ≤ δ * (u0 * M) := mul_le_mul_of_nonneg_left alt_path_symplectic hδ
  have pfaffian_as_determinant_of_submatrix : Δ + u0 ≤ 5 / 4 * u0 := by linarith
  have h_c_sq_bound_2 : 0 ≤ A * (2 * l) + δ * (u0 * M) + 1 := by
    have := mul_nonneg hA (show 0 ≤ 2 * l by linarith)
    have := mul_nonneg hδ (mul_nonneg h_pos_u0.le m_pos_2.le)
    linarith
  have primrec_snd_unpair : (A * L + δ * T + 1) * (Δ + u0) ≤ (A * (2 * l) + δ * (u0 * M) + 1) * (5 / 4 * u0) :=
    mul_le_mul (by linarith) pfaffian_as_determinant_of_submatrix (by linarith) h_c_sq_bound_2
  have witt_vector_generator_root_height_bounds_3_2 : (3 * A + δ + 1) * (Δ + 2) ≤ (3 * A + δ + 1) * (9 / 4) :=
    mul_le_mul_of_nonneg_left (by linarith) hc3
  have hu2 : u0 ≤ u0 ^ 2 := by
    calc u0 = u0 * 1 := (mul_one _).symm
      _ ≤ u0 * u0 := mul_le_mul_of_nonneg_left hu0 h_pos_u0.le
      _ = u0 ^ 2 := (sq u0).symm
  have u_sq_lt_one : 1 ≤ u0 ^ 2 := by linarith
  have f1 : A * l * u0 ≤ A * l * u0 ^ 2 := mul_le_mul_of_nonneg_left hu2 (mul_nonneg hA h_last_bound_3)
  have f2 : A ≤ A * u0 := le_mul_of_one_le_right hA hu0
  have h_u0_sq_le : u0 ^ 2 ≤ u0 ^ 2 * M := le_mul_of_one_le_right (by positivity) (by linarith)
  have h_lower_bound_38 : 1 ≤ u0 ^ 2 * M := by linarith
  have swap_first_second_components : δ ≤ δ * (u0 ^ 2 * M) := le_mul_of_one_le_right hδ h_lower_bound_38
  have pair_four_eq_and : 0 ≤ A * l * u0 ^ 2 := by positivity
  have pair_five_eq_ex : 0 ≤ δ * (u0 ^ 2 * M) := by positivity
  have G_property_6 : 0 ≤ A * u0 := by positivity
  linarith

end spectral_character_approximation.bump_function_integral_bounds
