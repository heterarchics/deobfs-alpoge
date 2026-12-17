module
public import Proofs.explicit_septic_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem log_squared_upper_bound_valuation_height_bounds_5_2 (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    log (2 * x) ^ 2 ≤ 72 * ((n : ℝ) + 1) ^ 2 * x ^ (1 / ((n : ℝ) + 1) / 3) := by
  set ε : ℝ := 1 / ((n : ℝ) + 1) / 3 with set_eps
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hε : 0 < ε := by positivity
  have epsilon_minus_one_mem : ε ≤ 1 := by
    rw [set_eps, div_le_one (by norm_num), div_le_iff₀ hn]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h_d2_x_zero : 0 < 2 * x := by linarith
  have nonvanishing_log_representation : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
  have h := Real.log_le_rpow_div h_d2_x_zero.le (half_pos hε)
  have hsq : ((2 * x) ^ (ε / 2)) ^ 2 = 2 ^ ε * x ^ ε := by
    rw [sq, ← Real.rpow_add h_d2_x_zero, add_halves, Real.mul_rpow (by norm_num) (by linarith)]
  have h_pow_two_bound : (2 : ℝ) ^ ε ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) epsilon_minus_one_mem
  have hinv : 2 / ε = 6 * ((n : ℝ) + 1) := by
    rw [set_eps]
    field_simp
    ring
  have h_remainder_2 : 0 ≤ x ^ ε := by positivity
  calc log (2 * x) ^ 2 ≤ ((2 * x) ^ (ε / 2) / (ε / 2)) ^ 2 := pow_le_pow_left₀ nonvanishing_log_representation h 2
    _ = 2 ^ ε * (2 / ε) ^ 2 * x ^ ε := by
      rw [div_pow, hsq]
      field_simp
    _ ≤ 2 * (2 / ε) ^ 2 * x ^ ε := by
      apply mul_le_mul_of_nonneg_right _ h_remainder_2
      exact mul_le_mul_of_nonneg_right h_pow_two_bound (sq_nonneg _)
    _ = 72 * ((n : ℝ) + 1) ^ 2 * x ^ ε := by
      rw [hinv]
      ring

private theorem x_pow_one_sixth_le_x_plus_one {x : ℝ} (hx : 0 ≤ x) : x ^ (1 / 6 : ℝ) ≤ x + 1 := by
  rcases le_or_gt x 1 with h | h
  · have := Real.rpow_le_one hx h (by norm_num : (0 : ℝ) ≤ 1 / 6)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h.le (by norm_num : (1 / 6 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this
    linarith

private theorem height_positive_for_nonsingular_curve {W : WeierstrassCurve ℤ} (hΔ : W.Δ ≠ 0) :
    0 < curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) := by
  unfold curve_invariant_max_norm
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  by_contra h
  have h_a4_ne_zero : W.c₄ = 0 := by
    by_contra kernel_nonzero
    have h0 : 0 < ‖(Int.castRingHom ℂ) W.c₄‖ := norm_pos_iff.mpr (by simpa using kernel_nonzero)
    exact h ((pow_pos h0 3).trans_le (le_max_left _ _))
  have a6_ne_zero : W.c₆ = 0 := by
    by_contra kernel_nonzero
    have h0 : 0 < ‖(Int.castRingHom ℂ) W.c₆‖ := norm_pos_iff.mpr (by simpa using kernel_nonzero)
    exact h ((pow_pos h0 2).trans_le (le_max_right _ _))
  have hrel := W.c_relation
  rw [h_a4_ne_zero, a6_ne_zero] at hrel
  apply hΔ
  omega

private theorem height_upper_bound_by_coefficients (W : WeierstrassCurve ℤ) :
    curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) ≤
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) |W.Δ| : ℤ) : ℝ) := by
  unfold curve_invariant_max_norm
  rw [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
  simp only [eq_intCast, Complex.norm_intCast, sq_abs]
  push_cast
  exact le_max_left _ _

theorem main_result_conjecture_explicit_bound : conjecture_explicit_bound := by
  intro c P S hLE hCB h_le_3 hML h_mem_ideal_2 theta_in_nonunits h_extra_bound_2 h_log_height_5 n W L M f ⟨hΔ, exists_orthogonal_nilpotent_element, hper, hM, hcoeff⟩
  set δ : ℝ := 1 / ((n : ℝ) + 1) with h_det_eq_6
  have h_delta_nonneg : 0 < δ := by positivity
  have hE := hLE W hΔ exists_orthogonal_nilpotent_element
  have hN := h_le_3 W M f _ hΔ hE hcoeff
  obtain ⟨k, from_membership, h_det_ne_zero_4, build_W_prime_M_F_from_E⟩ := hML W L M f _ hΔ hper hM hE hcoeff
  obtain ⟨D, hD, h_obtain_mid⟩ := h_mem_ideal_2 M f _ k L hM from_membership (by simp [hE.2.1]) hcoeff build_W_prime_M_F_from_E
  refine ⟨k, D, from_membership, build_W_prime_M_F_from_E, hD, ?_⟩
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have omega1_relation : (0 : ℝ) < M := by linarith
  have hk : (k : ℝ) ^ 2 ≤ (c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3)) := by
    calc (k : ℝ) ^ 2 ≤ ((c : ℝ) * log (2 * M)) ^ 2 := pow_le_pow_left₀ (by positivity) h_det_ne_zero_4 2
      _ = (c : ℝ) ^ 2 * log (2 * M) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (log_squared_upper_bound_valuation_height_bounds_5_2 n hMr) (sq_nonneg _)
  have he : (1 : ℝ) / (((3 * n + 2 : ℕ) : ℝ) + 1) = δ / 3 := by
    rw [h_det_eq_6]
    push_cast
    field_simp
    ring
  have hPf : peterson_norm_squared f ≤ (P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3) := by
    have h := theta_in_nonunits (3 * n + 2) M f _ hM hcoeff (hCB W _ hE)
    rwa [he] at h
  set sz := curve_invariant_max_norm (W.map (Int.castRingHom ℂ))
  have hS0 : 0 < sz := height_positive_for_nonsingular_curve hΔ
  have hNM : (curve_radical_bound W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hN
  have h_s_le_bound : sz ≤ (S n : ℝ) * (curve_radical_bound W : ℝ) ^ (6 + δ) :=
    (height_upper_bound_by_coefficients W).trans (h_log_height_5 n W hΔ exists_orthogonal_nilpotent_element)
  have c6_norm_bound : sz ^ (1 / 6 : ℝ) ≤ ((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3) := by
    calc sz ^ (1 / 6 : ℝ) ≤ ((S n : ℝ) * (curve_radical_bound W : ℝ) ^ (6 + δ)) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow hS0.le h_s_le_bound (by norm_num)
      _ = (S n : ℝ) ^ (1 / 6 : ℝ) * (curve_radical_bound W : ℝ) ^ (1 + δ / 6) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
        congr 2
        ring
      _ ≤ ((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3) := by
        apply mul_le_mul (x_pow_one_sixth_le_x_plus_one (by positivity)) _ (by positivity)
          (by positivity)
        calc (curve_radical_bound W : ℝ) ^ (1 + δ / 6) ≤ (M : ℝ) ^ (1 + δ / 6) :=
              Real.rpow_le_rpow (by positivity) hNM (by positivity)
          _ ≤ (M : ℝ) ^ (1 + δ / 3) := Real.rpow_le_rpow_of_exponent_le hMr (by linarith)
  have hA := h_extra_bound_2 _ L hper
  have h_u_pos : 0 < sz ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hS0 _
  have rpow_neg_pos : 0 < sz ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hS0 _
  have h_num_ne_zero : 0 < period_lattice_covolume L := by linarith
  have hA1 : 1 ≤ 2 * sz ^ (1 / 6 : ℝ) * period_lattice_covolume L := by
    have hinv : sz ^ (1 / 6 : ℝ) * sz ^ (-(1 / 6 : ℝ)) = 1 := by
      rw [← Real.rpow_add hS0]
      simp
    nlinarith
  have hDA : (D : ℝ) * period_lattice_covolume L ≤
      4 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3))) *
        ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3)) := by
    calc (D : ℝ) * period_lattice_covolume L ≤ 4 * π ^ 2 * (k : ℝ) ^ 2 * peterson_norm_squared f := h_obtain_mid
      _ ≤ 4 * π ^ 2 * (k : ℝ) ^ 2 * ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3)) := by gcongr
      _ ≤ _ := by gcongr
  have house_pow_le_pow_house : (M : ℝ) ^ (δ / 3) * (M : ℝ) ^ (1 + δ / 3) * (M : ℝ) ^ (1 + δ / 3) =
      (M : ℝ) ^ (2 + δ) := by
    rw [← Real.rpow_add omega1_relation, ← Real.rpow_add omega1_relation]
    ring_nf
  have hpi : 8 * π ^ 2 ≤ 80 := by
    have h1 := Real.pi_lt_d2
    have h2 := Real.pi_pos
    nlinarith
  have h_prod_bound : 0 ≤ (c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
      ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ) := by positivity
  calc (D : ℝ) ≤ D * (2 * sz ^ (1 / 6 : ℝ) * period_lattice_covolume L) :=
        le_mul_of_one_le_right (by positivity) hA1
    _ = 2 * sz ^ (1 / 6 : ℝ) * (D * period_lattice_covolume L) := by ring
    _ ≤ 2 * (((S n : ℝ) + 1) * (M : ℝ) ^ (1 + δ / 3)) *
          (4 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 3))) *
            ((P (3 * n + 2) : ℝ) * (M : ℝ) ^ (1 + δ / 3))) :=
        mul_le_mul (by linarith) hDA (mul_nonneg (Nat.cast_nonneg _) h_num_ne_zero.le) (by positivity)
    _ = 8 * π ^ 2 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
          ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ)) := by
      rw [← house_pow_le_pow_house]
      ring
    _ ≤ 80 * ((c : ℝ) ^ 2 * (72 * ((n : ℝ) + 1) ^ 2) * (P (3 * n + 2) : ℝ) *
          ((S n : ℝ) + 1) * (M : ℝ) ^ (2 + δ)) := mul_le_mul_of_nonneg_right hpi h_prod_bound
    _ = (explicit_bound_formula_valuation_height_bounds_5_3 c P S n : ℝ) * (M : ℝ) ^ (2 + δ) := by
      simp only [explicit_bound_formula_valuation_height_bounds_5_3]
      push_cast
      ring

end valuation_height_bounds_4
