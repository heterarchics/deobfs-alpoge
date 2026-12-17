module
public import Proofs.valuation_nonvanishing

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

variable {A K : Type*} [AddCommGroup A] [Field K] {N : AddSubgroup A} {g₂ g₃ : K} {X Y : A → K}

private theorem cubic_discriminant_identity (g h x : K) :
    g ^ 3 - 27 * h ^ 2 = (27 * h - 18 * g * x) * (4 * x ^ 3 - g * x - h) +
      (6 * g * x ^ 2 - 9 * h * x - g ^ 2) * (12 * x ^ 2 - g) := by
  ring

private theorem valuation_square_bound_j_invariant_torsion {v : Valuation K ℝ≥0} {x : K} (hx : v (x ^ 2) ≤ 1) :
    v x ≤ 1 := by
  rwa [map_pow, pow_le_one_iff_of_nonneg zero_le two_ne_zero] at hx

private theorem valuation_of_naturals_bounded (v : Valuation K ℝ≥0) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ]; exact v.map_add_le ih (by rw [map_one])

private theorem valuation_ofNat_le_one (v : Valuation K ℝ≥0) (n : ℕ) [n.AtLeastTwo] :
    v (OfNat.ofNat n : K) ≤ 1 := by
  rw [← Nat.cast_ofNat]; exact valuation_of_naturals_bounded v n

private theorem valuation_mul_le_one_j_invariant_torsion {v : Valuation K ℝ≥0} {x y : K} (hx : v x ≤ 1)
    (hy : v y ≤ 1) : v (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

private theorem valuation_pow_le_one_j_invariant_torsion {v : Valuation K ℝ≥0} {x : K} (hx : v x ≤ 1) (n : ℕ) :
    v (x ^ n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one₀ zero_le hx

theorem elliptic_curve_addition_law.valuation_X_sq_eq_one (h : elliptic_curve_addition_law N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1)
    (hΔ : v (g₂ ^ 3 - 27 * g₃ ^ 2) = 1) {a : A} (ha : a ∉ N) (h_abs_bound_2 : a + a ∈ N) :
    v (12 * X a ^ 2 - g₂) = 1 := by
  have hx : v (X a) ≤ 1 :=
    h.valuation_bound_on_smul v h2 hg₂ hg₃ (m := 2) (by simpa using h2) ha (by rwa [two_nsmul])
  have hP : 4 * X a ^ 3 - g₂ * X a - g₃ = 0 := by
    rw [← h.to_multilinear_map a ha, (h.sup_icIci_family a ha).2 h_abs_bound_2]; ring
  have hB : v (6 * g₂ * X a ^ 2 - 9 * g₃ * X a - g₂ ^ 2) ≤ 1 := by
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, valuation_mul_le_one_j_invariant_torsion,
      valuation_pow_le_one_j_invariant_torsion, valuation_ofNat_le_one]
  have hD : v (12 * X a ^ 2 - g₂) ≤ 1 := by
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, valuation_mul_le_one_j_invariant_torsion,
      valuation_pow_le_one_j_invariant_torsion, valuation_ofNat_le_one]
  have key := cubic_discriminant_identity g₂ g₃ (X a)
  rw [hP, mul_zero, zero_add] at key
  refine le_antisymm hD ?_
  calc 1 = v (g₂ ^ 3 - 27 * g₃ ^ 2) := hΔ.symm
    _ = v (6 * g₂ * X a ^ 2 - 9 * g₃ * X a - g₂ ^ 2) * v (12 * X a ^ 2 - g₂) := by
      rw [key, map_mul]
    _ ≤ 1 * v (12 * X a ^ 2 - g₂) := mul_le_mul_left hB _
    _ = v (12 * X a ^ 2 - g₂) := one_mul _

theorem elliptic_curve_addition_law.valuation_Y_eq_one (h : elliptic_curve_addition_law N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1)
    (hΔ : v (g₂ ^ 3 - 27 * g₃ ^ 2) = 1) {m : ℕ} (hm : v (m : K) = 1) {a : A}
    (ha : a ∉ N) (integrality_from_condition : m • a ∈ N) (h_abs_bound_2 : a + a ∉ N) : v (Y a) = 1 := by
  have hx : v (X a) ≤ 1 := h.valuation_bound_on_smul v h2 hg₂ hg₃ hm ha integrality_from_condition
  have hx2 : v (X (a + a)) ≤ 1 :=
    h.valuation_bound_on_smul v h2 hg₂ hg₃ hm h_abs_bound_2 (by rw [nsmul_add]; exact N.add_mem integrality_from_condition integrality_from_condition)
  have h_pow_le_pow_8 : (2 : K) ≠ 0 := fun h0 => by simp [h0] at h2
  have h4 : (4 : K) ≠ 0 := fun h0 => by
    have : v 4 = 1 := by rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
    simp [h0] at this
  have log_height_nonneg_5 : Y a ≠ 0 := fun h0 => h_abs_bound_2 ((h.sup_icIci_family a ha).1 h0)
  have h_separation_3 := h.to_multilinear_map a ha
  have h_card_sum_bound_2 : v (Y a) ≤ 1 := valuation_square_bound_j_invariant_torsion (by
    rw [h_separation_3]
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, valuation_mul_le_one_j_invariant_torsion,
      valuation_pow_le_one_j_invariant_torsion, valuation_ofNat_le_one])
  refine le_antisymm h_card_sum_bound_2 (not_lt.1 fun hlt => ?_)
  have hq : v ((12 * X a ^ 2 - g₂) / (2 * Y a)) ≤ 1 := valuation_square_bound_j_invariant_torsion (by
    have hsq : ((12 * X a ^ 2 - g₂) / (2 * Y a)) ^ 2 = 4 * (X (a + a) + 2 * X a) := by
      rw [(h.double a ha h_abs_bound_2).1]
      field_simp
      ring
    rw [hsq]
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, valuation_mul_le_one_j_invariant_torsion,
      valuation_pow_le_one_j_invariant_torsion, valuation_ofNat_le_one])
  have h_obtain_mid : v (12 * X a ^ 2 - g₂) ≤ v (Y a) := by
    have hD : 12 * X a ^ 2 - g₂ = (12 * X a ^ 2 - g₂) / (2 * Y a) * (2 * Y a) := by
      field_simp
    rw [hD, map_mul, map_mul, h2, one_mul]
    exact mul_le_of_le_one_left zero_le hq
  have hA : v (27 * g₃ - 18 * g₂ * X a) ≤ 1 := by
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, valuation_mul_le_one_j_invariant_torsion,
      valuation_pow_le_one_j_invariant_torsion, valuation_ofNat_le_one]
  have hB : v (6 * g₂ * X a ^ 2 - 9 * g₃ * X a - g₂ ^ 2) ≤ 1 := by
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, valuation_mul_le_one_j_invariant_torsion,
      valuation_pow_le_one_j_invariant_torsion, valuation_ofNat_le_one]
  have h1 : v ((27 * g₃ - 18 * g₂ * X a) * (4 * X a ^ 3 - g₂ * X a - g₃)) < 1 := by
    rw [← h_separation_3, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hA)
      (pow_lt_one₀ zero_le hlt two_ne_zero)
  have h_coeff_eq_10 : v ((6 * g₂ * X a ^ 2 - 9 * g₃ * X a - g₂ ^ 2) * (12 * X a ^ 2 - g₂)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hB) (lt_of_le_of_lt h_obtain_mid hlt)
  have := v.map_add_lt h1 h_coeff_eq_10
  rw [← cubic_discriminant_identity, hΔ] at this
  exact lt_irrefl _ this

private theorem elliptic_curve_addition_law.valuation_Y_diff_le_X_diff (h : elliptic_curve_addition_law N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1) {m : ℕ} (hm : v (m : K) = 1) {a b : A}
    (ha : a ∉ N) (hb : b ∉ N) (integrality_from_condition : m • a ∈ N) (hmb : m • b ∈ N) (hab' : a + b ∉ N)
    (kernel_nonzero : X a ≠ X b) : v (Y a - Y b) ≤ v (X a - X b) := by
  have hxa : v (X a) ≤ 1 := h.valuation_bound_on_smul v h2 hg₂ hg₃ hm ha integrality_from_condition
  have hxb : v (X b) ≤ 1 := h.valuation_bound_on_smul v h2 hg₂ hg₃ hm hb hmb
  have hxab : v (X (a + b)) ≤ 1 :=
    h.valuation_bound_on_smul v h2 hg₂ hg₃ hm hab' (by rw [nsmul_add]; exact N.add_mem integrality_from_condition hmb)
  have h4 : (4 : K) ≠ 0 := fun h0 => by
    have : v 4 = 1 := by rw [show (4 : K) = 2 * 2 by norm_num, map_mul, h2, one_mul]
    simp [h0] at this
  have hq : v ((Y a - Y b) / (X a - X b)) ≤ 1 := valuation_square_bound_j_invariant_torsion (by
    have hsq : ((Y a - Y b) / (X a - X b)) ^ 2 = 4 * (X (a + b) + X a + X b) := by
      rw [(h.add a b ha hb hab' kernel_nonzero).1]
      field_simp
      ring
    rw [hsq]
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, valuation_mul_le_one_j_invariant_torsion,
      valuation_pow_le_one_j_invariant_torsion, valuation_ofNat_le_one])
  have hD : Y a - Y b = (Y a - Y b) / (X a - X b) * (X a - X b) := by
    rw [div_mul_cancel₀ _ (sub_ne_zero.2 kernel_nonzero)]
  rw [hD, map_mul]
  exact mul_le_of_le_one_left zero_le hq

theorem elliptic_curve_addition_law.valuation_j_minus_1728 (h : elliptic_curve_addition_law N g₂ g₃ X Y) (v : Valuation K ℝ≥0)
    (h2 : v 2 = 1) (hg₂ : v g₂ ≤ 1) (hg₃ : v g₃ ≤ 1)
    (hΔ : v (g₂ ^ 3 - 27 * g₃ ^ 2) = 1) {m : ℕ} (hm : v (m : K) = 1) {a b : A}
    (ha : a ∉ N) (hb : b ∉ N) (integrality_from_condition : m • a ∈ N) (hmb : m • b ∈ N) (hab : a - b ∉ N)
    (hab' : a + b ∉ N) : v (X a - X b) = 1 := by
  have hxa : v (X a) ≤ 1 := h.valuation_bound_on_smul v h2 hg₂ hg₃ hm ha integrality_from_condition
  have hxb : v (X b) ≤ 1 := h.valuation_bound_on_smul v h2 hg₂ hg₃ hm hb hmb
  have kernel_nonzero : X a ≠ X b := fun he => (h.fibre a b ha hb he).elim hab hab'
  refine le_antisymm (v.map_sub_le hxa hxb) (not_lt.1 fun hlt => ?_)
  have hnb : -b ∉ N := fun hn => hb (by simpa using N.neg_mem hn)
  obtain ⟨h_n_plus_one_x_lt_one, h_strict_witness⟩ := h.neg b hb
  have h_weyl_neg_inv := h.valuation_Y_diff_le_X_diff v h2 hg₂ hg₃ hm ha hb integrality_from_condition hmb hab' kernel_nonzero
  have det_function_exists := h.valuation_Y_diff_le_X_diff v h2 hg₂ hg₃ hm ha hnb integrality_from_condition
    (by rw [smul_neg]; exact N.neg_mem hmb) (by rwa [← sub_eq_add_neg]) (by rwa [h_n_plus_one_x_lt_one])
  rw [h_n_plus_one_x_lt_one, h_strict_witness, sub_neg_eq_add] at det_function_exists
  have hsum : v (Y a - Y b + (Y a + Y b)) < 1 :=
    v.map_add_lt (lt_of_le_of_lt h_weyl_neg_inv hlt) (lt_of_le_of_lt det_function_exists hlt)
  have hdiff : v (Y a + Y b + (Y b - Y a)) < 1 := by
    refine v.map_add_lt (lt_of_le_of_lt det_function_exists hlt) ?_
    rw [v.map_sub_swap]; exact lt_of_le_of_lt h_weyl_neg_inv hlt
  have hsum' : Y a - Y b + (Y a + Y b) = 2 * Y a := by ring
  have red_eq : Y a + Y b + (Y b - Y a) = 2 * Y b := by ring
  rw [hsum', map_mul, h2, one_mul] at hsum
  rw [red_eq, map_mul, h2, one_mul] at hdiff
  have h_abs_bound_2 : a + a ∈ N := by
    by_contra h_abs_bound_2
    exact (h.valuation_Y_eq_one v h2 hg₂ hg₃ hΔ hm ha integrality_from_condition h_abs_bound_2).not_lt hsum
  have h2b : b + b ∈ N := by
    by_contra h2b
    exact (h.valuation_Y_eq_one v h2 hg₂ hg₃ hΔ hm hb hmb h2b).not_lt hdiff
  have hPa := h.to_multilinear_map a ha
  have hPb := h.to_multilinear_map b hb
  rw [(h.sup_icIci_family a ha).2 h_abs_bound_2] at hPa
  rw [(h.sup_icIci_family b hb).2 h2b] at hPb
  have hg : (X a - X b) * (4 * (X a ^ 2 + X a * X b + X b ^ 2) - g₂) = 0 := by
    linear_combination hPb - hPa
  have hg' := (mul_eq_zero.1 hg).resolve_left (sub_ne_zero.2 kernel_nonzero)
  have hD : 12 * X a ^ 2 - g₂ = 2 * (2 * ((X a - X b) * (2 * X a + X b))) := by
    linear_combination hg'
  have hE : v (2 * X a + X b) ≤ 1 := by
    apply_rules [Valuation.map_add_le, Valuation.map_sub_le, valuation_mul_le_one_j_invariant_torsion,
      valuation_pow_le_one_j_invariant_torsion, valuation_ofNat_le_one]
  have house_one_le_one_house_function_and_theta_polynomials := h.valuation_X_sq_eq_one v h2 hg₂ hg₃ hΔ ha h_abs_bound_2
  rw [hD, map_mul, map_mul, map_mul, h2, one_mul, one_mul] at house_one_le_one_house_function_and_theta_polynomials
  exact (lt_of_le_of_lt (mul_le_of_le_one_right zero_le hE) hlt).ne house_one_le_one_house_function_and_theta_polynomials

end valuation_height_bounds_4.entropy_structure
