import Mathlib
import Proofs.cm_elliptic_torsion

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.G.torsion_dimension_growth_bound

noncomputable section

def ceil_t_pow (A : ℝ) (B m : ℕ) : ℝ := 1024 * A * (6 * (m : ℝ)) ^ (B + 4) + 1

theorem dimension_bound_nonneg (A : ℝ) (hA : 0 ≤ A) (B m : ℕ) : 0 ≤ ceil_t_pow A B m := by
  unfold ceil_t_pow
  positivity

theorem dimension_bound_multiplicative (A : ℝ) (hA : 0 ≤ A) (B m d : ℕ) (hd : 1 ≤ d) :
    (elliptic_torsion_conjecture.power_bound_property A B (m * d) : ℝ) ≤ ceil_t_pow A B m * (d : ℝ) ^ (B + 4) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_prime_2 : (1 : ℝ) ≤ (d : ℝ) ^ (B + 4) := one_le_pow₀ hD
  have h0 : 0 ≤ 1024 * A * (6 * ((m * d : ℕ) : ℝ)) ^ (B + 4) := by positivity
  have h1 := (Nat.ceil_lt_add_one h0).le
  have h2 : 1024 * A * (6 * ((m * d : ℕ) : ℝ)) ^ (B + 4) =
      1024 * A * (6 * (m : ℝ)) ^ (B + 4) * (d : ℝ) ^ (B + 4) := by
    push_cast
    ring
  unfold elliptic_torsion_conjecture.power_bound_property ceil_t_pow
  rw [h2] at h1 ⊢
  rw [add_mul, one_mul]
  linarith

def sum_lo_sq_times (B : ℕ) : ℕ := (B + 4) * (elliptic_torsion_conjecture.nat_index_eq + 2) * 360

def computable_add_self (A : ℝ) (B : ℕ) : ℝ := 6 * elliptic_torsion_conjecture.ten_to_1800 ^ 2 * (360 * ceil_t_pow A B 6 ^ (elliptic_torsion_conjecture.nat_index_eq + 2)) ^ 360

def ad_action_orthogonality (A : ℝ) (B : ℕ) (C : ℝ) : ℝ := (576 * ceil_t_pow A B 72 ^ elliptic_torsion_conjecture.nat_index_eq + C) ^ 4

theorem growth_bound_6d (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (k : ℕ) (c : ℝ) :
    6 * c ^ 2 * (360 * (elliptic_torsion_conjecture.power_bound_property A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
      6 * c ^ 2 * (360 * ceil_t_pow A B 6 ^ (k + 2)) ^ 360 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
  have hk := dimension_bound_multiplicative A hA B 6 d hd
  have hK0 : (0 : ℝ) ≤ (elliptic_torsion_conjecture.power_bound_property A B (6 * d) : ℝ) := Nat.cast_nonneg _
  have degree_le_x := dimension_bound_nonneg A hA B 6
  have s1 : (elliptic_torsion_conjecture.power_bound_property A B (6 * d) : ℝ) ^ (k + 2) ≤
      ceil_t_pow A B 6 ^ (k + 2) * (d : ℝ) ^ ((B + 4) * (k + 2)) := by
    calc (elliptic_torsion_conjecture.power_bound_property A B (6 * d) : ℝ) ^ (k + 2) ≤ (ceil_t_pow A B 6 * (d : ℝ) ^ (B + 4)) ^ (k + 2) :=
          pow_le_pow_left₀ hK0 hk _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have s2 : (360 * (elliptic_torsion_conjecture.power_bound_property A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
      (360 * ceil_t_pow A B 6 ^ (k + 2)) ^ 360 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
    calc (360 * (elliptic_torsion_conjecture.power_bound_property A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
          (360 * (ceil_t_pow A B 6 ^ (k + 2) * (d : ℝ) ^ ((B + 4) * (k + 2)))) ^ 360 := by
          apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hK0 _))
          linarith
      _ = _ := by rw [← mul_assoc, mul_pow, ← pow_mul]
  have reduction_coordinate_height_dichotomy : (0 : ℝ) ≤ 6 * c ^ 2 := by positivity
  calc 6 * c ^ 2 * (360 * (elliptic_torsion_conjecture.power_bound_property A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
        6 * c ^ 2 * ((360 * ceil_t_pow A B 6 ^ (k + 2)) ^ 360 *
          (d : ℝ) ^ ((B + 4) * (k + 2) * 360)) := mul_le_mul_of_nonneg_left s2 reduction_coordinate_height_dichotomy
    _ = _ := (mul_assoc _ _ _).symm

theorem bound_by_torsion_dimension_growth_bound_2 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) :
    torsion_bound_explicit A B d ≤ computable_add_self A B * (d : ℝ) ^ sum_lo_sq_times B := by
  unfold torsion_bound_explicit computable_add_self sum_lo_sq_times
  have e : (2 * elliptic_torsion_conjecture.one_hundred_eighty) = ((360 : ℕ) : ℝ) := by norm_num [elliptic_torsion_conjecture.one_hundred_eighty]
  rw [e, Real.rpow_natCast]
  have e2 : ((360 : ℕ) : ℝ) = 360 := by norm_num
  rw [e2]
  exact growth_bound_6d A hA B d hd elliptic_torsion_conjecture.nat_index_eq elliptic_torsion_conjecture.ten_to_1800

theorem growth_bound_72d (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    (8 * (72 * (d : ℝ)) * (elliptic_torsion_conjecture.power_bound_property A B (72 * d) : ℝ) ^ k + C) ^ 4 ≤
      (576 * ceil_t_pow A B 72 ^ k + C) ^ 4 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk := dimension_bound_multiplicative A hA B 72 d hd
  have hK0 : (0 : ℝ) ≤ (elliptic_torsion_conjecture.power_bound_property A B (72 * d) : ℝ) := Nat.cast_nonneg _
  have degree_le_x := dimension_bound_nonneg A hA B 72
  set P : ℕ := 1 + (B + 4) * k with hP
  have h_divisor_2 : (1 : ℝ) ≤ (d : ℝ) ^ P := one_le_pow₀ hD
  have s1 : (elliptic_torsion_conjecture.power_bound_property A B (72 * d) : ℝ) ^ k ≤
      ceil_t_pow A B 72 ^ k * (d : ℝ) ^ ((B + 4) * k) := by
    calc (elliptic_torsion_conjecture.power_bound_property A B (72 * d) : ℝ) ^ k ≤ (ceil_t_pow A B 72 * (d : ℝ) ^ (B + 4)) ^ k :=
          pow_le_pow_left₀ hK0 hk _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hPe : (d : ℝ) ^ P = (d : ℝ) * (d : ℝ) ^ ((B + 4) * k) := by
    rw [hP, pow_add, pow_one]
  have hkp : 0 ≤ ceil_t_pow A B 72 ^ k := pow_nonneg degree_le_x _
  have moller_character_formula : (0 : ℝ) ≤ d := by linarith
  have s2 : 8 * (72 * (d : ℝ)) * (elliptic_torsion_conjecture.power_bound_property A B (72 * d) : ℝ) ^ k + C ≤
      (576 * ceil_t_pow A B 72 ^ k + C) * (d : ℝ) ^ P := by
    have t1 : 8 * (72 * (d : ℝ)) * (elliptic_torsion_conjecture.power_bound_property A B (72 * d) : ℝ) ^ k ≤
        576 * (d : ℝ) * (ceil_t_pow A B 72 ^ k * (d : ℝ) ^ ((B + 4) * k)) := by
      have := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 576 * (d : ℝ))
      linarith
    have t2 : C ≤ C * (d : ℝ) ^ P := le_mul_of_one_le_right hC h_divisor_2
    rw [add_mul, hPe]
    rw [hPe] at t2
    nlinarith
  have s0 : 0 ≤ 8 * (72 * (d : ℝ)) * (elliptic_torsion_conjecture.power_bound_property A B (72 * d) : ℝ) ^ k + C := by positivity
  have hle : P * 4 ≤ (B + 4) * (k + 2) * 360 := by
    rw [hP]
    nlinarith [Nat.zero_le ((B + 4) * k)]
  calc (8 * (72 * (d : ℝ)) * (elliptic_torsion_conjecture.power_bound_property A B (72 * d) : ℝ) ^ k + C) ^ 4 ≤
        ((576 * ceil_t_pow A B 72 ^ k + C) * (d : ℝ) ^ P) ^ 4 := pow_le_pow_left₀ s0 s2 _
    _ = (576 * ceil_t_pow A B 72 ^ k + C) ^ 4 * (d : ℝ) ^ (P * 4) := by rw [mul_pow, ← pow_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hle)
      positivity

theorem bound_by_torsion_dimension_growth_bound_3 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) :
    valuation_shifted_count A B d C ≤ ad_action_orthogonality A B C * (d : ℝ) ^ sum_lo_sq_times B := by
  unfold valuation_shifted_count ad_action_orthogonality sum_lo_sq_times
  exact growth_bound_72d A hA B d hd C hC elliptic_torsion_conjecture.nat_index_eq

theorem nonneg_torsion_dimension_growth_bound_2 (A : ℝ) (hA : 0 ≤ A) (B : ℕ) : 0 ≤ computable_add_self A B := by
  unfold computable_add_self
  have := dimension_bound_nonneg A hA B 6
  have : 0 ≤ 360 * ceil_t_pow A B 6 ^ (elliptic_torsion_conjecture.nat_index_eq + 2) := by positivity
  positivity

theorem nonneg_torsion_dimension_growth_bound_3 (A : ℝ) (B : ℕ) (C : ℝ) : 0 ≤ ad_action_orthogonality A B C := by
  unfold ad_action_orthogonality
  positivity

theorem main_implication_chain_9 : abc_analytic_foundation.G.main_implication_chain_cm_elliptic_curves_and_torsion_bounds := by
  intro field_descent_to_valuation h_implication_3
  obtain ⟨C, valuation_compat_3, hC⟩ := h_implication_3
  intro B
  have transition_matrix_existence : 0 < sum_lo_sq_times B := by
    unfold sum_lo_sq_times
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by norm_num)
  refine ⟨(sum_lo_sq_times B : ℝ), by exact_mod_cast transition_matrix_existence, fun A hA hU => ?_⟩
  have h_poly_coeff_nonneg : 0 ≤ A := by linarith
  have h1 := nonneg_torsion_dimension_growth_bound_2 A h_poly_coeff_nonneg B
  have h2 := nonneg_torsion_dimension_growth_bound_3 A B C
  refine ⟨1 + computable_add_self A B + ad_action_orthogonality A B C, by linarith, fun F hF => ?_⟩
  have hd : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have mul_ineq : (0 : ℝ) ≤ (Module.finrank ℚ F : ℝ) ^ sum_lo_sq_times B := by positivity
  rw [Real.rpow_natCast]
  refine ⟨fun x y N hx hy homogeneous_component_mul_of_homogeneous hr => ?_, fun x hx homogeneous_component_mul_of_homogeneous => ?_⟩
  · have := field_descent_to_valuation A B hA hU F hF x y N hx hy homogeneous_component_mul_of_homogeneous hr
    have := bound_by_torsion_dimension_growth_bound_2 A h_poly_coeff_nonneg B _ hd
    nlinarith
  · obtain ⟨N, hN2, hN, hr⟩ := hC A B hA hU F hF x hx homogeneous_component_mul_of_homogeneous
    refine ⟨N, hN2, ?_, hr⟩
    have := bound_by_torsion_dimension_growth_bound_3 A h_poly_coeff_nonneg B _ hd C valuation_compat_3
    nlinarith

end

end abc_analytic_foundation.G.torsion_dimension_growth_bound

namespace abc_analytic_foundation.G

theorem main_implication_chain_instance_cm_elliptic_curves_and_torsion_bounds : abc_analytic_foundation.G.main_implication_chain_cm_elliptic_curves_and_torsion_bounds := abc_analytic_foundation.G.torsion_dimension_growth_bound.main_implication_chain_9

end abc_analytic_foundation.G
