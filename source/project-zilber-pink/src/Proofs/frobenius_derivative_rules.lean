import Proofs.polynomial_divisibility_conditions

noncomputable section
namespace bounded_height_framework.D
open Polynomial

section
variable {K : Type} [Field K]

private theorem coeff_derivative_univariate (u : K[X][X]) (n : ℕ) : (dot_product_eval u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [dot_product_eval, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, derivative_zero]

private theorem derivative_add_root_height_bounds_3_3 (u v : K[X][X]) : dot_product_eval (u + v) = dot_product_eval u + dot_product_eval v :=
  Polynomial.ext fun n => by simp only [coeff_derivative_univariate, coeff_add, derivative_add]

private theorem derivative_subtractive_root_height_bounds_3 (u v : K[X][X]) : dot_product_eval (u - v) = dot_product_eval u - dot_product_eval v :=
  Polynomial.ext fun n => by simp only [coeff_derivative_univariate, coeff_sub, derivative_sub]

private theorem derivative_levniz_rule_root_height_bounds_3 (u v : K[X][X]) : dot_product_eval (u * v) = dot_product_eval u * v + u * dot_product_eval v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, coeff_derivative_univariate, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

private theorem frobenius_additive_root_height_bounds_3 (G u v : K[X][X]) : zero_linear_map G (u + v) = zero_linear_map G u + zero_linear_map G v := by
  simp only [zero_linear_map, derivative_add_root_height_bounds_3_3, derivative_add]; ring

private theorem frobenius_subtractive (G u v : K[X][X]) : zero_linear_map G (u - v) = zero_linear_map G u - zero_linear_map G v := by
  simp only [zero_linear_map, derivative_subtractive_root_height_bounds_3, derivative_sub]; ring

private theorem frobenius_levniz_rule (G u v : K[X][X]) : zero_linear_map G (u * v) = zero_linear_map G u * v + u * zero_linear_map G v := by
  simp only [zero_linear_map, derivative_levniz_rule_root_height_bounds_3, derivative_mul]; ring

private theorem frobenius_of_self_is_zero (G : K[X][X]) : zero_linear_map G G = 0 := by
  simp only [zero_linear_map]; ring

private theorem frobenius_power_rule (G u : K[X][X]) (n : ℕ) :
    zero_linear_map G (u ^ (n + 1)) = ((n : K[X][X]) + 1) * u ^ n * zero_linear_map G u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, frobenius_levniz_rule, ih]; push_cast; ring

private theorem frobenius_pth_power_zero (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) : zero_linear_map G (u ^ p) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  have hp : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
  rw [hn] at hp
  push_cast at hp
  rw [hn, frobenius_power_rule, hp, zero_mul, zero_mul]

private theorem frobenius_divisibility_root_height_bounds_3 {G x : K[X][X]} (h : G ∣ x) : G ∣ zero_linear_map G x := by
  obtain ⟨y, rfl⟩ := h
  rw [frobenius_levniz_rule, frobenius_of_self_is_zero, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem homogeneous_polynomial_eval_closure : closure_properties_root_height_bounds_3 := by
  intro K _ p _ _ a N G b c Δ h
  have h_aeval_eq_4 : zero_linear_map G (C (Δ ^ p)) = 0 := by rw [map_pow]; exact frobenius_pth_power_zero p G _
  have uniform_height_bound_for_large_k : zero_linear_map G (b ^ p) = 0 := frobenius_pth_power_zero p G b
  have hgp : zero_linear_map G (dot_product_eval G ^ p) = 0 := frobenius_pth_power_zero p G (dot_product_eval G)
  have hc : zero_linear_map G c = derivative G * dot_product_eval G ^ p * top_level_sigma_equals_base p - dot_product_eval G * derivative G ^ p * X ^ (p - 1) := by
    simp only [zero_linear_map, h.cs, h.matrix_entry_bound_conjTranspose]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    have e : C (Δ ^ p) - b ^ p * derivative G ^ p = (C Δ - b * derivative G) ^ p := by
      rw [sub_pow_char, mul_pow, map_pow]
    rw [e]
    exact dvd_pow h.hb (Fact.out : p.Prime).ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro q qs finite_tiling_existence R R' ⟨hA, hB⟩
    constructor
    · have h1 := frobenius_divisibility_root_height_bounds_3 hA
      have e1 : zero_linear_map G (C (Δ ^ p) * q - b ^ p * c * qs - R) =
          C (Δ ^ p) * zero_linear_map G q - b ^ p * (zero_linear_map G c * qs + c * zero_linear_map G qs) - zero_linear_map G R := by
        simp only [frobenius_subtractive, frobenius_levniz_rule, h_aeval_eq_4, uniform_height_bound_for_large_k]; ring
      have key : C (Δ ^ p) * (zero_linear_map G q - derivative G * top_level_sigma_equals_base p * finite_tiling_existence + dot_product_eval G * X ^ (p - 1) * qs) -
          b ^ p * c * zero_linear_map G qs - (zero_linear_map G R - derivative G * top_level_sigma_equals_base p * R') =
          zero_linear_map G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
            derivative G * top_level_sigma_equals_base p * (C (Δ ^ p) * finite_tiling_existence - b ^ p * dot_product_eval G ^ p * qs - R') +
            dot_product_eval G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
        rw [e1, hc]; ring
      rw [key]
      exact dvd_add (dvd_sub h1 (dvd_mul_of_dvd_right hB _)) (dvd_mul_of_dvd_right hF _)
    · have h2 := frobenius_divisibility_root_height_bounds_3 hB
      have e2 : zero_linear_map G (C (Δ ^ p) * finite_tiling_existence - b ^ p * dot_product_eval G ^ p * qs - R') =
          C (Δ ^ p) * zero_linear_map G finite_tiling_existence - b ^ p * dot_product_eval G ^ p * zero_linear_map G qs - zero_linear_map G R' := by
        simp only [frobenius_subtractive, frobenius_levniz_rule, h_aeval_eq_4, uniform_height_bound_for_large_k, hgp]; ring
      rwa [e2] at h2
  · rintro w q qs finite_tiling_existence R R' ⟨hA, hB⟩
    constructor
    · convert dvd_mul_of_dvd_right hA w using 1; ring
    · convert dvd_mul_of_dvd_right hB w using 1; ring
  · rintro q qs finite_tiling_existence R R' q₂ h_vanishing_cond h_q2 R₂ R₂' ⟨hA, hB⟩ ⟨hA₂, hB₂⟩
    constructor
    · convert dvd_add hA hA₂ using 1; ring
    · convert dvd_add hB hB₂ using 1; ring
  · constructor <;> simp

end

end bounded_height_framework.D
