import Proofs.irreducibility_degree_bounds

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open bounded_height_framework.D hiding polynomial_system_hypotheses cost_structure ceiling_quotient_formula arithmetic_expression_p_a_N closure_properties_root_height_bounds_3 nondivisibility_under_bound matrix_column_space existence_with_degree_constraints nonvanishing_factorization coefficient_congruence_refinement
open Polynomial

section
variable {K : Type} [Field K]

private theorem derivative_coeff_root_height_bounds_3_4 (u : K[X][X]) (n : ℕ) : (coeff_derivative_sum u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [coeff_derivative_sum, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [mem_support_iff, not_not] at h
    rw [h, derivative_zero]

private theorem derivative_additive_root_height_bounds_3_4 (u v : K[X][X]) : coeff_derivative_sum (u + v) = coeff_derivative_sum u + coeff_derivative_sum v :=
  Polynomial.ext fun n => by simp only [derivative_coeff_root_height_bounds_3_4, coeff_add, derivative_add]

private theorem derivative_subtractive_root_height_bounds_3 (u v : K[X][X]) : coeff_derivative_sum (u - v) = coeff_derivative_sum u - coeff_derivative_sum v :=
  Polynomial.ext fun n => by simp only [derivative_coeff_root_height_bounds_3_4, coeff_sub, derivative_sub]

private theorem derivative_levniz_rule_root_height_bounds_3 (u v : K[X][X]) : coeff_derivative_sum (u * v) = coeff_derivative_sum u * v + u * coeff_derivative_sum v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, derivative_coeff_root_height_bounds_3_4, coeff_mul, derivative_sum, derivative_mul, Finset.sum_add_distrib]

private theorem frobenius_additive_root_height_bounds_3 (G u v : K[X][X]) : wronskian_like_expression_root_height_bounds_3_3 G (u + v) = wronskian_like_expression_root_height_bounds_3_3 G u + wronskian_like_expression_root_height_bounds_3_3 G v := by
  simp only [wronskian_like_expression_root_height_bounds_3_3, derivative_additive_root_height_bounds_3_4, derivative_add]; ring

private theorem frobenius_subtractive (G u v : K[X][X]) : wronskian_like_expression_root_height_bounds_3_3 G (u - v) = wronskian_like_expression_root_height_bounds_3_3 G u - wronskian_like_expression_root_height_bounds_3_3 G v := by
  simp only [wronskian_like_expression_root_height_bounds_3_3, derivative_subtractive_root_height_bounds_3, derivative_sub]; ring

private theorem frobenius_levniz_rule (G u v : K[X][X]) : wronskian_like_expression_root_height_bounds_3_3 G (u * v) = wronskian_like_expression_root_height_bounds_3_3 G u * v + u * wronskian_like_expression_root_height_bounds_3_3 G v := by
  simp only [wronskian_like_expression_root_height_bounds_3_3, derivative_levniz_rule_root_height_bounds_3, derivative_mul]; ring

private theorem frobenius_of_self_is_zero (G : K[X][X]) : wronskian_like_expression_root_height_bounds_3_3 G G = 0 := by
  simp only [wronskian_like_expression_root_height_bounds_3_3]; ring

private theorem frobenius_power_rule (G u : K[X][X]) (n : ℕ) :
    wronskian_like_expression_root_height_bounds_3_3 G (u ^ (n + 1)) = ((n : K[X][X]) + 1) * u ^ n * wronskian_like_expression_root_height_bounds_3_3 G u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, frobenius_levniz_rule, ih]; push_cast; ring

private theorem frobenius_pth_power_zero (p : ℕ) [Fact p.Prime] [CharP K p] (G u : K[X][X]) : wronskian_like_expression_root_height_bounds_3_3 G (u ^ p) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos (Fact.out : p.Prime).pos).symm⟩
  have hp : ((p : ℕ) : K[X][X]) = 0 := CharP.cast_eq_zero _ p
  rw [hn] at hp
  push_cast at hp
  rw [hn, frobenius_power_rule, hp, zero_mul, zero_mul]

private theorem frobenius_divisibility_root_height_bounds_3 {G x : K[X][X]} (h : G ∣ x) : G ∣ wronskian_like_expression_root_height_bounds_3_3 G x := by
  obtain ⟨y, rfl⟩ := h
  rw [frobenius_levniz_rule, frobenius_of_self_is_zero, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem homogeneous_polynomial_eval_closure : closure_properties_root_height_bounds_3 := by
  intro K _ p _ _ a N G b c Δ h
  have h_aeval_eq_2 : wronskian_like_expression_root_height_bounds_3_3 G (C (Δ ^ p)) = 0 := by rw [map_pow]; exact frobenius_pth_power_zero p G _
  have uniform_height_bound_for_large_k : wronskian_like_expression_root_height_bounds_3_3 G (b ^ p) = 0 := frobenius_pth_power_zero p G b
  have hgp : wronskian_like_expression_root_height_bounds_3_3 G (coeff_derivative_sum G ^ p) = 0 := frobenius_pth_power_zero p G (coeff_derivative_sum G)
  have hc : wronskian_like_expression_root_height_bounds_3_3 G c = derivative G * coeff_derivative_sum G ^ p * point_to_local_hom p - coeff_derivative_sum G * derivative G ^ p * X ^ (p - 1) := by
    simp only [wronskian_like_expression_root_height_bounds_3_3, h.cs, h.norm_ratio_bound_special]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    have e : C (Δ ^ p) - b ^ p * derivative G ^ p = (C Δ - b * derivative G) ^ p := by
      rw [sub_pow_char, mul_pow, map_pow]
    rw [e]
    exact dvd_pow h.hb (Fact.out : p.Prime).ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro q qs vanishing_of_t_entries R R' ⟨hA, hB⟩
    constructor
    · have h1 := frobenius_divisibility_root_height_bounds_3 hA
      have e1 : wronskian_like_expression_root_height_bounds_3_3 G (C (Δ ^ p) * q - b ^ p * c * qs - R) =
          C (Δ ^ p) * wronskian_like_expression_root_height_bounds_3_3 G q - b ^ p * (wronskian_like_expression_root_height_bounds_3_3 G c * qs + c * wronskian_like_expression_root_height_bounds_3_3 G qs) - wronskian_like_expression_root_height_bounds_3_3 G R := by
        simp only [frobenius_subtractive, frobenius_levniz_rule, h_aeval_eq_2, uniform_height_bound_for_large_k]; ring
      have key : C (Δ ^ p) * (wronskian_like_expression_root_height_bounds_3_3 G q - derivative G * point_to_local_hom p * vanishing_of_t_entries + coeff_derivative_sum G * X ^ (p - 1) * qs) -
          b ^ p * c * wronskian_like_expression_root_height_bounds_3_3 G qs - (wronskian_like_expression_root_height_bounds_3_3 G R - derivative G * point_to_local_hom p * R') =
          wronskian_like_expression_root_height_bounds_3_3 G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
            derivative G * point_to_local_hom p * (C (Δ ^ p) * vanishing_of_t_entries - b ^ p * coeff_derivative_sum G ^ p * qs - R') +
            coeff_derivative_sum G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
        rw [e1, hc]; ring
      rw [key]
      exact dvd_add (dvd_sub h1 (dvd_mul_of_dvd_right hB _)) (dvd_mul_of_dvd_right hF _)
    · have h2 := frobenius_divisibility_root_height_bounds_3 hB
      have e2 : wronskian_like_expression_root_height_bounds_3_3 G (C (Δ ^ p) * vanishing_of_t_entries - b ^ p * coeff_derivative_sum G ^ p * qs - R') =
          C (Δ ^ p) * wronskian_like_expression_root_height_bounds_3_3 G vanishing_of_t_entries - b ^ p * coeff_derivative_sum G ^ p * wronskian_like_expression_root_height_bounds_3_3 G qs - wronskian_like_expression_root_height_bounds_3_3 G R' := by
        simp only [frobenius_subtractive, frobenius_levniz_rule, h_aeval_eq_2, uniform_height_bound_for_large_k, hgp]; ring
      rwa [e2] at h2
  · rintro w q qs vanishing_of_t_entries R R' ⟨hA, hB⟩
    constructor
    · convert dvd_mul_of_dvd_right hA w using 1; ring
    · convert dvd_mul_of_dvd_right hB w using 1; ring
  · rintro q qs vanishing_of_t_entries R R' q₂ h_vanishing_cond h_q2 R₂ R₂' ⟨hA, hB⟩ ⟨hA₂, hB₂⟩
    constructor
    · convert dvd_add hA hA₂ using 1; ring
    · convert dvd_add hB hB₂ using 1; ring
  · constructor <;> simp

end

end bounded_height_framework.irreducibility_height_bounds
