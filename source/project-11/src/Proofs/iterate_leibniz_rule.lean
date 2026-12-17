import Proofs.wronskian_homogenization_setup

noncomputable section
namespace multivariate_polynomial_homogeneous.heights_valuations_kahler
open Polynomial

section
variable {K : Type} [Field K]

private theorem coeff_of_derivative_map (u : K[X][X]) (n : ℕ) :
    (formal_derivative_x u).coeff n = derivative (u.coeff n) := by
  classical
  simp only [formal_derivative_x, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq',
    mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> simp [h]

private theorem derivative_map_sub (u v : K[X][X]) : formal_derivative_x (u - v) = formal_derivative_x u - formal_derivative_x v :=
  Polynomial.ext fun n => by simp only [coeff_of_derivative_map, coeff_sub, derivative_sub]

private theorem derivative_map_mul (u v : K[X][X]) : formal_derivative_x (u * v) = formal_derivative_x u * v + u * formal_derivative_x v :=
  Polynomial.ext fun n => by
    simp only [coeff_add, coeff_of_derivative_map, coeff_mul, derivative_sum, derivative_mul,
      Finset.sum_add_distrib]

private theorem frobenius_map_sub_root_height_bound_homogenization (G u v : K[X][X]) :
    iterated_mod_degree_shift G (u - v) = iterated_mod_degree_shift G u - iterated_mod_degree_shift G v := by
  simp only [iterated_mod_degree_shift, derivative_map_sub, derivative_sub]; ring

private theorem frobenius_map_mul (G u v : K[X][X]) :
    iterated_mod_degree_shift G (u * v) = iterated_mod_degree_shift G u * v + u * iterated_mod_degree_shift G v := by
  simp only [iterated_mod_degree_shift, derivative_map_mul, derivative_mul]; ring

private theorem frobenius_map_self_zero (G : K[X][X]) : iterated_mod_degree_shift G G = 0 := by
  simp only [iterated_mod_degree_shift]; ring

private theorem frobenius_map_pow (G u : K[X][X]) (n : ℕ) :
    iterated_mod_degree_shift G (u ^ n) = n * u ^ (n - 1) * iterated_mod_degree_shift G u := by
  induction n with
  | zero =>
    have h : formal_derivative_x (1 : K[X][X]) = 0 := Polynomial.ext fun n => by
      rw [coeff_of_derivative_map, coeff_one]; split_ifs <;> simp
    simp [iterated_mod_degree_shift, h]
  | succ n ih =>
    rw [pow_succ, frobenius_map_mul, ih]
    cases n <;> simp [pow_succ]
    ring

private theorem frobenius_semilinear_pth_power_zero (p : ℕ) [CharP K p] (G u : K[X][X]) :
    iterated_mod_degree_shift G (u ^ p) = 0 := by
  rw [frobenius_map_pow, CharP.cast_eq_zero, zero_mul, zero_mul]

private theorem frobenius_map_divisibility_root_height_bound_homogenization {G x : K[X][X]} (h : G ∣ x) : G ∣ iterated_mod_degree_shift G x := by
  obtain ⟨y, rfl⟩ := h
  rw [frobenius_map_mul, frobenius_map_self_zero, zero_mul, zero_add]
  exact dvd_mul_right G _

theorem divisibility_pair.iterated_mod_degree_shift {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : setup_conditions_root_height_bound_homogenization p a N G b c Δ) {q qs vanishing_of_t_entries R R' : K[X][X]}
    (h : divisibility_pair p G b c Δ q qs vanishing_of_t_entries R R') :
    divisibility_pair p G b c Δ
      (iterated_mod_degree_shift G q - derivative G * c_x_pow_p_minus_one p * vanishing_of_t_entries + formal_derivative_x G * X ^ (p - 1) * qs)
      (iterated_mod_degree_shift G qs) (iterated_mod_degree_shift G vanishing_of_t_entries)
      (iterated_mod_degree_shift G R - derivative G * c_x_pow_p_minus_one p * R') (iterated_mod_degree_shift G R') := by
  obtain ⟨h₁, h₂⟩ := h
  have hΔ : heights_valuations_kahler.iterated_mod_degree_shift G (C (Δ ^ p)) = 0 := by
    rw [map_pow]; exact frobenius_semilinear_pth_power_zero p G _
  have hb := frobenius_semilinear_pth_power_zero p G b
  have h_aeval_ne_zero := frobenius_semilinear_pth_power_zero p G (formal_derivative_x G)
  have hc : heights_valuations_kahler.iterated_mod_degree_shift G c =
      derivative G * formal_derivative_x G ^ p * c_x_pow_p_minus_one p - formal_derivative_x G * derivative G ^ p * X ^ (p - 1) := by
    simp only [heights_valuations_kahler.iterated_mod_degree_shift, hA.deriv_eq_x, hA.formal_deriv_rule]; ring
  have hF : G ∣ C (Δ ^ p) - b ^ p * derivative G ^ p := by
    rw [map_pow, ← mul_pow, ← sub_pow_char]
    exact dvd_pow hA.divisibility_condition (Fact.out : p.Prime).ne_zero
  constructor
  · have key : C (Δ ^ p) * (heights_valuations_kahler.iterated_mod_degree_shift G q - derivative G * c_x_pow_p_minus_one p * vanishing_of_t_entries +
          formal_derivative_x G * X ^ (p - 1) * qs) - b ^ p * c * heights_valuations_kahler.iterated_mod_degree_shift G qs -
          (heights_valuations_kahler.iterated_mod_degree_shift G R - derivative G * c_x_pow_p_minus_one p * R') =
        heights_valuations_kahler.iterated_mod_degree_shift G (C (Δ ^ p) * q - b ^ p * c * qs - R) -
          derivative G * c_x_pow_p_minus_one p * (C (Δ ^ p) * vanishing_of_t_entries - b ^ p * formal_derivative_x G ^ p * qs - R') +
          formal_derivative_x G * X ^ (p - 1) * qs * (C (Δ ^ p) - b ^ p * derivative G ^ p) := by
      simp only [frobenius_map_sub_root_height_bound_homogenization, frobenius_map_mul, hΔ, hb, hc]; ring
    rw [key]
    exact dvd_add (dvd_sub (frobenius_map_divisibility_root_height_bound_homogenization h₁) (dvd_mul_of_dvd_right h₂ _))
      (dvd_mul_of_dvd_right hF _)
  · convert frobenius_map_divisibility_root_height_bound_homogenization h₂ using 1
    simp only [frobenius_map_sub_root_height_bound_homogenization, frobenius_map_mul, hΔ, hb, h_aeval_ne_zero]; ring

theorem divisibility_pair.le_mul_left_mono {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs vanishing_of_t_entries R R' : K[X][X]} (w : K[X][X]) (h : divisibility_pair p G b c Δ q qs vanishing_of_t_entries R R') :
    divisibility_pair p G b c Δ (w * q) (w * qs) (w * vanishing_of_t_entries) (w * R) (w * R') := by
  constructor
  · convert dvd_mul_of_dvd_right h.1 w using 1; ring
  · convert dvd_mul_of_dvd_right h.2 w using 1; ring

theorem divisibility_pair.add {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]}
    {q qs vanishing_of_t_entries R R' q₂ h_vanishing_cond h_q2 R₂ R₂' : K[X][X]} (h : divisibility_pair p G b c Δ q qs vanishing_of_t_entries R R')
    (h₂ : divisibility_pair p G b c Δ q₂ h_vanishing_cond h_q2 R₂ R₂') :
    divisibility_pair p G b c Δ (q + q₂) (qs + h_vanishing_cond) (vanishing_of_t_entries + h_q2) (R + R₂) (R' + R₂') := by
  constructor
  · convert dvd_add h.1 h₂.1 using 1; ring
  · convert dvd_add h.2 h₂.2 using 1; ring

theorem trivial_root_height_bound_homogenization {K : Type} [Field K] {p : ℕ} {G b c : K[X][X]} {Δ : K[X]} :
    divisibility_pair p G b c Δ 1 0 0 (C (Δ ^ p)) 0 := by
  constructor <;> simp

end

end multivariate_polynomial_homogeneous.heights_valuations_kahler
