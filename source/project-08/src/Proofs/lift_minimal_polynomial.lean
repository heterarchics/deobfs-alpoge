module
public import Proofs.integral_point_height_bounds
import Proofs.frobenius_twist_nonvanishing
import Proofs.logarithmic_height_integral_bound
import Proofs.log_height_bounds_2
import Proofs.iterated_function_lower_bound
import Proofs.integral_log_inequality

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4.matrix_filtration_data valuation_height_bounds_4.heights_valuations_kahler

theorem lift_preserves_minimal_polynomial_property_integral_point_heights_3 : lift_preserves_minimal_polynomial_property_integral_point_heights_2 := by
  intro G G' hGG' braid_vector fib n hn r φ H m T hφ hH hm hT hcard
  have one_le_h : 1 ≤ H := by
    obtain ⟨j, hj⟩ : ∃ j, φ.coeff j ≠ 0 := by
      by_contra h
      push Not at h
      have : φ = 0 := Polynomial.ext fun j => by simp [h j]
      exact not_squarefree_zero (R := ℚ[X]) (by simpa [this] using hφ.1)
    have := hH j
    have : (1 : ℤ) ≤ |φ.coeff j| := Int.one_le_abs hj
    omega
  obtain ⟨hb1, hb2, h_growth_bound_11⟩ := iterated_function_lower_bounds hGG'.1 hn r
  have hG' := hGG'.2 (n + r)
  set good := {p ∈ T | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ homogeneous_form_eval_integral_point_heights (n - 1) (n • φ - X * derivative φ) p.1 p.2 ≠ 0}
    with cone_satisfaction
  have g_lt_encard : (G (2 * n + r + 6) : ℕ∞) < (Prod.fst '' good).encard :=
    many_coprime_points_imply_nonvanishing hn hφ hT (lt_of_le_of_lt (by exact_mod_cast hb1.trans hG') hcard)
  obtain ⟨q, ⟨p, ⟨hpT, hx, hy, phi_x_none_eq⟩, rfl⟩, h_j_bound_2⟩ := fib (2 * n + r + 6) (Fin (n + 1) ⊕ Fin 2) Unit (Fin 3)
    (integral_polynomial_system n) (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    (fun i => ⟨(integral_sequence_ball_containment n i).1.trans (by omega),
      (integral_sequence_ball_containment n i).2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩) ℚ trivial
    (integral_assignment n φ m) ((fun p : ℤ × ℤ => (def_homogeneous_component_map p.1 p.2, def_matrix_entry_from_eval n φ p.1 p.2)) '' good)
    (by
      rintro _ ⟨p, ⟨hpT, -, -, hΦ⟩, rfl⟩
      exact integral_polynomial_derivative_pair_relation (by omega) (hT p hpT).1 hΦ)
    (by
      intro P hP total_coeff_degree
      obtain ⟨_, ⟨a, ⟨p, hp, rfl⟩, rfl⟩, kernel_nonzero⟩ := nonzero_eval_exists
        (S := (Int.cast : ℤ → ℚ) '' (Prod.fst '' good)) (by rwa [Int.cast_injective.encard_image]) hP total_coeff_degree
      exact ⟨_, ⟨p, hp, rfl⟩, kernel_nonzero⟩)
  dsimp only at h_j_bound_2
  obtain ⟨R, r_nonneg, h_eventually_bound, h_braid_last⟩ := braid_vector n hn φ H hφ hH
  set A : ℕ := G n with hA
  have hA1 : 1 ≤ A := (Nat.one_le_pow _ _ (by omega)).trans (hGG'.1.2 n)
  have ideal_restriction_norm_bound := logarithmic_height_bound_integral_point_heights (by omega) hm hx hy (hT p hpT).1 phi_x_none_eq r_nonneg
    ((h_braid_last p.1 p.2).1 (hT p hpT).2) (B := (A : ℝ) * (H : ℝ) ^ A)
    (by exact_mod_cast (h_braid_last p.1 p.2).2) h_j_bound_2
  have h_log_height_sum := sum_log_height_bound_integral_point_heights (n := n) (x := p.1) (by omega) one_le_h hH hm hy
  rw [Module.finrank_self, Rat.numberField_discr, show 2 * n + r + 6 + 1 = 2 * n + r + 7 by omega] at ideal_restriction_norm_bound
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one] at ideal_restriction_norm_bound
  set M : ℝ := max |(p.1 : ℝ)| |(p.2 : ℝ)| with hM
  have hM1 : 1 ≤ M := le_max_of_le_right (by exact_mod_cast Int.one_le_abs hy)
  set L := Real.log M with hL
  have l_pos : 0 ≤ L := Real.log_nonneg hM1
  have h_alg_indep_apply : (0 : ℝ) < H := by exact_mod_cast one_le_h
  have h_poly_coeff_nonneg : (0 : ℝ) < A := by exact_mod_cast hA1
  have log_b_nonneg : Real.log ((A : ℝ) * (H : ℝ) ^ A) = Real.log A + A * Real.log H := by
    rw [Real.log_mul h_poly_coeff_nonneg.ne' (pow_ne_zero _ h_alg_indep_apply.ne'), Real.log_pow]
  have h_log_pow_eq : Real.log |(R : ℝ)| ≤ Real.log A + A * Real.log H := by
    rw [← log_b_nonneg]
    exact Real.log_le_log (by exact_mod_cast abs_pos.2 r_nonneg) (by exact_mod_cast h_eventually_bound)
  have log_two_m_eq : Real.log (2 * M) = Real.log 2 + L := Real.log_mul two_ne_zero (by positivity)
  set K : ℝ := (G (2 * n + r + 7) : ℝ) with hK
  set k : ℝ := 2 * n + r + 7 with hk
  have h_k_pos : 0 < k := by positivity
  have hk' : ((2 * n + r + 6 : ℕ) : ℝ) + 1 = k := by push_cast; ring
  rw [hk'] at ideal_restriction_norm_bound
  have hn2 : (1 : ℝ) ≤ n - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have key : (r : ℝ) * L ≤ (2 * k * Real.log A + Real.log n + 4 * Real.log 2 + k * K) + Real.log |(m : ℝ)| +
      (2 * k * A + n + 1) * Real.log H := by
    have h1 : ((n : ℝ) - 2) * L - 2 * (Real.log A + A * Real.log H) ≤ 1 / k * (((n : ℝ) + 1) * Real.log H +
        Real.log |(m : ℝ)| + Real.log n + 4 * (Real.log 2 + L)) + K := by
      have e := mul_le_mul_of_nonneg_left h_log_height_sum (by positivity : (0 : ℝ) ≤ 1 / k)
      rw [log_two_m_eq] at e
      linarith
    have h2 : k * (((n : ℝ) - 2) * L) - 2 * k * (Real.log A + A * Real.log H) ≤ ((n : ℝ) + 1) * Real.log H +
        Real.log |(m : ℝ)| + Real.log n + 4 * (Real.log 2 + L) + k * K := by
      have e := mul_le_mul_of_nonneg_left h1 h_k_pos.le
      have e' : k * (1 / k * (((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n +
          4 * (Real.log 2 + L)) + K) = ((n : ℝ) + 1) * Real.log H + Real.log |(m : ℝ)| + Real.log n +
          4 * (Real.log 2 + L) + k * K := by
        field_simp
      rw [e'] at e
      linarith
    have h3 : (r : ℝ) * L + 4 * L ≤ k * (((n : ℝ) - 2) * L) := by
      have e : (r : ℝ) + 4 ≤ k * ((n : ℝ) - 2) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right e l_pos]
    nlinarith
  have ha : (1 : ℤ) ≤ max |p.1| |p.2| := le_max_of_le_right (Int.one_le_abs hy)
  refine ⟨p, hpT, integral_bound_exponential_log ha hm one_le_h (γ := 2 * k * Real.log A + Real.log n + 4 * Real.log 2 + k * K)
    (β := 2 * k * A + n + 1) ?_ ?_ ?_⟩
  · have e : 2 * k * Real.log A + Real.log n + 4 * Real.log 2 + k * K = ((2 * (2 * n + r + 7) : ℕ) : ℝ) *
        Real.log A + Real.log n + ((4 : ℕ) : ℝ) * Real.log 2 + (((2 * n + r + 7) * G (2 * n + r + 7) : ℕ) : ℝ) * 1 := by
      rw [hk, hK]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log h_poly_coeff_nonneg, Real.exp_log (by exact_mod_cast (by omega : 0 < n)), Real.exp_log two_pos]
    have eval_rename_sum_inr_eq_aeval_map : Real.exp 1 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) ≤ (3 : ℝ) ^ ((2 * n + r + 7) * G (2 * n + r + 7)) :=
      pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
    have bounded_rational_projection_from_linear_map : ((A ^ (2 * (2 * n + r + 7)) * n * 16 * 3 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) : ℕ) : ℝ) ≤
        G' (n + r) := by exact_mod_cast hb2.trans hG'
    have bounded_height_and_index_main_implication : (A : ℝ) ^ (2 * (2 * n + r + 7)) * n * 2 ^ 4 * Real.exp 1 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) ≤
        (A : ℝ) ^ (2 * (2 * n + r + 7)) * n * 2 ^ 4 * 3 ^ ((2 * n + r + 7) * G (2 * n + r + 7)) :=
      mul_le_mul_of_nonneg_left eval_rename_sum_inr_eq_aeval_map (by positivity)
    push_cast at bounded_rational_projection_from_linear_map
    norm_num at bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication ⊢
    linarith
  · have e : ((2 * (2 * n + r + 7) * A + n + 1 : ℕ) : ℝ) ≤ G' (n + r) := by exact_mod_cast h_growth_bound_11.trans hG'
    rw [hk]
    push_cast at e
    linarith
  · have e : Real.log ((max |p.1| |p.2| : ℤ) : ℝ) = L := by
      rw [hL, hM]
      push_cast
      rfl
    rw [e]
    linarith

end valuation_height_bounds_4.Integral
