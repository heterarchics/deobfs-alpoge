module
public import Proofs.dual_lift_valuations

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual.Lift
open Module Polynomial IntermediateField
open scoped NNReal

namespace valuation_binomial_bounds

theorem valuation_of_nat_le_one_dual_lift_valuations {K : Type*} [Ring K] (u : Valuation K ℝ≥0) (n : ℕ) : u (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (u.map_add _ _).trans (max_le ih (by simp))

theorem binomial_coefficient_valuation_bound (s : ultrametric_data) (w : ℝ≥0) (hw : w ≤ 1) (hwp : w ^ (s.p - 1) = s.v (s.p : dual_algebraic_closure_Q)) {i : ℕ}
    (hi : i ≠ 0) : s.v ((s.p.choose i : ℕ) : dual_algebraic_closure_Q) ≤ w ^ (s.p - i) := by
  rcases lt_trichotomy i s.p with h | rfl | h
  · obtain ⟨m, hm⟩ := s.prime.dvd_choose_self hi h
    rw [hm, Nat.cast_mul, map_mul]
    calc s.v (s.p : dual_algebraic_closure_Q) * s.v (m : dual_algebraic_closure_Q) ≤ s.v (s.p : dual_algebraic_closure_Q) * 1 :=
          mul_le_mul_of_nonneg_left (valuation_of_nat_le_one_dual_lift_valuations _ m) zero_le
      _ = w ^ (s.p - 1) := by rw [mul_one, hwp]
      _ ≤ w ^ (s.p - i) := pow_le_pow_of_le_one zero_le hw (by omega)
  · simp
  · simp [Nat.choose_eq_zero_of_lt h]

end valuation_binomial_bounds

open valuation_binomial_bounds in
theorem lift_main_theorem : valuation_binomial_bounds := by
  intro h_intro_10 E F _ _ _ _ _ _ s v ζ z f total_coeff_degree boolean_component_weight hζ hz hzf hf
  have hp1 : 1 < s.p := s.prime.one_lt
  have hζ1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one hp1)
  set w := s.v (ζ - 1) with h_w_def
  have hw0 : w ≠ 0 := (Valuation.ne_zero_iff _).mpr hζ1
  have hwp : w ^ (s.p - 1) = s.v (s.p : dual_algebraic_closure_Q) := ((h_intro_10 s).2.2.2 s.p ζ s.prime hζ).1
  have hw1 : w < 1 := by
    by_contra h
    push_neg at h
    have h1 : 1 ≤ w ^ (s.p - 1) := one_le_pow₀ h
    rw [hwp] at h1
    exact absurd s.lt (not_lt.mpr h1)
  set b : F := algebraMap dual_algebraic_closure_Q F (ζ - 1) with b_def_2
  have hvb : v b = w := boolean_component_weight _
  have corollary_Q : b ≠ 0 := by
    intro h
    rw [h, map_zero] at hvb
    exact hw0 hvb.symm
  set main_upper_bound_expression : F := algebraMap E F f with in_tsch_eval
  have hvf : v main_upper_bound_expression = 1 := by
    have h : v (main_upper_bound_expression - 1) < 1 := lt_of_le_of_lt hf (pow_lt_one₀ zero_le hw1 (by omega))
    simpa using v.map_one_add_of_lt h
  have h_val_bound_5 : v z = 1 := by
    have h : v z ^ s.p = 1 ^ s.p := by rw [← map_pow, hzf, hvf, one_pow]
    exact (pow_left_inj₀ zero_le zero_le_one (by omega)).mp h
  set e : E := algebraMap dual_algebraic_closure_Q E (ζ - 1)⁻¹ with e_def
  have heF : algebraMap E F e = b⁻¹ := by
    rw [e_def, ← IsScalarTower.algebraMap_apply, map_inv₀]
  set y : F := (z - 1) / b with h_y_def_5
  set P : E[X] := (X + C e) ^ s.p - C (f * e ^ s.p) with h_p_def_2
  have h_map_composition : P.map (algebraMap E F) = (X + C b⁻¹) ^ s.p - C (main_upper_bound_expression * b⁻¹ ^ s.p) := by
    rw [h_p_def_2, in_tsch_eval, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_C, map_mul, map_pow, heF]
  have hyb : y + b⁻¹ = z * b⁻¹ := by
    rw [h_y_def_5, div_eq_mul_inv]
    ring
  have h_deriv_approx : aeval y P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, h_map_composition]
    simp only [eval_sub, eval_pow, eval_add, eval_X, eval_C]
    rw [hyb, mul_pow, hzf]
    ring
  have nat_degree_pow : ((X + C e) ^ s.p).natDegree = s.p := natDegree_pow_X_add_C _ _
  have p_eq_maximal_ideal : P.Monic := by
    rw [h_p_def_2]
    refine ((monic_X_add_C e).pow _).sub_of_left (degree_C_le.trans_lt ?_)
    rw [degree_eq_natDegree ((monic_X_add_C e).pow _).ne_zero, nat_degree_pow]
    exact_mod_cast s.prime.pos
  have hPdeg : P.natDegree ≤ s.p := by
    rw [h_p_def_2]
    refine (natDegree_sub_le _ _).trans ?_
    rw [nat_degree_pow, natDegree_C]
    exact max_le le_rfl (Nat.zero_le _)
  have hint : IsIntegral E y := ⟨P, p_eq_maximal_ideal, by rwa [aeval_def] at h_deriv_approx⟩
  have htop : E⟮y⟯ = ⊤ := by
    rw [eq_top_iff, ← hz, adjoin_simple_le_iff]
    have hz' : z = 1 + algebraMap E F (algebraMap dual_algebraic_closure_Q E (ζ - 1)) * y := by
      rw [← IsScalarTower.algebraMap_apply, ← b_def_2, h_y_def_5, mul_div_cancel₀ _ corollary_Q]
      ring
    rw [hz']
    exact add_mem (one_mem _) (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self E y))
  have exists_orthogonal_nilpotent_element : minpoly E y = P := by
    have h_deriv_degree_le : (minpoly E y).natDegree = s.p := by
      rw [← adjoin.finrank hint, htop, finrank_top', total_coeff_degree]
    exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) p_eq_maximal_ideal (minpoly.dvd E y h_deriv_approx)
      (by rw [h_deriv_degree_le]; exact hPdeg)).symm
  refine ⟨hint, htop, ?_, ?_⟩
  · intro i
    rw [exists_orthogonal_nilpotent_element, ← coeff_map, h_map_composition, coeff_sub, coeff_X_add_C_pow, coeff_C]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, ↓reduceIte]
      rw [show b⁻¹ ^ s.p - main_upper_bound_expression * b⁻¹ ^ s.p = b⁻¹ ^ s.p * (1 - main_upper_bound_expression) by ring, map_mul, map_pow, map_inv₀, hvb,
        v.map_sub_swap]
      calc w⁻¹ ^ s.p * v (main_upper_bound_expression - 1) ≤ w⁻¹ ^ s.p * w ^ s.p := mul_le_mul_of_nonneg_left hf zero_le
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hw0, one_pow]
    · rw [if_neg hi.ne', sub_zero, map_mul, map_pow, map_inv₀, hvb,
        ← map_natCast (algebraMap dual_algebraic_closure_Q F) (s.p.choose i), boolean_component_weight]
      calc w⁻¹ ^ (s.p - i) * s.v ((s.p.choose i : ℕ) : dual_algebraic_closure_Q) ≤ w⁻¹ ^ (s.p - i) * w ^ (s.p - i) :=
            mul_le_mul_of_nonneg_left (binomial_coefficient_valuation_bound s w hw1.le hwp hi.ne') zero_le
        _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hw0, one_pow]
  · rw [exists_orthogonal_nilpotent_element, h_p_def_2, derivative_sub, derivative_C, sub_zero, derivative_X_add_C_pow]
    simp only [map_mul, aeval_C, map_pow, map_add, aeval_X, heF, map_natCast]
    rw [hyb]
    simp only [map_mul, map_pow, map_inv₀, h_val_bound_5, hvb, one_mul]
    rw [← map_natCast (algebraMap dual_algebraic_closure_Q F) s.p, boolean_component_weight, ← hwp, ← mul_pow, mul_inv_cancel₀ hw0, one_pow]

end bounded_height_framework.gaussian_theta_transformations.Dual.Lift
