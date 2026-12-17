module
public import Proofs.faltings_height_weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open Real

private lemma discriminant_radical_positive (x k : ℤ) : 0 < discriminant_radical_bound_valuation_height_bounds_5 x k := by
  unfold discriminant_radical_bound_valuation_height_bounds_5
  refine Finset.prod_pos fun p hp => ?_
  have hp0 := (Nat.prime_of_mem_primeFactors hp).pos
  split_ifs <;> positivity

private lemma discriminant_bound_weierstrass (W : WeierstrassCurve ℤ) :
    |W.Δ| ≤ max (|W.c₄| ^ 3) (W.c₆ ^ 2) := by
  have hc : 1728 * W.Δ = W.c₄ ^ 3 - W.c₆ ^ 2 := W.c_relation
  have ha : |W.c₄ ^ 3| = |W.c₄| ^ 3 := abs_pow _ _
  have h3 := le_abs_self (W.c₄ ^ 3)
  have h4 := neg_abs_le (W.c₄ ^ 3)
  have reduction_coordinate_height_dichotomy := sq_nonneg W.c₆
  have m1 := le_max_left (|W.c₄| ^ 3) (W.c₆ ^ 2)
  have double_poly_map := le_max_right (|W.c₄| ^ 3) (W.c₆ ^ 2)
  rw [ha] at h3 h4
  rw [abs_le]
  constructor <;> linarith

private lemma height_map_cast_eq_real_max (W : WeierstrassCurve ℤ) :
    curve_invariant_max_norm (W.map (Int.castRingHom ℂ)) = ((max (|W.c₄| ^ 3) (W.c₆ ^ 2) : ℤ) : ℝ) := by
  simp only [curve_invariant_max_norm, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, eq_intCast,
    Complex.norm_intCast]
  push_cast
  rw [sq_abs]

private lemma norm_discriminant_complexification (W : WeierstrassCurve ℤ) :
    ‖(W.map (Int.castRingHom ℂ)).Δ‖ = ((|W.Δ| : ℤ) : ℝ) := by
  rw [WeierstrassCurve.map_Δ, eq_intCast, Complex.norm_intCast]
  push_cast
  rfl

private lemma log_one_add_nat_subadditive {δ s : ℝ} (h_delta_nonneg : 0 < δ) (hδ1 : δ ≤ 1) (hs : 0 ≤ s) :
    log (1 + s) ≤ δ * s - log δ := by
  have he : 1 + s ≤ exp (δ * s) / δ := by
    rw [le_div_iff₀ h_delta_nonneg]
    have := add_one_le_exp (δ * s)
    nlinarith
  calc log (1 + s) ≤ log (exp (δ * s) / δ) := log_le_log (by linarith) he
    _ = δ * s - log δ := by rw [log_div (exp_pos _).ne' h_delta_nonneg.ne', log_exp]

theorem conjecture_hypothesis_chain_holds : conjecture_hypothesis_chain := by
  intro h_last_component_9 hUp h_coprime_weierstrass δ' h_delta_prime_bound
  obtain ⟨C0, valuation_compat_3⟩ := hUp
  set δ : ℝ := min δ' 1 / 100 with hδ
  have h_delta_nonneg : 0 < δ := by positivity
  have hδ1 : 100 * δ ≤ 1 := by rw [hδ]; have := min_le_right δ' 1; linarith
  have hδ2 : 100 * δ ≤ δ' := by rw [hδ]; have := min_le_left δ' 1; linarith
  obtain ⟨C1, spectrum_map_comp⟩ := h_coprime_weierstrass δ h_delta_nonneg
  set K : ℝ := log (max C0 1) + 2 * C1 - log δ with hK
  refine ⟨exp (12 * |K|), fun W hΔ exists_orthogonal_nilpotent_element => ?_⟩
  have hM := discriminant_bound_weierstrass W
  have abs_disc_ge_one : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
  have map_c4_c6 := height_map_cast_eq_real_max W
  have h_norm_disc_cast := norm_discriminant_complexification W
  set lexicographic_value_group := W.map (Int.castRingHom ℂ)
  set S := curve_invariant_max_norm lexicographic_value_group
  have hS1 : 1 ≤ S := by rw [map_c4_c6]; exact_mod_cast abs_disc_ge_one.trans hM
  have hS0 : 0 < S := by linarith
  have h_delta_norm_ge_one : 1 ≤ ‖lexicographic_value_group.Δ‖ := by rw [h_norm_disc_cast]; exact_mod_cast abs_disc_ge_one
  have h_delta_bound_12 : ‖lexicographic_value_group.Δ‖ ≤ S := by rw [h_norm_disc_cast, map_c4_c6]; exact_mod_cast hM
  have delta_nonzero : lexicographic_value_group.Δ ≠ 0 := by
    intro h
    rw [h, norm_zero] at h_delta_norm_ge_one
    linarith
  set A := complex_archimedean_height_factor lexicographic_value_group
  have hp : 0 < S ^ (-(1 / 6 : ℝ)) := rpow_pos_of_pos hS0 _
  have h_poly_coeff_nonneg : 0 < A := lt_of_lt_of_le hp (h_last_component_9 lexicographic_value_group delta_nonzero)
  set s := log S with hs
  have hs0 : 0 ≤ s := log_nonneg hS1
  have integral_valued_implies_bounded_denominator : 1 ≤ S / ‖lexicographic_value_group.Δ‖ := by rw [le_div_iff₀ (by linarith)]; linarith
  have zero_character_bounded_denominator : 0 ≤ log (S / ‖lexicographic_value_group.Δ‖) := log_nonneg integral_valued_implies_bounded_denominator
  have hqs : log (S / ‖lexicographic_value_group.Δ‖) ≤ s := log_le_log (by linarith) (div_le_self hS0.le h_delta_norm_ge_one)
  have lex_value_group : A ≤ max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s)) := by
    calc A ≤ C0 * S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖lexicographic_value_group.Δ‖)) := valuation_compat_3 lexicographic_value_group delta_nonzero
      _ = C0 * (S ^ (-(1 / 6 : ℝ)) * (1 + log (S / ‖lexicographic_value_group.Δ‖))) := by ring
      _ ≤ max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s)) := by
        apply mul_le_mul (le_max_left _ _) _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) hp.le
  have height_log_bound_2 : log A ≤ log (max C0 1) + -(1 / 6) * s + log (1 + s) := by
    have hm : 0 < max C0 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc log A ≤ log (max C0 1 * (S ^ (-(1 / 6 : ℝ)) * (1 + s))) := log_le_log h_poly_coeff_nonneg lex_value_group
      _ = log (max C0 1) + -(1 / 6) * s + log (1 + s) := by
        rw [log_mul hm.ne' (by positivity), log_mul hp.ne' (by positivity), log_rpow hS0]
        ring
  have l_ne_one := log_one_add_nat_subadditive h_delta_nonneg (by linarith) hs0
  have hN1 : (1 : ℝ) ≤ curve_radical_bound W := by exact_mod_cast discriminant_radical_positive W.c₄ W.Δ
  have hN : 0 < (curve_radical_bound W : ℝ) := by linarith
  set n := log (curve_radical_bound W : ℝ) with hn
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := log_nonneg hN1
  have hF : -(1 / 2) * log A ≤ (1 / 2 + δ) * n + C1 := spectrum_map_comp W hΔ exists_orthogonal_nilpotent_element
  have h_linear_map_2 : (1 / 6 - δ) * s ≤ (1 + 2 * δ) * n + K := by rw [hK]; linarith
  have h_pow_le_9 := le_abs_self K
  have key : (1 / 6 - δ) * s ≤ (1 / 6 - δ) * ((6 + δ') * n + 12 * |K|) := by
    nlinarith [mul_nonneg (mul_nonneg quadratic_form_real_part_nonnegativity (sub_nonneg.2 hδ2)) (by linarith : (0 : ℝ) ≤ 1 / 6 - δ),
      mul_nonneg (abs_nonneg K) (by linarith : (0 : ℝ) ≤ 1 - 12 * δ),
      mul_nonneg (mul_nonneg h_delta_nonneg.le quadratic_form_real_part_nonnegativity) (by linarith : (0 : ℝ) ≤ 26 / 3 - 100 * δ)]
  have hsle : s ≤ (6 + δ') * n + 12 * |K| :=
    le_of_mul_le_mul_left key (by linarith)
  rw [max_eq_left hM, ← map_c4_c6, rpow_def_of_pos hN, ← exp_add, ← exp_log hS0]
  exact exp_le_exp.mpr (by rw [← hs, ← hn]; linarith)

end valuation_height_bounds_4
