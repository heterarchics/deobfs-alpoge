import Proofs.hensel_lift_criterion
import Proofs.universal_height_bound

open NumberField Height Module bounded_height_framework.V.algebraic_independence_bounding

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
open integral_covering_and_lifting

theorem diophantine_approx_monotone {δ r r' : ℕ} {ε ε' B B' : ℝ} (h : height_bound_for_homogeneous_polynomial_zeros δ r ε B) (hr : r' ≤ r) (hε : ε ≤ ε')
    (hB : B ≤ B') : height_bound_for_homogeneous_polynomial_zeros δ r' ε' B' := by
  intro F _ _ hF G x hG hs hx
  refine (h F (hF.trans hr) G x hG hs hx).trans ?_
  have p := logHeight_nonneg fun m : G.support => G.coeff m
  have d : 0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  gcongr

theorem diophantine_approx_from_height (half_module : bound_propagation_property) {H : ℕ → ℕ} (hH : good_function_structure_probabilistic_independence_bounds H)
    (h : ∀ s g, 0 < g → g ≤ s → uniform_height_bound_statement_height_bound_conjectures_3_2 g s (1 / (s + 1)) (H s)) {s δ : ℕ} (three : 3 ≤ δ) (hδ : δ ≤ s) :
    height_bound_for_homogeneous_polynomial_zeros δ s (1 / (s + 1)) (iterated_99_composition H s) := by
  obtain ⟨t, ht⟩ : ∃ t, t = 3 * s ^ 2 * (s + 1) := ⟨_, rfl⟩
  have pos : 0 < genus_2 δ := Nat.choose_pos (by omega)
  have sq : genus_2 δ ≤ s ^ 2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) 2)
  have st : 3 * s ≤ t := by nlinarith [pow_pos (show 0 < s by omega) 2]
  have gt : genus_2 δ ≤ t := by nlinarith
  have t1 : (1 : ℝ) ≤ t + 1 := by simp
  refine diophantine_approx_monotone (half_module δ t _ _ three (by positivity) ((div_le_one (by positivity)).2 t1) (h t _ pos gt))
    (by omega) ?_ ?_
  · have a : (3 : ℝ) ≤ δ := by exact_mod_cast three
    have b : (δ : ℝ) ≤ s := by exact_mod_cast hδ
    have c : ((δ : ℝ) - 1) ^ 2 ≤ (s : ℝ) ^ 2 := by nlinarith
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ht]
    push_cast
    nlinarith
  · have s_component : t ≤ H^[1] s := by
      refine le_trans ?_ (hH.iterate_grow_power_bound (i := 0) (x := s + 2) (y := 5) le_rfl (by simp; omega))
      calc t = 3 * s ^ 2 * (s + 1) := ht
        _ ≤ (s + 2) ^ 2 * (s + 2) ^ 2 * (s + 2) := by gcongr <;> nlinarith
        _ = (s + 2) ^ 5 := by ring
    have up : ∀ {x i : ℕ}, x ≤ H^[i] t → x ≤ H^[i + 1] s := fun {x i} hx => hx.trans (hH.iterate_apply_le_iterate_add_fast_growing_iterate_bounds_2 i s_component)
    have a : small (genus_2 δ) ≤ H^[7] s := up (poly_exp_bound_208_2000 hH gt).2
    have b : (3 * δ) ^ 7 ≤ H^[7] s := hH.up (hH.two_pow_q_le_C (i := 1) (by omega) (by omega)) (by norm_num)
    have c := hH.c_plus_8_le_C (hH.c_plus_8_le_C b b) (hH.c_plus_8_le_C a a)
    have d := hH.c_plus_8_le_C (hH.up (hH.iterate_bound_apply_g s_component) (by norm_num : 1 + 1 ≤ 10)) (hH.entropy_subadditive (hH.up s_component (by norm_num)) c)
    have e := (hH.up d (by norm_num : 10 + 1 ≤ 99 ^ 1)).trans (hH.pow_99_iterate_bounded_by_f_omega (by norm_num) s)
    rw [← two_mul, ← two_mul] at e
    rw [max_eq_left (by positivity)]
    exact_mod_cast e

theorem diophantine_approx_main {H : ℕ → ℕ} (h : ∀ s δ, 3 ≤ δ → δ ≤ s → height_bound_for_homogeneous_polynomial_zeros δ s (1 / (s + 1)) (H s)) :
    log_height_bound_for_roots_field_extension_valuation := by
  intro δ r three ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨_, diophantine_approx_monotone (h (δ + r + n) δ three (by omega)) (by omega) (le_trans ?_ hn.le) le_rfl⟩
  gcongr
  omega

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
