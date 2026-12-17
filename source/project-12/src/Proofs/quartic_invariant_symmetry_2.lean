import Proofs.field_parametrization
import Proofs.transcendence_conjectures

noncomputable section

namespace bounded_height_framework.quartic_invariant_dependence_conjectures

open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

namespace quartic_invariant_symmetry

def F {K : Type} [Field K] (a b c e : K) : K := discriminant_like_poly_quartic_invariant_dependence_conjectures ((a - b) ^ 2 - 4 * (c * e)) (a * b) (c * e)

theorem invariant_equals_F {K : Type} [Field K] (v : Fin 4 → K) : quartic_invariant v = F (v 0) (v 1) (v 2) (v 3) := rfl

theorem invariant_under_permutation_zero {K : Type} [Field K] (u : Fin 4 → K) :
    quartic_invariant (u ∘ swap_properties 0) = F (u 0) (u 1) (u 2) (u 3) := by
  simp [invariant_equals_F, swap_properties, Function.comp_apply, Equiv.swap_apply_def]

theorem invariant_under_permutation_one {K : Type} [Field K] (u : Fin 4 → K) :
    quartic_invariant (u ∘ swap_properties 1) = F (u 0) (u 2) (u 1) (u 3) := by
  simp [invariant_equals_F, swap_properties, Function.comp_apply, Equiv.swap_apply_def]

theorem f_symmetry_under_cyclic_shift {K : Type} [Field K] (u : Fin 4 → K) :
    quartic_invariant (u ∘ swap_properties 2) = F (u 0) (u 3) (u 2) (u 1) := by
  simp [invariant_equals_F, swap_properties, Function.comp_apply, Equiv.swap_apply_def]

theorem small_truncation_span {K : Type} [Field K] (a b c e : K) (hs : a + b + c + e = 0) (h : F a b c e = 0) :
    F a b c e = 0 ∧ F b a c e = 0 ∧ F a b e c = 0 ∧ F b a e c = 0 ∧
      F c e a b = 0 ∧ F e c a b = 0 ∧ F c e b a = 0 ∧ F e c b a = 0 := by
  have hm : (c - e) ^ 2 - 4 * (a * b) = (a - b) ^ 2 - 4 * (c * e) := by
    linear_combination (c + e - a - b) * hs
  have theta_series_eq : F c e a b = F a b c e := by
    unfold F; rw [hm]; unfold discriminant_like_poly_quartic_invariant_dependence_conjectures; ring
  have h1 : ∀ x y z w : K, F y x z w = F x y z w := by intro x y z w; unfold F; ring_nf
  have h2 : ∀ x y z w : K, F x y w z = F x y z w := by intro x y z w; unfold F; ring_nf
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact h
  · rw [h2]; exact h
  · rw [h1, h2]; exact h
  · rw [theta_series_eq]; exact h
  · rw [h1, theta_series_eq]; exact h
  · rw [h2, theta_series_eq]; exact h
  · rw [h1, h2, theta_series_eq]; exact h

theorem def_reindex_slice {K : Type} [Field K] (α A B C E : K) (hα : α ^ 4 = 2)
    (h1 : A ^ 2 + B ^ 2 = α * C * E) (h2 : C ^ 2 + E ^ 2 = α * A * B) :
    A ^ 8 + B ^ 8 + -C ^ 8 + -E ^ 8 = 0 ∧ F (A ^ 8) (B ^ 8) (-C ^ 8) (-E ^ 8) = 0 := by
  set β := α ^ 2 with h_degree_bound_16
  set P := A * B with hP
  set Q := C * E with hQ
  have hβ : β ^ 2 = 2 := by rw [h_degree_bound_16, ← pow_mul]; exact hα
  have s1 : (A ^ 2 + B ^ 2) ^ 2 = β * Q ^ 2 := by rw [h1, h_degree_bound_16, hQ]; ring
  have s2 : (C ^ 2 + E ^ 2) ^ 2 = β * P ^ 2 := by rw [h2, h_degree_bound_16, hP]; ring
  have hAB : A ^ 8 + B ^ 8 = 2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2 := by
    linear_combination ((A ^ 2 + B ^ 2) ^ 2 + β * Q ^ 2 - 4 * P ^ 2) * s1 + Q ^ 4 * hβ
  have hCE : C ^ 8 + E ^ 8 = 2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2 := by
    linear_combination ((C ^ 2 + E ^ 2) ^ 2 + β * P ^ 2 - 4 * Q ^ 2) * s2 + P ^ 4 * hβ
  refine ⟨by linear_combination hAB - hCE, ?_⟩
  have hm : (A ^ 8 - B ^ 8) ^ 2 - 4 * (-C ^ 8 * -E ^ 8)
      = 8 * P ^ 2 * Q ^ 2 * (5 * P ^ 2 * Q ^ 2 - 2 * β * (P ^ 4 + Q ^ 4)) := by
    linear_combination (A ^ 8 + B ^ 8 + (2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2)) * hAB
      + 16 * P ^ 4 * Q ^ 4 * hβ
  have hp : A ^ 8 * B ^ 8 = P ^ 8 := by rw [hP]; ring
  have ht : -C ^ 8 * -E ^ 8 = Q ^ 8 := by rw [hQ]; ring
  unfold F
  rw [hm, hp, ht]
  unfold discriminant_like_poly_quartic_invariant_dependence_conjectures
  linear_combination 65536 * P ^ 8 * Q ^ 8 * (P ^ 4 + Q ^ 4) ^ 2 * (P ^ 8 * β ^ 2 + 2 * P ^ 8
    - 10 * P ^ 6 * Q ^ 2 * β + 2 * P ^ 4 * Q ^ 4 * β ^ 2 + 21 * P ^ 4 * Q ^ 4
    - 10 * P ^ 2 * Q ^ 6 * β + Q ^ 8 * β ^ 2 + 2 * Q ^ 8) * hβ

theorem pigeonhole_pair_coverage {K : Type} [Field K] (u : Fin 4 → K) (i0 choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound : Fin 4) (height_zero_one_bound : i0 ≠ choice_I2_lower_bound)
    (h_height_bound_7 : i0 ≠ choice_alpha_exponential_bound) (sum_ne_zero : i0 ≠ choice_lower_bound) (h12 : choice_I2_lower_bound ≠ choice_alpha_exponential_bound) (h13 : choice_I2_lower_bound ≠ choice_lower_bound) (h23 : choice_alpha_exponential_bound ≠ choice_lower_bound)
    (hs : u i0 + u choice_I2_lower_bound + u choice_alpha_exponential_bound + u choice_lower_bound = 0) (hF : F (u i0) (u choice_I2_lower_bound) (u choice_alpha_exponential_bound) (u choice_lower_bound) = 0) :
    exists_vanishing_invariant u := by
  obtain ⟨one_le_I1, three_le_two_pow_I1, one_le_Co_choice_cardinality_bounds_2, K_Co_le, n0_pow3_le_no, no_divides_two_pow, K_no_le_two_pow, K_Co_no_le_D1⟩ := small_truncation_span _ _ _ _ hs hF
  fin_cases i0 <;> fin_cases choice_I2_lower_bound <;> fin_cases choice_alpha_exponential_bound <;> fin_cases choice_lower_bound <;>
    simp only [ne_eq, not_true_eq_false] at height_zero_one_bound h_height_bound_7 sum_ne_zero h12 h13 h23 <;>
    first
    | (refine ⟨0, ?_⟩; rw [invariant_under_permutation_zero]; assumption)
    | (refine ⟨1, ?_⟩; rw [invariant_under_permutation_one]; assumption)
    | (refine ⟨2, ?_⟩; rw [f_symmetry_under_cyclic_shift]; assumption)

end quartic_invariant_symmetry

theorem quartic_invariant_symmetry : sum_zero_implies_dependence_conjecture := by
  intro K _ u h
  obtain ⟨σ, α, A, B, C, E, hα, h_chart_smooth_injective, h_valuation_lift, h_mv_poly_subst_adjoin, eight_le_e, h1, h2⟩ := h
  obtain ⟨hs, hF⟩ := quartic_invariant_symmetry.def_reindex_slice α A B C E hα h1 h2
  have hC : -C ^ 8 = u (σ 2) := by rw [h_mv_poly_subst_adjoin]; ring
  have hE : -E ^ 8 = u (σ 3) := by rw [eight_le_e]; ring
  rw [h_chart_smooth_injective, h_valuation_lift, hC, hE] at hs hF
  exact quartic_invariant_symmetry.pigeonhole_pair_coverage u _ _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) hs hF

end bounded_height_framework.quartic_invariant_dependence_conjectures
