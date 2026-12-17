import Proofs.valuation_weight_comparison

noncomputable section
namespace bounded_height_framework.valuation_geometric_conditions
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main

macro "vr" : tactic => `(tactic| (repeat' with_reducible first | assumption | exact one_mem _ | apply add_mem | apply sub_mem | apply neg_mem | apply mul_mem | apply pow_mem | exact ofNat_mem _ _ | exact natCast_mem _ _))

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {v : Valuation F Γ}
theorem valuation_le_implies_subring_multiple {x y : F} (h : v x ≤ v y) : ∃ r ∈ v.valuationSubring, x = y * r := by
  rcases eq_or_ne y 0 with rfl | n
  · exact ⟨0, zero_mem _, by simpa using h⟩
  · refine ⟨x / y, ?_, (mul_div_cancel₀ _ n).symm⟩
    show v _ ≤ 1
    rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 n))]
theorem le_of_log_le_log {x y r : F} (hr : r ∈ v.valuationSubring) (h : x = y * r) : v x ≤ v y := by
  rw [h, map_mul]; exact mul_le_of_le_one_right' hr
theorem unit_valuation_inverse_in_subring {x : F} (h : v x = 1) : x⁻¹ ∈ v.valuationSubring := by
  show v _ ≤ 1
  rw [map_inv₀, h, inv_one]
variable (boolean_component_weight : theory_with_continuous_lub K v)
include boolean_component_weight
theorem bounded_by_norm_times {g h : F} (permuted_u_nonzero : g ≠ 0) (h0 : h ≠ 0) : v g ≤ v h ↔ valuation_int_part (v h) ≤ valuation_int_part (v g) := by
  rw [lex_order_le_iff_lex_order_valuation_injectivity (by simpa) (by simpa), boolean_component_weight.1, boolean_component_weight.1]; simp
theorem valuation_le_one_iff_log_nonneg_valuation_geometric_conditions {g : F} : v g ≤ 1 ↔ 0 ≤ valuation_int_part (v g) := by
  rcases eq_or_ne g 0 with rfl | n
  · simp [zero_valuation_int_part_algebraic_laws]
  · simpa [one_valuation_int_part_algebraic_laws] using bounded_by_norm_times boolean_component_weight n one_ne_zero
theorem log_zero_implies_valuation_one {g : F} (permuted_u_nonzero : g ≠ 0) (h : valuation_int_part (v g) = 0) : v g = 1 :=
  valuation_injective_on_positive (by simpa) one_ne_zero (by rw [boolean_component_weight.1, log_cubed_bound_at_one_is_zero_valuation_residue_and_edge_descent]) (by rw [h, one_valuation_int_part_algebraic_laws])
theorem algebra_map_in_valuation_subring (c : K) : algebraMap K F c ∈ v.valuationSubring := (valuation_le_one_iff_log_nonneg_valuation_geometric_conditions boolean_component_weight).2 (boolean_component_weight.2 c).ge
theorem nat_inverse_in_valuation_subring (n : ℕ) : (n : F)⁻¹ ∈ v.valuationSubring := by simpa using algebra_map_in_valuation_subring boolean_component_weight (n : K)⁻¹
theorem scaled_deriv_in_valuation_subring (h : ∀ g, D g ≠ 0 → (0 ≤ valuation_int_part (v g) → 0 ≤ valuation_int_part (v (D g))) ∧ -1 ≤ valuation_int_part (v (D g)) - valuation_int_part (v g)) (c : K) (g : F)
    (hg : g ∈ v.valuationSubring) : (c • D) g ∈ v.valuationSubring := by
  rw [Derivation.smul_apply, Algebra.smul_def]
  refine mul_mem (algebra_map_in_valuation_subring boolean_component_weight c) ?_
  rcases eq_or_ne (D g) 0 with z | z
  · rw [z]; exact zero_mem _
  · exact (valuation_le_one_iff_log_nonneg_valuation_geometric_conditions boolean_component_weight).2 ((h g z).1 ((valuation_le_one_iff_log_nonneg_valuation_geometric_conditions boolean_component_weight).1 hg))
variable [CharZero F] {t g : F} (ht : valuation_int_part (v t) = 1) (hE : ∀ g ∈ v.valuationSubring, E g ∈ v.valuationSubring) (permuted_u_nonzero : g ≠ 0)
  {m : ℕ} (hm : valuation_int_part (v g) = m)
include ht hE permuted_u_nonzero hm
omit [CharZero F] in
theorem derivative_element : v t < 1 ∧ v g = v t ^ m ∧ (m = 0 → derivative_ratio_valuation_dichotomy_main E g ∈ v.valuationSubring) ∧ t * derivative_ratio_valuation_dichotomy_main E g ∈ v.valuationSubring ∧
    t * (m * E (derivative_ratio_valuation_dichotomy_main E g) + derivative_ratio_valuation_dichotomy_main E g ^ 2) ∈ v.valuationSubring := by
  have t0 : t ≠ 0 := fun z => by simp [z, zero_valuation_int_part_algebraic_laws] at ht
  have t1 : v t < 1 := lt_of_not_ge fun z => by
    have := (bounded_by_norm_times boolean_component_weight one_ne_zero t0).1 (by rwa [map_one])
    rw [ht, map_one, one_valuation_int_part_algebraic_laws] at this; omega
  have h_flat_case_cond : t ∈ v.valuationSubring := t1.le
  have e : v g = v t ^ m := valuation_injective_on_positive (by simpa) (by simp [t0]) (by rw [← map_pow, boolean_component_weight.1, boolean_component_weight.1])
    (by rw [residue_pow (by simpa), hm, ht, mul_one])
  obtain ⟨f, hf⟩ : ∃ f, g = t ^ m * f := ⟨g / t ^ m, (mul_div_cancel₀ _ (pow_ne_zero m t0)).symm⟩
  have pair_zero_eq_encode_decode_state : f ≠ 0 := right_ne_zero_of_mul (hf ▸ permuted_u_nonzero)
  have f1 : v f = 1 := by
    rw [hf, map_mul, map_pow] at e
    exact mul_left_cancel₀ (pow_ne_zero m (v.ne_zero_iff.2 t0)) (e.trans (mul_one _).symm)
  have r1 : derivative_ratio_valuation_dichotomy_main E f ∈ v.valuationSubring := by rw [derivative_ratio_valuation_dichotomy_main, div_eq_mul_inv]; exact mul_mem (hE f f1.le) (unit_valuation_inverse_in_subring f1)
  have e1 : t * derivative_ratio_valuation_dichotomy_main E g = m * E t + t * derivative_ratio_valuation_dichotomy_main E f := by
    rw [hf, derivative_ratio_valuation_dichotomy_main, derivative_ratio_valuation_dichotomy_main, Derivation.leibniz, Derivation.leibniz_pow]
    rcases m with _ | m
    · simp
    · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ]; field_simp; ring
  have e2 := congrArg E e1
  simp only [map_add, Derivation.leibniz, smul_eq_mul, Derivation.map_natCast, mul_zero, add_zero] at e2
  have r2 := hE _ r1
  have real_inequality_convexity := hE _ h_flat_case_cond
  have zmod4_eval_ring_hom := hE _ real_inequality_convexity
  refine ⟨t1, e, fun z => ?_, by rw [e1]; vr, ?_⟩
  · rw [hf, z, pow_zero, one_mul]; exact r1
  · rw [show t * (m * E (derivative_ratio_valuation_dichotomy_main E g) + derivative_ratio_valuation_dichotomy_main E g ^ 2) = m * (m * E (E t) + t * E (derivative_ratio_valuation_dichotomy_main E f) + 2 * derivative_ratio_valuation_dichotomy_main E f * E t) + t * derivative_ratio_valuation_dichotomy_main E f ^ 2 by
      linear_combination m * e2 + (derivative_ratio_valuation_dichotomy_main E g + derivative_ratio_valuation_dichotomy_main E f) * e1]
    vr
omit [CharZero F] in
theorem valuation_bound_on_polynomial_power {β β' : F} (h1 : β ∈ v.valuationSubring) (h2 : β' ∈ v.valuationSubring) {n : ℕ} (hn : m = 0 ∨ n ≤ m) :
    v (g * (β * derivative_ratio_valuation_dichotomy_main E g + β') ^ n) ≤ 1 := by
  obtain ⟨t1, e, a0, a1, -⟩ := derivative_element boolean_component_weight ht hE permuted_u_nonzero hm
  have h_flat_case_cond : t ∈ v.valuationSubring := t1.le
  rw [map_mul, e]
  rcases hn with rfl | hn
  · have := a0 rfl
    rw [pow_zero, one_mul]; exact (show _ ∈ v.valuationSubring by vr)
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [← map_pow, ← map_mul, show t ^ (n + k) * (β * derivative_ratio_valuation_dichotomy_main E g + β') ^ n = t ^ k * (β * (t * derivative_ratio_valuation_dichotomy_main E g) + t * β') ^ n by
      rw [show β * (t * derivative_ratio_valuation_dichotomy_main E g) + t * β' = t * (β * derivative_ratio_valuation_dichotomy_main E g + β') by ring, mul_pow]; ring]
    exact (show _ ∈ v.valuationSubring by vr)
theorem lead {X α β β' : F} (h0 : α ∈ v.valuationSubring) (h1 : β ∈ v.valuationSubring) (h2 : β' ∈ v.valuationSubring)
    (hX : X = α * (E (derivative_ratio_valuation_dichotomy_main E g) + derivative_ratio_valuation_dichotomy_main E g ^ 2 / 7) + β * derivative_ratio_valuation_dichotomy_main E g + β') (hn : m = 0 ∨ 7 ≤ m) :
    v (g * X ^ 4) ≤ 1 ∧ (m ≠ 0 → v (g * X ^ 4) = 1 → m = 8) ∧ (m = 8 → v (g * (α * derivative_ratio_valuation_dichotomy_main E g ^ 2 / 56) ^ 4) = 1 ∨
      v (g * X ^ 4) = 1 → v (X - α * derivative_ratio_valuation_dichotomy_main E g ^ 2 / 56) < v (α * derivative_ratio_valuation_dichotomy_main E g ^ 2 / 56) ∧ v α = 1 ∧ 1 < v (derivative_ratio_valuation_dichotomy_main E g)) := by
  obtain ⟨t1, e, a0, a1, a2⟩ := derivative_element boolean_component_weight ht hE permuted_u_nonzero hm
  have h_flat_case_cond : t ∈ v.valuationSubring := t1.le
  have seven_inverse_in_valuation_subring : (7 : F)⁻¹ ∈ v.valuationSubring := by simpa using nat_inverse_in_valuation_subring boolean_component_weight 7
  rcases hn with rfl | hn
  · have g23_has_valuation_one := a0 rfl
    have product_le_exponential := hE _ g23_has_valuation_one
    refine ⟨?_, fun z => (z rfl).elim, fun z => by omega⟩
    rw [map_mul, e, pow_zero, one_mul, hX, div_eq_mul_inv]; exact (show _ ∈ v.valuationSubring by vr)
  have char_coeff_map_range := nat_inverse_in_valuation_subring boolean_component_weight m
  have m0 : (m : F) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have g23_has_valuation_one : t * (X - α * derivative_ratio_valuation_dichotomy_main E g ^ 2 * (7⁻¹ - (m : F)⁻¹)) ∈ v.valuationSubring := by
    rw [show t * (X - α * derivative_ratio_valuation_dichotomy_main E g ^ 2 * (7⁻¹ - (m : F)⁻¹)) = α * (m : F)⁻¹ * (t * (m * E (derivative_ratio_valuation_dichotomy_main E g) + derivative_ratio_valuation_dichotomy_main E g ^ 2)) +
      β * (t * derivative_ratio_valuation_dichotomy_main E g) + t * β' by rw [hX]; field_simp; ring]
    vr
  have sh : ∀ {k : ℕ} {Y : F}, Y ∈ v.valuationSubring → v (g * X ^ 4) = v (t ^ k * Y ^ 4) →
      v (g * X ^ 4) ≤ 1 ∧ (v (g * X ^ 4) = 1 → k = 0) := fun {k Y} hY z => by
    rw [z]
    refine ⟨show _ ∈ v.valuationSubring by vr, fun z' => by_contra fun drop_first_var_aeval => ?_⟩
    rw [map_mul, map_pow] at z'
    exact (mul_lt_one_of_lt_of_le (pow_lt_one₀ zero_le' t1 drop_first_var_aeval) (pow_mem hY 4)).ne z'
  rcases hn.eq_or_lt with rfl | hn
  · rw [Nat.cast_ofNat, sub_self, mul_zero, sub_zero] at g23_has_valuation_one
    obtain ⟨c1, c2⟩ := sh (k := 3) g23_has_valuation_one (by rw [map_mul, e, ← map_pow, ← map_mul]; congr 1; ring)
    exact ⟨c1, fun _ z => by have := c2 z; omega, fun z => by omega⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have product_le_exponential : t ^ 2 * X ∈ v.valuationSubring := by
    have := add_mem (mul_mem h_flat_case_cond g23_has_valuation_one) (mul_mem (mul_mem h0 (pow_mem a1 2)) (sub_mem seven_inverse_in_valuation_subring char_coeff_map_range))
    convert this using 1; ring
  obtain ⟨c1, c2⟩ := sh (k := k) product_le_exponential (by rw [map_mul, e, ← map_pow, ← map_mul]; congr 1; rw [pow_add]; ring)
  refine ⟨c1, fun _ z => by rw [c2 z], fun z h => ?_⟩
  rw [z] at e g23_has_valuation_one
  rw [show α * derivative_ratio_valuation_dichotomy_main E g ^ 2 * (7⁻¹ - ((8 : ℕ) : F)⁻¹) = α * derivative_ratio_valuation_dichotomy_main E g ^ 2 / 56 by push_cast; ring] at g23_has_valuation_one
  have t0 : 0 < v (t ^ 2) := zero_lt_iff.2 fun z => by
    rw [map_pow] at z
    rw [pow_eq_zero_iff two_ne_zero |>.1 z, zero_valuation_int_part_algebraic_laws] at ht; omega
  have un : ∀ Y, v (g * Y ^ 4) = 1 → v (t ^ 2 * Y) = 1 := fun Y z =>
    (pow_eq_one_iff_of_nonneg zero_le' four_ne_zero).1 (by
      rw [← z, map_mul v g, e, ← map_pow, ← map_pow, ← map_mul]; congr 1; ring)
  have d1 : v (t ^ 2 * X - t ^ 2 * (α * derivative_ratio_valuation_dichotomy_main E g ^ 2 / 56)) < 1 := by
    have := mul_lt_one_of_lt_of_le t1 g23_has_valuation_one
    rw [← map_mul] at this
    exact (congrArg v (by ring)).trans_lt this
  have d2 : v (t ^ 2 * (α * derivative_ratio_valuation_dichotomy_main E g ^ 2 / 56)) = 1 := h.elim (un _) fun z =>
    (v.map_eq_of_sub_lt (by rw [Valuation.map_sub_swap, un _ z]; exact d1)).trans (un _ z)
  have h_inv_in_subring : (56 : F)⁻¹ ∈ v.valuationSubring := by simpa using nat_inverse_in_valuation_subring boolean_component_weight 56
  refine ⟨?_, le_antisymm h0 (d2.ge.trans (le_of_log_le_log (r := (t * derivative_ratio_valuation_dichotomy_main E g) ^ 2 * 56⁻¹) (by vr) (by ring))),
    lt_of_not_ge fun z => ?_⟩
  · rw [← d2, ← mul_sub, map_mul, map_mul v (t ^ 2)] at d1
    exact lt_of_mul_lt_mul_left d1 zero_le'
  · have z' : derivative_ratio_valuation_dichotomy_main E g ∈ v.valuationSubring := z
    exact t1.not_ge (d2.ge.trans (le_of_log_le_log (r := t * α * derivative_ratio_valuation_dichotomy_main E g ^ 2 * 56⁻¹) (by vr) (by ring)))

end bounded_height_framework.valuation_geometric_conditions
