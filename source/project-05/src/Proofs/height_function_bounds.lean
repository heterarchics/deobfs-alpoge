module
public import Proofs.unit_equation_height_bounds

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField IsDedekindDomain Module Height Real

section measure_minkowski_constructions

variable {F : Type} [Field F] [NumberField F]

private lemma finrank_positive_height_bound_algebraic_independence : (0 : ℝ) < finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

private lemma height_elem_nonneg (z : F) : 0 ≤ ht z :=
  div_nonneg (zero_le_logHeight₁ z) (Nat.cast_nonneg _)

private lemma logHeight1_eq_finrank_mul_ht (z : F) : logHeight₁ z = finrank ℚ F * ht z := by
  unfold ht
  field_simp [(finrank_positive_height_bound_algebraic_independence (F := F)).ne']

private lemma ht_pow (z : F) (n : ℕ) : ht (z ^ n) = n * ht z := by
  unfold ht
  rw [logHeight₁_pow, mul_div_assoc]

private lemma height_inv_eq_height_bound_algebraic_independence (z : F) : ht z⁻¹ = ht z := by
  unfold ht
  rw [logHeight₁_inv]

private lemma height_mul_le_add_height_bound_algebraic_independence (z w : F) : ht (z * w) ≤ ht z + ht w := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le z w

private lemma ht_sub_le (z w : F) : ht (z - w) ≤ log 2 + ht z + ht w := by
  have hD := finrank_positive_height_bound_algebraic_independence (F := F)
  have h := logHeight₁_sub_le z w
  rw [totalWeight_eq_finrank] at h
  unfold ht
  rw [show log 2 + logHeight₁ z / finrank ℚ F + logHeight₁ w / finrank ℚ F =
      (finrank ℚ F * log 2 + logHeight₁ z + logHeight₁ w) / finrank ℚ F by
    field_simp]
  gcongr

private lemma height_pow_lower_bound {a x : F} (ha : a ≠ 0) (n : ℕ) :
    n * ht x ≤ ht a + ht (a * x ^ n) := by
  have hx : x ^ n = a⁻¹ * (a * x ^ n) := by field_simp
  have h := height_mul_le_add_height_bound_algebraic_independence a⁻¹ (a * x ^ n)
  rw [← hx, ht_pow, height_inv_eq_height_bound_algebraic_independence] at h
  exact h

private lemma height_pow_y_bound_from_relation {a b x y : F} (hb : b ≠ 0) {n : ℕ}
    (heq : a * x ^ n + b * y ^ n = 1) :
    n * ht y ≤ log 2 + ht b + ht (a * x ^ n) := by
  have hy : y ^ n = b⁻¹ * (1 - a * x ^ n) := by
    rw [← heq]
    field_simp
    ring
  have h₁ := height_mul_le_add_height_bound_algebraic_independence b⁻¹ (1 - a * x ^ n)
  have h₂ := ht_sub_le (1 : F) (a * x ^ n)
  have h₃ : ht (1 : F) = 0 := by
    unfold ht
    rw [logHeight₁_one, zero_div]
  rw [← hy, ht_pow, height_inv_eq_height_bound_algebraic_independence] at h₁
  linarith

private lemma valuation_nonunit_in_set [DecidableEq F] {a b x y : F} {n : ℕ}
    (heq : a * x ^ n + b * y ^ n = 1) (v : HeightOneSpectrum (𝓞 F))
    (boolean_component_weight : v.valuation F (a * x ^ n) ≠ 1 ∨ v.valuation F (a * x ^ n - 1) ≠ 1) :
    ∃ z ∈ ({a, b, x, y} : Finset F), v.valuation F z ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have h₁ : a * x ^ n - 1 = -(b * y ^ n) := by linear_combination heq
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hcon
  obtain ⟨hva, hvb, hvx, hvy⟩ := hcon
  rcases boolean_component_weight with boolean_component_weight | boolean_component_weight
  · exact boolean_component_weight (by rw [map_mul, map_pow, hva, hvx, one_pow, one_mul])
  · exact boolean_component_weight (by rw [h₁, Valuation.map_neg, map_mul, map_pow, hvb, hvy, one_pow, one_mul])

omit [Field F] [NumberField F] in
private lemma sum_insert_le_add [DecidableEq F] {f : F → ℝ} (hf : ∀ z, 0 ≤ f z)
    (a : F) (s : Finset F) : ∑ z ∈ insert a s, f z ≤ f a + ∑ z ∈ s, f z := by
  by_cases h : a ∈ s
  · rw [Finset.insert_eq_of_mem h]
    linarith [hf a]
  · rw [Finset.sum_insert h]

private lemma height_finset_sum_le_add [DecidableEq F] (a b x y : F) :
    ∑ z ∈ ({a, b, x, y} : Finset F), ht z ≤ ht a + ht b + ht x + ht y := by
  calc ∑ z ∈ ({a, b, x, y} : Finset F), ht z
      ≤ ht a + ∑ z ∈ ({b, x, y} : Finset F), ht z := sum_insert_le_add height_elem_nonneg _ _
    _ ≤ ht a + (ht b + ∑ z ∈ ({x, y} : Finset F), ht z) := by
        gcongr
        exact sum_insert_le_add height_elem_nonneg _ _
    _ ≤ ht a + (ht b + (ht x + ht y)) := by
        gcongr
        exact (sum_insert_le_add height_elem_nonneg _ _).trans_eq (by rw [Finset.sum_singleton])
    _ = ht a + ht b + ht x + ht y := by ring

end measure_minkowski_constructions

private lemma arithmetic_contradiction {n K c s h : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hs : 0 ≤ s)
    (hh : c ≤ h) (hn : (K / c + K + 1) * (1 + s) ≤ n) (hb : n * h ≤ K * (1 + s + h)) :
    False := by
  have hq : K / c * c = K := div_mul_cancel₀ K hc.ne'
  have zero_character_bounded_denominator : 0 ≤ K / c := div_nonneg hK hc.le
  have h₁ : K / c * (1 + s) + 1 ≤ n - K := by linarith [mul_nonneg hK hs]
  have h₂ : (K / c * (1 + s) + 1) * c ≤ (n - K) * h :=
    mul_le_mul h₁ hh hc.le (by linarith [mul_nonneg zero_character_bounded_denominator hs])
  have h₃ : (K / c * (1 + s) + 1) * c = K * (1 + s) + c := by
    rw [add_mul, mul_comm (K / c) (1 + s), mul_assoc, hq]
    ring
  linarith

private lemma sum_A_plus_C_as_real_sum (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) :
    (sum_A_plus_C A C d : ℝ) = ∑ e ∈ Finset.range (d + 1), ((A e 0 : ℝ) + C e) := by
  unfold sum_A_plus_C
  push_cast
  rfl

private lemma bound_quadratic_in_sum_formula (A : ℕ → ℕ → ℕ) (C : ℕ → ℕ) (d : ℕ) :
    (bound_quadratic_in_sum A C d : ℝ) =
      2 * (5 + sum_A_plus_C A C d + sum_A_plus_C A C d * sum_A_plus_C A C d * d) := by
  unfold bound_quadratic_in_sum
  push_cast
  ring

private lemma bound_scaled_by_g_formula_expansion (A : ℕ → ℕ → ℕ) (C g : ℕ → ℕ) (d : ℕ) :
    (bound_scaled_by_g A C g d : ℝ) =
      (bound_quadratic_in_sum A C d : ℝ) / (1 / (g d : ℝ)) + bound_quadratic_in_sum A C d + 1 := by
  unfold bound_scaled_by_g
  push_cast
  rw [one_div, div_inv_eq_mul]

theorem main_result_79 : prop_of_conditions_valuation_height_bounds_5_4 := by
  intro A C g hg hS h_extra_63 h_step_bound hA d
  classical
  set c : ℝ := 1 / (g d : ℝ) with h_c_def
  have hc : 0 < c := by
    rw [h_c_def]
    have : (0 : ℝ) < g d := by exact_mod_cast hg d
    positivity
  set M : ℝ := (sum_A_plus_C A C d : ℝ) with hM
  have omega1_relation : 0 ≤ M := Nat.cast_nonneg _
  set K : ℝ := (bound_quadratic_in_sum A C d : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hKM : K = 2 * (5 + M + M * M * d) := bound_quadratic_in_sum_formula A C d
  intro F _ _ hd a b x y hgen ha hb n hn heq
  rw [bound_scaled_by_g_formula_expansion] at hn
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hxy, hfin⟩ := hcon
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
  set e := finrank ℚ F with he
  have hD : (0 : ℝ) < e := finrank_positive_height_bound_algebraic_independence
  have hD1 : (1 : ℝ) ≤ e := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have h_norm_bound_7 : (e : ℝ) ≤ d := by exact_mod_cast hd
  have hmem : e ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
  have sieve_exists : (A e 0 : ℝ) + C e ≤ M := by
    rw [hM, sum_A_plus_C_as_real_sum]
    exact Finset.single_le_sum (f := fun e' ↦ (A e' 0 : ℝ) + C e')
      (fun e' _ ↦ by positivity) hmem
  have h_extra_34 : (A e 0 : ℝ) ≤ M := by linarith [(Nat.cast_nonneg (C e) : (0 : ℝ) ≤ C e)]
  have h_span_insert : (C e : ℝ) ≤ M := by linarith [(Nat.cast_nonneg (A e 0) : (0 : ℝ) ≤ A e 0)]
  have h_factor_nonzero := height_elem_nonneg a
  have h_bounded_poly := height_elem_nonneg b
  have hhx := height_elem_nonneg x
  have hhy := height_elem_nonneg y
  set hsum := ht a + ht b + ht x + ht y with h_sum_def_2
  have sum_abs_nonneg : 0 ≤ hsum := by positivity
  set t := a * x ^ n with h_t_def
  have height_of_finite_family_nonneg : t ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hx0)
  have height_eq_one_when_in_ring : t ≠ 1 := by
    intro h₁
    have : b * y ^ n = 0 := by linear_combination heq - h₁
    exact mul_ne_zero hb (pow_ne_zero _ hy0) this
  have h_normalized_height_2 : normalized_varying_places_height t ≤ 2 * hsum := by
    have h₁ := hS F {a, b, x, y} t
      (fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h | h <;> rw [h] <;> assumption)
      height_of_finite_family_nonneg height_eq_one_when_in_ring (fun v boolean_component_weight ↦ valuation_nonunit_in_set heq v boolean_component_weight)
    linarith [height_finset_sum_le_add a b x y]
  have hdisc : log |(discr F : ℝ)| ≤ M * (d * (1 + hsum)) := by
    have left_kernel_of_one_minus_eps : (1 : ℝ) ≤ 1 + e * hsum := le_add_of_nonneg_right (mul_nonneg hD.le sum_abs_nonneg)
    have h₁ := h_extra_63 e F rfl {a, b, x, y} (1 + e * hsum) left_kernel_of_one_minus_eps
      (fun z hz ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rw [logHeight1_eq_finrank_mul_ht]
        have hz' : ht z ≤ hsum := by
          rcases hz with h | h | h | h <;> rw [h] <;> linarith
        have := mul_le_mul_of_nonneg_left hz' hD.le
        linarith) hgen
    have h₂ : (C e : ℝ) * (1 + e * hsum) ≤ M * (1 + e * hsum) :=
      mul_le_mul_of_nonneg_right h_span_insert (by linarith)
    have h₃ : 1 + e * hsum ≤ d * (1 + hsum) := by
      have := mul_le_mul_of_nonneg_right h_norm_bound_7 sum_abs_nonneg
      linarith
    have h₄ := mul_le_mul_of_nonneg_left h₃ omega1_relation
    linarith
  have discr_nonzero : 0 ≤ log |(discr F : ℝ)| := by
    apply Real.log_nonneg
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hat : ht t ≤ 4 * hsum + M + M * M * d * (1 + hsum) := by
    have h₁ := hA e 0 F rfl t height_of_finite_family_nonneg height_eq_one_when_in_ring
    rw [Nat.cast_zero, zero_add, div_one] at h₁
    have h₂ : (A e 0 : ℝ) * (1 + log |(discr F : ℝ)|) ≤ M * (1 + M * (d * (1 + hsum))) := by
      gcongr
    linarith
  have h_log_two_nonneg : log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hnx := height_pow_lower_bound ha n (x := x)
  have hny := height_pow_y_bound_from_relation hb heq
  have h_mul_nonneg_6 : 0 ≤ M * hsum := mul_nonneg omega1_relation sum_abs_nonneg
  have mmd_nonneg : 0 ≤ M * M * d := by positivity
  have hK2 : K / 2 * (1 + hsum) =
      5 + 5 * hsum + M + M * hsum + M * M * d + M * M * d * hsum := by
    rw [hKM]
    ring
  have hbx : (n : ℝ) * ht x ≤ K / 2 * (1 + hsum) := by linarith
  have hby : (n : ℝ) * ht y ≤ K / 2 * (1 + hsum) := by linarith
  set h := max (ht x) (ht y) with hh
  have hch : c ≤ h := by
    rcases not_and_or.mp hfin with hfx | hfy
    · exact (h_step_bound d F hd x hx0 hfx).trans (le_max_left _ _)
    · exact (h_step_bound d F hd y hy0 hfy).trans (le_max_right _ _)
  have hbound : (n : ℝ) * h ≤ K * (1 + (ht a + ht b) + h) := by
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hxh : ht x ≤ h := le_max_left _ _
    have hyh : ht y ≤ h := le_max_right _ _
    have hmax : (n : ℝ) * h = max ((n : ℝ) * ht x) ((n : ℝ) * ht y) := by
      rw [hh, mul_max_of_nonneg _ _ quadratic_form_real_part_nonnegativity]
    have hKx := mul_le_mul_of_nonneg_left hxh hK0
    have h_nf_bounds := mul_le_mul_of_nonneg_left hyh hK0
    have mul_nonneg_result := mul_nonneg hK0 (add_nonneg h_factor_nonzero h_bounded_poly)
    rw [hmax]
    apply max_le <;> linarith
  refine arithmetic_contradiction hc hK0 (add_nonneg h_factor_nonzero h_bounded_poly) hch ?_ hbound
  calc (K / c + K + 1) * (1 + (ht a + ht b)) = (K / c + K + 1) * (1 + ht a + ht b) := by ring
    _ ≤ n := hn

end valuation_height_bounds_4
