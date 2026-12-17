module
public import Proofs.height_polynomial_root_bound_2
public import Proofs.integer_coeff_height
public import Proofs.northcott_height_bound
import Proofs.height_one_norm_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

def height_bound_composite (e H : ℕ) : ℕ := height_bound_fn e (height_bound_function_valuation_height_bounds_5 e H + 1) * (e + 2) + 1

theorem height_bound_monotone_valuation_height_bounds_5_4 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    height_bound_composite e H ≤ height_bound_composite e' H' := by
  unfold height_bound_composite
  gcongr
  exact height_bound_fn_monotone he (Nat.add_le_add_right (height_bound_monotone_valuation_height_bounds_5_2 he hH) 1)

theorem height_bound_primrec_valuation_height_bounds_5_4 : Primrec₂ height_bound_composite := by
  have hq : Primrec fun p : ℕ × ℕ => height_bound_function_valuation_height_bounds_5 p.1 p.2 := height_bound_primrec_valuation_height_bounds_5_2
  have hr : Primrec fun p : ℕ × ℕ => height_bound_fn p.1 (height_bound_function_valuation_height_bounds_5 p.1 p.2 + 1) :=
    height_bound_fn_primrec.comp Primrec.fst (Primrec.nat_add.comp hq (Primrec.const 1))
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp hr (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))) (Primrec.const 1)

private lemma defect_sum_nonneg {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ defect_sum f x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma ht_nonneg_on_rationals_derivation_lift_properties_3 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma height_product_subadditive {F : Type} [Field F] [NumberField F] (g q : ℚ[X]) (x : F)
    (hgx : aeval x g ≠ 0) (q_pair : aeval x q ≠ 0) :
    defect_sum (g * q) x ≤ defect_sum g x + aux_h_list_length_sum (aeval x q) := by
  unfold defect_sum aux_h_list_length_sum
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine sum_log_norm_subadditive_valuation_height_bounds_5
    (P := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x (g * q)) < 1)
    (Q := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1)
    (R := fun v => v.valuation F (aeval x q) < 1)
    (((finite_large_valuations x).union (finite_small_valuations hgx)).subset fun _ boolean_component_weight => boolean_component_weight)
    (finite_small_valuations q_pair) ?_
  rintro v (boolean_component_weight | boolean_component_weight)
  · exact Or.inl (Or.inl boolean_component_weight)
  · by_cases hg : v.valuation F (aeval x g) < 1
    · exact Or.inl (Or.inr hg)
    · refine Or.inr (not_le.1 fun hq => ?_)
      rw [map_mul, map_mul] at boolean_component_weight
      exact (not_lt.2 (one_le_mul (not_lt.1 hg) hq)) boolean_component_weight

private lemma poly_cleared_bounded_degree_bound {P : ℚ[X]} {e H : ℕ} (h : poly_cleared_bounded P e H) : P.natDegree ≤ e := by
  obtain ⟨m, hm0, -, hd, -⟩ := h
  rwa [natDegree_C_mul (by exact_mod_cast hm0.ne')] at hd

private lemma one_bounded_height {e K : ℕ} (hK : 1 ≤ K) : poly_cleared_bounded 1 e K := by
  refine ⟨1, one_pos, hK, by simp, fun i => ?_⟩
  by_cases hi : i = 0
  · exact ⟨1, by simpa using hK, by simp [hi]⟩
  · exact ⟨0, by simp, by simp [coeff_one, hi]⟩

theorem height_bound_divisor {f g : ℚ[X]} {e H : ℕ} (rational_in_zmultiples_implies_zero : f ≠ 0) (hgf : g ∣ f) (hf : poly_cleared_bounded f e H)
    (hg : poly_cleared_bounded g e H) {ε : ℝ} (hε0 : 0 ≤ ε) (epsilon_minus_one_mem : ε ≤ 1) (F : Type) [Field F] [NumberField F] (B : ℝ)
    (hB : -log 2 ≤ B) (h : vojta_inequality_for_field F f ε B) : vojta_inequality_for_field F g ε (B + height_bound_composite e H) := by
  obtain ⟨q, rfl⟩ := hgf
  have hg0 : g ≠ 0 := left_ne_zero_of_mul rational_in_zmultiples_implies_zero
  have zero_character_bounded_denominator : q ≠ 0 := right_ne_zero_of_mul rational_in_zmultiples_implies_zero
  have hq : poly_cleared_bounded q e (height_bound_function_valuation_height_bounds_5 e H + 1) :=
    (quotient_height_bound_valuation_height_bounds_5 rational_in_zmultiples_implies_zero hg hf rfl).mono le_rfl (Nat.le_succ _)
  set R := height_bound_fn e (height_bound_function_valuation_height_bounds_5 e H + 1) with hR
  have hC : (height_bound_composite e H : ℝ) = R * (e + 2) + 1 := by
    simp [height_bound_composite, hR]
  have r_nonneg : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have total_coeff_degree : (g.natDegree : ℝ) ≤ e := by exact_mod_cast poly_cleared_bounded_degree_bound hg
  have nonvanishing_log_representation : log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  intro x hgx
  have hT := defect_sum_nonneg g x
  have h0 := ht_nonneg_on_rationals_derivation_lift_properties_3 x
  rw [hC]
  by_cases q_pair : aeval x q = 0
  · have hx : ht x ≤ R := height_bound_from_polynomial_root zero_character_bounded_denominator hq F x q_pair
    have h1 : ((g.natDegree : ℝ) - 1 - ε) * ht x ≤ (e + 2) * R := by
      calc ((g.natDegree : ℝ) - 1 - ε) * ht x ≤ |(g.natDegree : ℝ) - 1 - ε| * ht x :=
            mul_le_mul_of_nonneg_right (le_abs_self _) h0
        _ ≤ (e + 2) * R := by
          refine mul_le_mul ?_ hx h0 (by positivity)
          rw [abs_le]
          constructor <;> nlinarith [(Nat.cast_nonneg g.natDegree : (0 : ℝ) ≤ _)]
    nlinarith
  · have hfx : aeval x (g * q) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hgx q_pair
    have h1 := h x hfx
    have h2 := height_product_subadditive g q x hgx          q_pair
    have h3 := height_one_finite_height_bound F (aeval           x q) q_pair
    have h4 := ht_ratio_main_bound (isCoprime_one_right (x := q)) hq (one_bounded_height (Nat.le_add_left _ _)) F x
    simp only [map_one, div_one, natDegree_one, Nat.zero_le, max_eq_left] at h4
    have h5 := (abs_le.1 h4).2
    rw [natDegree_mul hg0 zero_character_bounded_denominator, Nat.cast_add] at h1
    nlinarith

end valuation_height_bounds_4
