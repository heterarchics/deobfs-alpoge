module

public import Proofs.weierstrass_discriminant_arithmetic

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

private theorem sum_powers_bound_by_integral {Y : ℝ} (hY : 0 ≤ Y) :
    ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13 ≤ Y ^ 14 :=
  calc ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13 ≤ ∑ _m ∈ Finset.Icc 1 ⌊Y⌋₊, Y ^ 13 :=
        Finset.sum_le_sum fun m hm => pow_le_pow_left₀ (Nat.cast_nonneg m)
          ((Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans (Nat.floor_le hY)) 13
    _ = ⌊Y⌋₊ * Y ^ 13 := by simp
    _ ≤ Y * Y ^ 13 := by gcongr; exact Nat.floor_le hY
    _ = Y ^ 14 := by ring

open Classical in
private theorem sum_indicator_equals_card {α : Type*} (U : Finset α) (P : α → Prop) :
    ∑ q ∈ U, indicator_prop (P q) = ((U.filter P).card : ℝ) := by
  simp [indicator_prop, Finset.sum_boole]

theorem cardinality_formula_under_restricted_counting_bound : cardinality_formula_under_hypotheses := by
  classical
  intro wronskian_vanishing_membership h_intro_8 evaluate_at_onepoint h_kernel_bound_3 C₁ C₂ h_intro_var_11 f hf n X Y hY hYX S hS
  have hX : 1 ≤ X := hY.trans hYX
  set U : Finset (ℤ × ℤ) := S ∪ (evaluate_at_onepoint 1 (Y * X) (X ^ 2)).toFinset ∪
    (evaluate_at_onepoint (-1) (Y * X) (X ^ 2)).toFinset with hU
  have h_min_image_2 : ∀ q ∈ U, elliptic_curve_discriminant q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 := by
    intro q hq
    simp only [hU, Finset.mem_union, Set.Finite.mem_toFinset, integer_discriminant_set,
      Set.mem_ofPred_eq] at hq
    rcases hq with (hq | hq) | hq
    · obtain ⟨⟨-, hD, -⟩, hA⟩ := (hS q).1 hq
      exact ⟨hD, hA⟩
    · exact ⟨fun h => by linarith [hq.1, h], hq.2.2⟩
    · exact ⟨fun h => by linarith [hq.1, h], hq.2.2⟩
  have forall_m_in_finset_icc : ∀ m ∈ Finset.Icc 1 ⌊Y⌋₊, ∀ q : ℤ × ℤ, elliptic_curve_discriminant q.1 q.2 ≠ 0 →
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 → ((|elliptic_curve_discriminant q.1 q.2| : ℤ) : ℝ) ≤ m * X → q ∈ U := by
    intro m hm q hD hA hle
    have map_witt_vector_eq : (m : ℝ) ≤ Y :=
      (Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans (Nat.floor_le (by linarith))
    have hle' : ((|elliptic_curve_discriminant q.1 q.2| : ℤ) : ℝ) ≤ Y * X :=
      hle.trans (mul_le_mul_of_nonneg_right map_witt_vector_eq (by linarith))
    simp only [hU, Finset.mem_union, Set.Finite.mem_toFinset, integer_discriminant_set, Set.mem_ofPred_eq]
    rcases hD.lt_or_gt with hneg | hpos
    · exact Or.inr ⟨by linarith, by simpa [abs_of_neg hneg] using hle', hA⟩
    · exact Or.inl (Or.inr ⟨by linarith, by simpa [abs_of_pos hpos] using hle', hA⟩)
  have hcard : (S.card : ℝ) =
      ∑ q ∈ U, indicator_prop (no_high_power_divisibility q.1 q.2 ∧ (product_of_powers_times_opaque f q.1 q.2 : ℝ) ≤ X) := by
    rw [sum_indicator_equals_card]
    congr 2
    ext q
    simp only [Finset.mem_filter]
    constructor
    · intro hq
      obtain ⟨⟨hR, -, hN⟩, -⟩ := (hS q).1 hq
      exact ⟨by simp [hU, hq], hR, hN⟩
    · rintro ⟨hq, hR, hN⟩
      exact (hS q).2 ⟨⟨hR, (h_min_image_2 q hq).1, hN⟩, (h_min_image_2 q hq).2⟩
  have htail : |∑ q ∈ U, (indicator_prop (no_high_power_divisibility q.1 q.2 ∧
        (product_of_powers_times_opaque f q.1 q.2 : ℝ) ≤ X) -
        ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, weighted_indicator f X m q.1 q.2)| ≤
      9 * (tower_2_pow n : ℝ) ^ 2 * weighted_count_bound C₁ C₂ n *
        X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) := by
    have hW : ∀ q ∈ U, indicator_prop (representability_condition_weierstrass_curve_modular_arithmetic f X Y q.1 q.2) *
          (9 * 3 ^ (large_prime_factor_product q.1 q.2).primeFactors.card) ≤
        indicator_prop (representability_condition_weierstrass_curve_modular_arithmetic f X Y q.1 q.2) *
          (9 * ((tower_2_pow n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by
      intro q _
      unfold indicator_prop
      split_ifs with h
      · gcongr
        exact h_kernel_bound_3 f n X Y hX hY q.1 q.2 h
      · simp
    have h_factorization_4 := h_intro_var_11 f n X Y hY hYX (U.filter fun q => representability_condition_weierstrass_curve_modular_arithmetic f X Y q.1 q.2)
      fun q hq => (Finset.mem_filter.1 hq).2
    have exp_nilpotent_intertiner : X ^ ((5 : ℝ) / 6 + 3 / ((n : ℝ) + 1)) =
        X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * X ^ (2 / ((n : ℝ) + 1)) := by
      rw [← Real.rpow_add (by linarith)]
      ring_nf
    calc _ ≤ ∑ q ∈ U, |indicator_prop (no_high_power_divisibility q.1 q.2 ∧
            (product_of_powers_times_opaque f q.1 q.2 : ℝ) ≤ X) -
            ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, weighted_indicator f X m q.1 q.2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ U, indicator_prop (representability_condition_weierstrass_curve_modular_arithmetic f X Y q.1 q.2) *
            (9 * 3 ^ (large_prime_factor_product q.1 q.2).primeFactors.card) :=
          Finset.sum_le_sum fun q hq => wronskian_vanishing_membership f X Y hY q.1 q.2 (h_min_image_2 q hq).1
      _ ≤ ∑ q ∈ U, indicator_prop (representability_condition_weierstrass_curve_modular_arithmetic f X Y q.1 q.2) *
            (9 * ((tower_2_pow n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := Finset.sum_le_sum hW
      _ = ((U.filter fun q => representability_condition_weierstrass_curve_modular_arithmetic f X Y q.1 q.2).card : ℝ) *
            (9 * ((tower_2_pow n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by
          rw [← Finset.sum_mul, sum_indicator_equals_card]
      _ ≤ weighted_count_bound C₁ C₂ n * X ^ ((5 : ℝ) / 6 + 1 / ((n : ℝ) + 1)) * Y ^ (-(1 : ℝ) / 36) *
            (9 * ((tower_2_pow n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)))) := by gcongr
      _ = _ := by rw [exp_nilpotent_intertiner]; ring
  have h_upper_bound : |∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (∑ q ∈ U, weighted_indicator f X m q.1 q.2 -
        archimedean_constant * counting_function_weierstrass_curve_modular_arithmetic f m * X ^ ((5 : ℝ) / 6))| ≤ 48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) :=
    calc _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, |∑ q ∈ U, weighted_indicator f X m q.1 q.2 -
            archimedean_constant * counting_function_weierstrass_curve_modular_arithmetic f m * X ^ ((5 : ℝ) / 6)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, 48 * (m : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3) := by
          refine Finset.sum_le_sum fun m hm => h_intro_8 f hf m X (Finset.mem_Icc.1 hm).1 ?_ U h_min_image_2
            (forall_m_in_finset_icc m hm)
          exact (Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans
            ((Nat.floor_le (by linarith)).trans hYX)
      _ = 48 * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (m : ℝ) ^ 13) * X ^ ((2 : ℝ) / 3) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 48 * Y ^ 14 * X ^ ((2 : ℝ) / 3) := by
          gcongr
          exact sum_powers_bound_by_integral (by linarith)
  have hsplit : (S.card : ℝ) -
      archimedean_constant * (∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, counting_function_weierstrass_curve_modular_arithmetic f m) * X ^ ((5 : ℝ) / 6) =
      ∑ q ∈ U, (indicator_prop (no_high_power_divisibility q.1 q.2 ∧ (product_of_powers_times_opaque f q.1 q.2 : ℝ) ≤ X) -
        ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, weighted_indicator f X m q.1 q.2) +
      ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, (∑ q ∈ U, weighted_indicator f X m q.1 q.2 -
        archimedean_constant * counting_function_weierstrass_curve_modular_arithmetic f m * X ^ ((5 : ℝ) / 6)) := by
    rw [hcard, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm (s := U),
      Finset.mul_sum, Finset.sum_mul]
    ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
