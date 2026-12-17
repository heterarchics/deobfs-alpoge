module
public import Proofs.ultrafilter_height_axioms

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
open NumberField Height Module diophantine_approximation_height_bounds

section Height
variable {F : Type} [Field F] [NumberField F]

private lemma finrank_positive_valuation_height_bounds_5_2 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private lemma total_weight_equals_finrank : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

private lemma height_nonneg_height_reduction_main_theorem (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) finrank_positive_valuation_height_bounds_5_2.le

private lemma ht_zero_valuation_height_bounds_5 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

private lemma ht_one_valuation_height_bounds_5 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

private lemma ht_add_le_valuation_height_bounds_5 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_positive_valuation_height_bounds_5_2 (F := F)
  have h := logHeight₁_add_le x y
  rw [total_weight_equals_finrank] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private lemma log_two_le_one_height_and_iterate_bounds : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma ht_mul_le_valuation_height_bounds_5 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

private lemma ht_inv_valuation_height_bounds_5 (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

private lemma ht_neg_valuation_height_bounds_5 (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

private lemma height_nat_le_mul_log2 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, ht_zero_valuation_height_bounds_5, le_refl]
  | succ n ih =>
    push_cast
    have h := ht_add_le_valuation_height_bounds_5 (n : F) 1
    rw [ht_one_valuation_height_bounds_5] at h
    linarith

private lemma ht_int_eq_log_max (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact height_nat_le_mul_log2 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, ht_neg_valuation_height_bounds_5]
    exact height_nat_le_mul_log2 _

private lemma height_rat_le_bound (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  rw [Rat.cast_def, div_eq_mul_inv]
  have h1 := ht_mul_le_valuation_height_bounds_5 (r.num : F) (r.den : F)⁻¹
  rw [ht_inv_valuation_height_bounds_5] at h1
  have h2 := ht_int_eq_log_max (F := F) r.num
  have h3 := height_nat_le_mul_log2 (F := F) r.den
  linarith

end Height

theorem height_basic_properties_hold : good_curve_structure := by
  refine ⟨fun F _ _ => ⟨ht_zero_valuation_height_bounds_5, ht_one_valuation_height_bounds_5, fun x y => ⟨height_nonneg_height_reduction_main_theorem x, ?_, ht_mul_le_valuation_height_bounds_5 x y, ht_neg_valuation_height_bounds_5 x, ht_inv_valuation_height_bounds_5 x⟩⟩,
    fun q => ⟨(q.num.natAbs + q.den) * Real.log 2, fun F _ _ => height_rat_le_bound q⟩⟩
  have h := ht_add_le_valuation_height_bounds_5 x y
  have h2 := log_two_le_one_height_and_iterate_bounds
  linarith

end bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
