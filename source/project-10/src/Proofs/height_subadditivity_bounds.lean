module
public import Proofs.ultrafilter_height_axioms

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
open NumberField Height Module diophantine_approximation_height_bounds

section Height
variable {F : Type} [Field F] [NumberField F]

private lemma finrank_positive_height_bound_algebraic_independence : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

private lemma total_weight_equals_finrank : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

private lemma height_nonneg_height_bound_algebraic_independence (x : F) : 0 ≤ ht x := div_nonneg (zero_le_logHeight₁ x) finrank_positive_height_bound_algebraic_independence.le

private lemma height_zero_height_bound_algebraic_independence : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

private lemma height_one_height_bound_algebraic_independence : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

private lemma height_add_le_log2_add_height_bound_algebraic_independence (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := finrank_positive_height_bound_algebraic_independence (F := F)
  have h := logHeight₁_add_le x y
  rw [total_weight_equals_finrank] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

private lemma log_two_le_one_ultrafilter_height_main_assembly : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma height_mul_le_add_height_bound_algebraic_independence (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

private lemma height_inv_eq_height_bound_algebraic_independence (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

private lemma height_neg_eq_height_bound_algebraic_independence (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

private lemma height_nat_le_mul_log2 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, height_zero_height_bound_algebraic_independence, le_refl]
  | succ n ih =>
    push_cast
    have h := height_add_le_log2_add_height_bound_algebraic_independence (n : F) 1
    rw [height_one_height_bound_algebraic_independence] at h
    linarith

private lemma height_int_le_natAbs_mul_log2 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact height_nat_le_mul_log2 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, height_neg_eq_height_bound_algebraic_independence]
    exact height_nat_le_mul_log2 _

private lemma height_rat_le_bound (r : ℚ) : ht (r : F) ≤ (r.num.natAbs + r.den) * Real.log 2 := by
  rw [Rat.cast_def, div_eq_mul_inv]
  have h1 := height_mul_le_add_height_bound_algebraic_independence (r.num : F) (r.den : F)⁻¹
  rw [height_inv_eq_height_bound_algebraic_independence] at h1
  have h2 := height_int_le_natAbs_mul_log2 (F := F) r.num
  have h3 := height_nat_le_mul_log2 (F := F) r.den
  linarith

end Height

theorem height_basic_properties_hold : good_curve_structure := by
  refine ⟨fun F _ _ => ⟨height_zero_height_bound_algebraic_independence, height_one_height_bound_algebraic_independence, fun x y => ⟨height_nonneg_height_bound_algebraic_independence x, ?_, height_mul_le_add_height_bound_algebraic_independence x y, height_neg_eq_height_bound_algebraic_independence x, height_inv_eq_height_bound_algebraic_independence x⟩⟩,
    fun q => ⟨(q.num.natAbs + q.den) * Real.log 2, fun F _ _ => height_rat_le_bound q⟩⟩
  have h := height_add_le_log2_add_height_bound_algebraic_independence x y
  have h2 := log_two_le_one_ultrafilter_height_main_assembly
  linarith

end bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
