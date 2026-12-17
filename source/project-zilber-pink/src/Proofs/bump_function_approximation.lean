module
public import Proofs.ceil_iterate_bound
public import Proofs.bump_function_sums

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve

def nonneg_bump_function (η : ℝ) : ℝ → ℝ≥0 := fun x => (triangular_ramp_function η x).toNNReal

namespace bump_function_approximation

theorem bump_function_nonneg_bump_function_approximation {η : ℝ} (hη : 0 < η) (x : ℝ) : 0 ≤ triangular_ramp_function η x := by
  unfold triangular_ramp_function
  exact div_nonneg (le_max_left _ _) hη.le

theorem bump_function_upper_bound {η : ℝ} (hη : 0 < η) (x : ℝ) : triangular_ramp_function η x ≤ 1 / 2 := by
  unfold triangular_ramp_function
  rw [div_le_iff₀ hη]
  have h1 : min (1 + η / 2 - x) (2 * x - 2 + η / 2) ≤ η / 2 := by
    rcases le_total x 1 with h | h
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  have h2 : max 0 (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) ≤ η / 2 := max_le (by linarith) h1
  linarith

theorem bump_function_support {η x : ℝ} (hη : 0 < η) (h : 0 < triangular_ramp_function η x) :
    x ∈ Set.Ioo (1 - η / 4) (1 + η / 2) := by
  unfold triangular_ramp_function at h
  have hm : 0 < min (1 + η / 2 - x) (2 * x - 2 + η / 2) := by
    by_contra hc
    push_neg at hc
    rw [max_eq_left hc, zero_div] at h
    exact lt_irrefl _ h
  have ha := lt_of_lt_of_le hm (min_le_left _ _)
  have hb := lt_of_lt_of_le hm (min_le_right _ _)
  constructor <;> linarith

theorem bump_function_lower_bound_near_one {η x : ℝ} (hη : 0 < η) (hx : x ∈ Set.Icc (1 - η / 8) (1 + η / 8)) :
    1 / 4 ≤ triangular_ramp_function η x := by
  obtain ⟨h1, h2⟩ := hx
  unfold triangular_ramp_function
  rw [le_div_iff₀ hη]
  have h3 : η / 4 ≤ min (1 + η / 2 - x) (2 * x - 2 + η / 2) := le_min (by linarith) (by linarith)
  have h4 := h3.trans (le_max_right 0 _)
  linarith

theorem bump_function_lipschitz {η : ℝ} (hη : 0 < η) (x y : ℝ) : |triangular_ramp_function η x - triangular_ramp_function η y| ≤ 2 / η * |x - y| := by
  unfold triangular_ramp_function
  rw [← sub_div, abs_div, abs_of_pos hη, div_le_iff₀ hη]
  have h1 := abs_max_sub_max_le_max (0 : ℝ) (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) 0
    (min (1 + η / 2 - y) (2 * y - 2 + η / 2))
  have h2 := abs_min_sub_min_le_max (1 + η / 2 - x) (2 * x - 2 + η / 2) (1 + η / 2 - y) (2 * y - 2 + η / 2)
  have e1 : |1 + η / 2 - x - (1 + η / 2 - y)| = |x - y| := by
    rw [show 1 + η / 2 - x - (1 + η / 2 - y) = -(x - y) by ring, abs_neg]
  have e2 : |2 * x - 2 + η / 2 - (2 * y - 2 + η / 2)| = 2 * |x - y| := by
    rw [show 2 * x - 2 + η / 2 - (2 * y - 2 + η / 2) = 2 * (x - y) by ring, abs_mul, abs_two]
  rw [sub_self, abs_zero] at h1
  rw [e1, e2] at h2
  have h3 : max |x - y| (2 * |x - y|) = 2 * |x - y| := max_eq_right (by linarith [abs_nonneg (x - y)])
  rw [h3] at h2
  have h4 : max 0 |min (1 + η / 2 - x) (2 * x - 2 + η / 2) - min (1 + η / 2 - y) (2 * y - 2 + η / 2)| ≤
      2 * |x - y| := max_le (by positivity) h2
  have h5 : 2 / η * |x - y| * η = 2 * |x - y| := by field_simp
  linarith [h1.trans h4]

theorem soft_threshold_formula (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) = max ((f μ : ℝ) - max μ 0 / k) ((f μ : ℝ) / 2) := by
  unfold upper_bound_function_additive_combinatorics_sieve
  simp only [NNReal.coe_max, NNReal.coe_sub_def, NNReal.coe_div, Real.coe_toNNReal', NNReal.coe_natCast,
    NNReal.coe_ofNat]
  have h0 : (0 : ℝ) ≤ (f μ : ℝ) / 2 := by positivity
  rcases le_total ((f μ : ℝ) - max μ 0 / k) 0 with h | h
  · rw [max_eq_right h, max_eq_right h0, max_eq_right (h.trans h0)]
  · rw [max_eq_left h]

theorem k_approx_upper_bound (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : (upper_bound_function_additive_combinatorics_sieve k f μ : ℝ) ≤ f μ := by
  rw [soft_threshold_formula]
  have h1 : 0 ≤ max μ 0 / k := div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  have h2 : (0 : ℝ) ≤ f μ := NNReal.coe_nonneg _
  exact max_le (by linarith) (by linarith)

theorem k_approx_lower_bound (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : (f μ : ℝ) - max μ 0 / k ≤ upper_bound_function_additive_combinatorics_sieve k f μ := by
  rw [soft_threshold_formula]
  exact le_max_left _ _

theorem k_approx_lipschitz (k : ℕ) {f : ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, |(f x : ℝ) - f y| ≤ C * |x - y|) (x y : ℝ) :
    |(upper_bound_function_additive_combinatorics_sieve k f x : ℝ) - upper_bound_function_additive_combinatorics_sieve k f y| ≤ (C + 1 / k) * |x - y| := by
  rw [soft_threshold_formula, soft_threshold_formula]
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · have hk : |max x 0 / k - max y 0 / k| ≤ 1 / k * |x - y| := by
      rw [← sub_div, abs_div, Nat.abs_cast, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (abs_max_sub_max_le_abs x y 0) (Nat.cast_nonneg k)
    calc |(f x : ℝ) - max x 0 / k - ((f y : ℝ) - max y 0 / k)|
        = |((f x : ℝ) - f y) - (max x 0 / k - max y 0 / k)| := by congr 1; ring
      _ ≤ |(f x : ℝ) - f y| + |max x 0 / k - max y 0 / k| := abs_sub _ _
      _ ≤ C * |x - y| + 1 / k * |x - y| := add_le_add (hf x y) hk
      _ = (C + 1 / k) * |x - y| := by ring
  · rw [← sub_div, abs_div, abs_two]
    have h1 := hf x y
    have h2 : (0 : ℝ) ≤ 1 / k := div_nonneg zero_le_one (Nat.cast_nonneg k)
    have h3 := abs_nonneg (x - y)
    nlinarith

theorem measurable_op_k (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) : Measurable (upper_bound_function_additive_combinatorics_sieve k f) := by
  unfold upper_bound_function_additive_combinatorics_sieve
  fun_prop

theorem k_approx_iterate_measurable (k n : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    Measurable ((upper_bound_function_additive_combinatorics_sieve k)^[n] f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact measurable_op_k k ih

theorem k_approx_iterate_upper_bound (k n : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : ((upper_bound_function_additive_combinatorics_sieve k)^[n] f μ : ℝ) ≤ f μ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply']; exact (k_approx_upper_bound k _ μ).trans ih

theorem k_approx_iterate_lower_bound (k n : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (f μ : ℝ) - n * (max μ 0 / k) ≤ (upper_bound_function_additive_combinatorics_sieve k)^[n] f μ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h1 := k_approx_lower_bound k ((upper_bound_function_additive_combinatorics_sieve k)^[n] f) μ
    have h2 : (((n + 1 : ℕ) : ℝ)) * (max μ 0 / k) = n * (max μ 0 / k) + max μ 0 / k := by push_cast; ring
    rw [h2]
    linarith

theorem k_approx_iterate_lipschitz (k n : ℕ) {f : ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x y, |(f x : ℝ) - f y| ≤ C * |x - y|) :
    ∀ x y : ℝ, |((upper_bound_function_additive_combinatorics_sieve k)^[n] f x : ℝ) - (upper_bound_function_additive_combinatorics_sieve k)^[n] f y| ≤ (C + n * (1 / k)) * |x - y| := by
  induction n with
  | zero => intro x y; simpa using hf x y
  | succ n ih =>
    intro x y
    rw [Function.iterate_succ_apply']
    have hC' : 0 ≤ C + n * (1 / k) := by positivity
    have h1 := k_approx_lipschitz k hC' ih x y
    have h2 : C + ((n + 1 : ℕ) : ℝ) * (1 / k) = C + n * (1 / k) + 1 / k := by push_cast; ring
    rw [h2]
    exact h1

theorem eq_bump_function_approximation {η : ℝ} (hη : 0 < η) (x : ℝ) : (nonneg_bump_function η x : ℝ) = triangular_ramp_function η x :=
  Real.coe_toNNReal _ (bump_function_nonneg_bump_function_approximation hη x)

end bump_function_approximation

open bump_function_approximation

theorem measurable_additive_combinatorics_sieve_4 (η : ℝ) : Measurable (nonneg_bump_function η) := by
  have h : Continuous fun x : ℝ => triangular_ramp_function η x := by
    unfold triangular_ramp_function
    fun_prop
  exact h.measurable.real_toNNReal


theorem bounded_by_one_additive_combinatorics_sieve_4 {η : ℝ} (hη : 0 < η) (x : ℝ) : nonneg_bump_function η x ≤ 1 := by
  have h : (nonneg_bump_function η x : ℝ) ≤ 1 := by rw [eq_bump_function_approximation hη]; linarith [bump_function_upper_bound hη x]
  exact_mod_cast h

theorem le_x {η : ℝ} (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (x : ℝ) (hx : 0 ≤ x) :
    (nonneg_bump_function η x : ℝ) ≤ x := by
  rw [eq_bump_function_approximation hη]
  rcases le_or_gt (1 / 2) x with h | h
  · exact (bump_function_upper_bound hη x).trans h
  · have h0 : triangular_ramp_function η x = 0 := by
      unfold triangular_ramp_function
      have h1 : min (1 + η / 2 - x) (2 * x - 2 + η / 2) ≤ 0 := (min_le_right _ _).trans (by linarith)
      rw [max_eq_left h1, zero_div]
    rw [h0]
    exact hx

theorem nonzero_support_additive_combinatorics_sieve {η l : ℝ} (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hl : 2 ≤ l) (x : ℝ)
    (hx : nonneg_bump_function η x ≠ 0) : x ∈ Set.Icc (1 / l) 2 := by
  have hpos : 0 < triangular_ramp_function η x := by
    by_contra hle
    push_neg at hle
    exact hx (Real.toNNReal_eq_zero.mpr hle)
  obtain ⟨h1, h2⟩ := bump_function_support hη hpos
  have hx1 : 1 / 2 ≤ x := by linarith
  constructor
  · rw [div_le_iff₀ (by linarith)]
    calc (1 : ℝ) = 1 / 2 * 2 := by norm_num
      _ ≤ x * l := mul_le_mul hx1 hl (by norm_num) (by linarith)
  · linarith

theorem composed_measurable (η L : ℝ) : Measurable (iterate_operator L (nonneg_bump_function η)) :=
  k_approx_iterate_measurable _ _ (measurable_additive_combinatorics_sieve_4 η)

theorem property_of_composition {η L : ℝ} (hη : 0 < η) (eta_bound : η ≤ 1 / 5) (hL : 1 ≤ L) :
    bump_function_properties_additive_combinatorics_sieve η fun x => (iterate_operator L (nonneg_bump_function η) x : ℝ) := by
  have hlen : 0 < ceil_four_L L := by
    unfold ceil_four_L
    exact Nat.ceil_pos.mpr (by linarith)
  have h_ratio_in_oval : (ceil_four_L L : ℝ) * (1 / (twenty_times_ceil_four_L L : ℝ)) = 1 / 20 := by
    unfold twenty_times_ceil_four_L
    have h : (ceil_four_L L : ℝ) ≠ 0 := by exact_mod_cast hlen.ne'
    push_cast
    field_simp
  have hle : ∀ x, (iterate_operator L (nonneg_bump_function η) x : ℝ) ≤ triangular_ramp_function η x := fun x => by
    have h := k_approx_iterate_upper_bound (twenty_times_ceil_four_L L) (ceil_four_L L) (nonneg_bump_function η) x
    rw [eq_bump_function_approximation hη] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply bump_function_support hη
    rcases (bump_function_nonneg_bump_function_approximation hη x).lt_or_eq with h | h
    · exact h
    · exfalso
      apply hx
      exact le_antisymm ((hle x).trans h.symm.le) (NNReal.coe_nonneg _)
  · intro x
    exact NNReal.coe_nonneg _
  · intro x
    exact (hle x).trans (bump_function_upper_bound hη x)
  · intro x y
    have h := k_approx_iterate_lipschitz (twenty_times_ceil_four_L L) (ceil_four_L L) (f := nonneg_bump_function η) (C := 2 / η)
      (by positivity) (fun x y => by rw [eq_bump_function_approximation hη, eq_bump_function_approximation hη]; exact bump_function_lipschitz hη x y) x y
    rw [h_ratio_in_oval] at h
    show |(iterate_operator L (nonneg_bump_function η) x : ℝ) - iterate_operator L (nonneg_bump_function η) y| ≤ (2 / η + 1) * |x - y|
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · intro x hx
    have h := k_approx_iterate_lower_bound (twenty_times_ceil_four_L L) (ceil_four_L L) (nonneg_bump_function η) x
    rw [eq_bump_function_approximation hη] at h
    have hq := bump_function_lower_bound_near_one hη hx
    obtain ⟨hx1, hx2⟩ := hx
    have hm : max x 0 = x := max_eq_left (by linarith)
    have he : (ceil_four_L L : ℝ) * (max x 0 / twenty_times_ceil_four_L L) = x / 20 := by
      rw [hm, show (ceil_four_L L : ℝ) * (x / twenty_times_ceil_four_L L) = x * ((ceil_four_L L : ℝ) * (1 / twenty_times_ceil_four_L L)) by ring,
        h_ratio_in_oval]
      ring
    rw [he] at h
    show 1 / 8 ≤ (iterate_operator L (nonneg_bump_function η) x : ℝ)
    have h' : triangular_ramp_function η x - x / 20 ≤ (iterate_operator L (nonneg_bump_function η) x : ℝ) := h
    linarith

end additive_combinatorics_sieve
