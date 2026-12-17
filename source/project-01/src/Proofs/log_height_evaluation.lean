import Mathlib
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Height
namespace ideal_saturation_main_theorems.log_height_evaluation_bounds
variable {K F ι : Type} [Field K] [CharZero K] [Field F]

section H
variable [NumberField F]
theorem height_sum_bound_root_of_unity_height (a b : F) : logHeight₁ (a + b) ≤ Module.finrank ℚ F + logHeight₁ a + logHeight₁ b := by
  have h := logHeight₁_add_le a b
  rw [totalWeight_eq_finrank] at h
  have : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos two_pos).trans (by norm_num)
  have p : (0 : ℝ) ≤ Module.finrank ℚ F := Nat.cast_nonneg _
  nlinarith
theorem logHeight_nat_bound (m : ℕ) : logHeight₁ (m : F) ≤ m * Module.finrank ℚ F := by
  induction m with
  | zero => simp
  | succ m ih =>
    have := height_sum_bound_root_of_unity_height (m : F) 1
    rw [logHeight₁_one] at this
    push_cast
    linarith
theorem log_height_division_bound (a b : F) : logHeight₁ (a / b) ≤ logHeight₁ a + logHeight₁ b := by
  have := logHeight₁_mul_le a b⁻¹
  rwa [logHeight₁_inv, ← div_eq_mul_inv] at this
theorem log_height_rational_bound (q : ℚ) : logHeight₁ (q : F) ≤ (q.num.natAbs + q.den : ℕ) * Module.finrank ℚ F := by
  have a : logHeight₁ (q.num : F) = logHeight₁ (q.num.natAbs : F) := by
    rcases Int.natAbs_eq q.num with e | e
    · rw [← Int.cast_natCast, ← e]
    · rw [← logHeight₁_neg (q.num.natAbs : F), ← Int.cast_natCast, ← Int.cast_neg, ← e]
  have := log_height_division_bound (q.num : F) q.den
  rw [← Rat.cast_def, a] at this
  have b := logHeight_nat_bound (F := F) q.num.natAbs
  have c := logHeight_nat_bound (F := F) q.den
  rw [Nat.cast_add]
  linarith
end H

theorem aeval_homogeneous_scaling_independence_valuation [Fintype ι] (P : MvPolynomial ι ℚ) : ∃ c : ℕ, ∀ (F : Type) [Field F] [NumberField F] (y : ι → F),
    logHeight₁ (aeval y P) ≤ c * (Module.finrank ℚ F + ∑ i, logHeight₁ (y i)) := by
  have s : ∀ (F : Type) [Field F] [NumberField F] (y : ι → F), 0 ≤ ∑ i, logHeight₁ (y i) := fun F _ _ y =>
    Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  induction P using MvPolynomial.induction_on with
  | C q =>
    refine ⟨q.num.natAbs + q.den, fun F _ _ y => ?_⟩
    rw [aeval_C, eq_ratCast]
    exact (log_height_rational_bound q).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (s F y)) (Nat.cast_nonneg _))
  | add p q hp hq =>
    obtain ⟨c, hp⟩ := hp
    obtain ⟨c', hq⟩ := hq
    refine ⟨c + c' + 1, fun F _ _ y => ?_⟩
    have := height_sum_bound_root_of_unity_height (aeval y p) (aeval y q)
    rw [map_add]
    push_cast
    linarith [hp F y, hq F y, s F y]
  | mul_X p i hp =>
    obtain ⟨c, hp⟩ := hp
    refine ⟨c + 1, fun F _ _ y => ?_⟩
    have := logHeight₁_mul_le (aeval y p) (y i)
    have t : logHeight₁ (y i) ≤ ∑ i, logHeight₁ (y i) := Finset.single_le_sum (f := fun i => logHeight₁ (y i)) (fun i _ => zero_le_logHeight₁ _) (Finset.mem_univ i)
    have p : (0 : ℝ) ≤ Module.finrank ℚ F := Nat.cast_nonneg _
    rw [map_mul, aeval_X]
    push_cast
    linarith [hp F y]

def implies_loc (x : ι → K) (u : MvPolynomial ι ℚ) : Subalgebra ℚ K where
  carrier := {w | ∃ (p : MvPolynomial ι ℚ) (m : ℕ), aeval x (u ^ m) * w = aeval x p}
  mul_mem' := fun {a b} ⟨p, m, e⟩ ⟨q, m', e'⟩ => ⟨p * q, m + m', by rw [pow_add, map_mul, map_mul, ← e, ← e']; ring⟩
  add_mem' := fun {a b} ⟨p, m, e⟩ ⟨q, m', e'⟩ => ⟨p * u ^ m' + q * u ^ m, m + m', by rw [pow_add, map_mul, map_add, map_mul, map_mul, ← e, ← e']; ring⟩
  algebraMap_mem' := fun c => ⟨C c, 0, by simp⟩

variable [CharZero F]
def tale_point_data (x : ι → K) (y : ι → F) (w : K) (z : F) : Prop := ∃ p q : MvPolynomial ι ℚ, aeval y q ≠ 0 ∧ aeval x q * w = aeval x p ∧ aeval y q * z = aeval y p
def ev (x : ι → K) (y : ι → F) (w : K) : F := Classical.epsilon (tale_point_data x y w)
variable {x : ι → K} {y : ι → F} (h : ∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0)
include h
theorem ev_eq_z {w : K} {z : F} (a : tale_point_data x y w z) : ev x y w = z := by
  obtain ⟨p', q', n', e', f'⟩ : tale_point_data x y w (ev x y w) := Classical.epsilon_spec ⟨z, a⟩
  obtain ⟨p, q, n, e, f⟩ := a
  have := h (p * q' - p' * q) (by rw [map_sub, map_mul, map_mul, ← e, ← e']; ring)
  rw [map_sub, map_mul, map_mul, ← f, ← f'] at this
  exact mul_left_cancel₀ (mul_ne_zero n n') (by linear_combination -this)
theorem ev_representative_exists {u : MvPolynomial ι ℚ} (n : aeval y u ≠ 0) (w : implies_loc x u) : tale_point_data x y w (ev x y w) := by
  obtain ⟨p, m, e⟩ := w.2
  have n' : aeval y (u ^ m) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ n
  have a : tale_point_data x y w (aeval y p / aeval y (u ^ m)) := ⟨p, _, n', e, mul_div_cancel₀ _ n'⟩
  rwa [ev_eq_z h a]
def hom {u : MvPolynomial ι ℚ} (n : aeval y u ≠ 0) : implies_loc x u →+* F where
  toFun w := ev x y w
  map_one' := ev_eq_z h ⟨1, 1, by simp, by simp, by simp⟩
  map_zero' := ev_eq_z h ⟨0, 1, by simp, by simp, by simp⟩
  map_mul' a b := by
    obtain ⟨p, q, o, e, f⟩ := ev_representative_exists h n a
    obtain ⟨p', q', o', e', f'⟩ := ev_representative_exists h n b
    refine ev_eq_z h ⟨p * p', q * q', by rw [map_mul]; exact mul_ne_zero o o', ?_, ?_⟩
    · rw [map_mul, map_mul, ← e, ← e', Subalgebra.coe_mul]; ring
    · rw [map_mul, map_mul, ← f, ← f']; ring
  map_add' a b := by
    obtain ⟨p, q, o, e, f⟩ := ev_representative_exists h n a
    obtain ⟨p', q', o', e', f'⟩ := ev_representative_exists h n b
    refine ev_eq_z h ⟨p * q' + p' * q, q * q', by rw [map_mul]; exact mul_ne_zero o o', ?_, ?_⟩
    · rw [map_mul, map_add, map_mul, map_mul, ← e, ← e', Subalgebra.coe_add]; ring
    · rw [map_mul, map_add, map_mul, map_mul, ← f, ← f']; ring
omit h [CharZero F] in
theorem isomorphic_extension_criterion (t : IntermediateField.adjoin ℚ (Set.range x) = ⊤) (w : K) : ∃ p q : MvPolynomial ι ℚ, aeval x q ≠ 0 ∧ aeval x q * w = aeval x p := by
  obtain ⟨p, q, e⟩ := (IntermediateField.mem_adjoin_range_iff ℚ x w).1 (t ▸ IntermediateField.mem_top)
  by_cases z : aeval x q = 0
  · exact ⟨0, 1, by simp, by simp [e, z]⟩
  · exact ⟨p, q, z, by rw [e, mul_div_cancel₀ _ z]⟩

end ideal_saturation_main_theorems.log_height_evaluation_bounds
