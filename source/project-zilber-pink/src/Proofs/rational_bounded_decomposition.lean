import Proofs.fast_growing_bounds_2
import Proofs.iterated_power_tower

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.B
open approximation_growth_bounds (growth_param_conditions E Le)
variable {B B' j k R : ℕ} {p q : ℚ}

theorem bounded_iff_rat_decomposition : rational_bounded_by B q ↔ ∃ (a : ℤ) (d : ℕ), a.natAbs ≤ B ∧ 0 < d ∧ d ≤ B ∧ q = a / d := by
  refine ⟨fun h => ⟨_, _, h.1, q.den_pos, h.2, q.num_div_den.symm⟩, ?_⟩
  rintro ⟨a, d, h1, d0, h2, rfl⟩
  rw [← Int.cast_natCast, ← Rat.divInt_eq_div]
  refine ⟨?_, (Nat.le_of_dvd d0 (Int.natCast_dvd_natCast.1 (Rat.den_dvd a d))).trans h2⟩
  obtain rfl | a0 := eq_or_ne a 0
  · simp
  · exact (Nat.le_of_dvd (Int.natAbs_pos.2 a0) (Int.natAbs_dvd_natAbs.2 (Rat.num_dvd a (by exact_mod_cast d0.ne')))).trans h1
theorem bounded_monotone_monotonicity_growth_bounds (h : rational_bounded_by B q) (l : B ≤ B') : rational_bounded_by B' q := ⟨h.1.trans l, h.2.trans l⟩
theorem integer_is_bounded {a : ℤ} (h : |a| ≤ B) (l : 0 < B) : rational_bounded_by B a := ⟨by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h, l⟩
theorem bounded_implies_abs_le (h : rational_bounded_by B q) : |q| ≤ B := by
  rw [← q.num_div_den, abs_div, Nat.abs_cast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q.den_pos)).trans (Nat.cast_le.2 h.1)
theorem bounded_mul_monotonicity_growth_bounds (h : rational_bounded_by B p) (h' : rational_bounded_by B' q) : rational_bounded_by (B * B') (p * q) := by
  obtain ⟨a, d, a1, d0, d1, rfl⟩ := bounded_iff_rat_decomposition.1 h
  obtain ⟨b, e, bound_iterated, e0, e1, rfl⟩ := bounded_iff_rat_decomposition.1 h'
  exact bounded_iff_rat_decomposition.2 ⟨a * b, d * e, (Int.natAbs_mul a b).trans_le (Nat.mul_le_mul a1 bound_iterated), by positivity, Nat.mul_le_mul d1 e1, by
    push_cast; rw [div_mul_div_comm]⟩
theorem bounded_add_monotonicity_growth_bounds (h : rational_bounded_by B p) (h' : rational_bounded_by B' q) : rational_bounded_by (B * B' + B * B') (p + q) := by
  obtain ⟨a, d, a1, d0, d1, rfl⟩ := bounded_iff_rat_decomposition.1 h
  obtain ⟨b, e, bound_iterated, e0, e1, rfl⟩ := bounded_iff_rat_decomposition.1 h'
  refine bounded_iff_rat_decomposition.2 ⟨a * e + d * b, d * e, (Int.natAbs_add_le _ _).trans ?_, by positivity,
    (Nat.mul_le_mul d1 e1).trans (Nat.le_add_right _ _), by push_cast; field_simp⟩
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul a1 e1) (Nat.mul_le_mul d1 bound_iterated)
theorem theorem_height_additivity {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, rational_bounded_by B (f i)) : rational_bounded_by ((B + B) ^ s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ', add_mul]
    exact bounded_add_monotonicity_growth_bounds (h a) ih
def bounded_at_level (j R : ℕ) (q : ℚ) : Prop := ∃ B, rational_bounded_by B q ∧ Le j R B
def matrix_entry_bound_diophantine_approximation_bounds_7 {a b : Type} (j R : ℕ) (A : Matrix a b ℚ) : Prop := ∀ x y, bounded_at_level j R (A x y)
namespace bounded_at_level
theorem le_of_le_R (h : rational_bounded_by B q) (l : B ≤ R) : bounded_at_level j R q := ⟨B, h, .le_of_le_R l⟩
theorem mono (h : bounded_at_level j R q) (l : j ≤ k := by omega) : bounded_at_level k R q := h.imp fun _ a => ⟨a.1, a.2.mono l⟩
theorem bound_witness (b : growth_param_conditions R) (h : bounded_at_level j R q) : rational_bounded_by (approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness j R) q := h.elim fun _ a => bounded_monotone_monotonicity_growth_bounds a.1 (a.2 b)
theorem approximate_function (b : growth_param_conditions R) (h : bounded_at_level j (E k R) q) (l : j ≤ 99 := by omega) : rational_bounded_by (E (k + 1) R) q :=
  h.elim fun _ a => bounded_monotone_monotonicity_growth_bounds a.1 (approximation_growth_bounds.approximate_function b (a.2.mono l))
theorem mul (h : bounded_at_level j R p) (h' : bounded_at_level j R q) : bounded_at_level (j + 1) R (p * q) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, bounded_mul_monotonicity_growth_bounds a a', b.mul b'⟩
theorem add (h : bounded_at_level j R p) (h' : bounded_at_level j R q) : bounded_at_level (j + 2) R (p + q) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, bounded_add_monotonicity_growth_bounds a a', (b.mul b').add (b.mul b')⟩
theorem neg_2 (h : bounded_at_level j R q) : bounded_at_level j R (-q) := h.imp fun _ a => ⟨⟨by simpa using a.1.1, a.1.2⟩, a.2⟩
theorem sub_2 (h : bounded_at_level j R p) (h' : bounded_at_level j R q) : bounded_at_level (j + 2) R (p - q) := sub_eq_add_neg p q ▸ h.add h'.neg_2
theorem ite_bound (c : Prop) [Decidable c] (h : bounded_at_level j R p) : bounded_at_level j R (if c then p else 0) := by
  split_ifs
  exacts [h, ⟨1, ⟨by simp, by simp⟩, .rational_num_bound⟩]
theorem one_2 : bounded_at_level j R 1 := ⟨1, ⟨by simp, by simp⟩, .rational_num_bound⟩
theorem height_sum_le_bounded_arithmetic_instances_3 {ι : Type} [Fintype ι] {f : ι → ℚ} (b : growth_param_conditions R) (c : Le j R (Fintype.card ι)) (h : ∀ i, bounded_at_level j R (f i)) :
    bounded_at_level (j + 3) R (∑ i, f i) := ⟨_, theorem_height_additivity _ fun i => (h i).bound_witness b, (Le.add (fun _ => le_rfl) fun _ => le_rfl).pow (c.mono (by omega))⟩
end bounded_at_level
namespace matrix_entry_bound_diophantine_approximation_bounds_7
variable {a b c : Type} {A A' : Matrix a b ℚ}
theorem mono (h : matrix_entry_bound_diophantine_approximation_bounds_7 j R A) (l : j ≤ k := by omega) : matrix_entry_bound_diophantine_approximation_bounds_7 k R A := fun x y => (h x y).mono l
theorem add (h : matrix_entry_bound_diophantine_approximation_bounds_7 j R A) (h' : matrix_entry_bound_diophantine_approximation_bounds_7 j R A') : matrix_entry_bound_diophantine_approximation_bounds_7 (j + 2) R (A + A') := fun x y => (h x y).add (h' x y)
theorem sub_2 (h : matrix_entry_bound_diophantine_approximation_bounds_7 j R A) (h' : matrix_entry_bound_diophantine_approximation_bounds_7 j R A') : matrix_entry_bound_diophantine_approximation_bounds_7 (j + 2) R (A - A') := fun x y => (h x y).sub_2 (h' x y)
theorem smul (h : bounded_at_level j R q) (h' : matrix_entry_bound_diophantine_approximation_bounds_7 j R A) : matrix_entry_bound_diophantine_approximation_bounds_7 (j + 1) R (q • A) := fun x y => h.mul (h' x y)
theorem one_2 [DecidableEq a] : matrix_entry_bound_diophantine_approximation_bounds_7 j R (1 : Matrix a a ℚ) := fun _ _ => bounded_at_level.ite_bound _ bounded_at_level.one_2
theorem mul [Fintype b] {C : Matrix b c ℚ} (g : growth_param_conditions R) (l : Fintype.card b ≤ R) (h : matrix_entry_bound_diophantine_approximation_bounds_7 j R A) (h' : matrix_entry_bound_diophantine_approximation_bounds_7 j R C) :
    matrix_entry_bound_diophantine_approximation_bounds_7 (j + 4) R (A * C) := fun x y => bounded_at_level.height_sum_le_bounded_arithmetic_instances_3 g (.le_of_le_R l) fun i => (h x i).mul (h' i y)
theorem height_sum_le_bounded_arithmetic_instances_3 {ι : Type} [Fintype ι] {f : ι → Matrix a b ℚ} (g : growth_param_conditions R) (l : Fintype.card ι ≤ R) (h : ∀ i, matrix_entry_bound_diophantine_approximation_bounds_7 j R (f i)) :
    matrix_entry_bound_diophantine_approximation_bounds_7 (j + 3) R (∑ i, f i) := fun x y => by rw [Matrix.sum_apply]; exact bounded_at_level.height_sum_le_bounded_arithmetic_instances_3 g (.le_of_le_R l) fun i => h i x y
end matrix_entry_bound_diophantine_approximation_bounds_7

end fast_growing_bounds_algebraic.B
