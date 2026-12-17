module
public import Proofs.diophantine_approximation_7

@[expose] public section

open scoped BigOperators

namespace bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem

def product_of_denominators_filtered_submodule_main_theorem {ι : Type} [Fintype ι] (t : ι → ℚ) : ℕ := ∏ l, (t l).den

def num_times_other_denominators {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) : ℤ :=
  (t l).num * ∏ l' ∈ Finset.univ.erase l, ((t l').den : ℤ)

def max_num_den_filtered_submodule_main_theorem {ι : Type} (t : ι → ℚ) (l : ι) : ℕ := max (t l).num.natAbs (t l).den

theorem log_max_num_den_eq_logHeight1 {ι : Type} (t : ι → ℚ) (l : ι) :
    Real.log (max_num_den_filtered_submodule_main_theorem t l : ℝ) = Height.logHeight₁ (t l) :=
  (Rat.logHeight₁_eq_log_max (t l)).symm

theorem log_height_bound_by_P (a : ℤ) (P : ℕ) (hP : 1 ≤ P) (h : a.natAbs ≤ P) :
    one_le_pow_2 a ≤ Real.log (P : ℝ) := by
  have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have ha : |(a : ℝ)| ≤ P := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast h
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hP' ha)

theorem log_product_height_bound {ι : Type} [Fintype ι] (t : ι → ℚ) (B : ℝ)
    (hB : ∀ l, Height.logHeight₁ (t l) ≤ B) :
    Real.log ((∏ l, max_num_den_filtered_submodule_main_theorem t l : ℕ) : ℝ) ≤ Fintype.card ι * B := by
  have hpos : ∀ l, (max_num_den_filtered_submodule_main_theorem t l : ℝ) ≠ 0 := fun l => by
    have : 1 ≤ max_num_den_filtered_submodule_main_theorem t l := le_trans (t l).den_pos (le_max_right _ _)
    positivity
  push_cast
  rw [Real.log_prod (fun l _ => hpos l)]
  calc ∑ l, Real.log (max_num_den_filtered_submodule_main_theorem t l : ℝ) ≤ ∑ _l : ι, B :=
        Finset.sum_le_sum fun l _ => (log_max_num_den_eq_logHeight1 t l).le.trans (hB l)
    _ = Fintype.card ι * B := by simp

theorem product_max_num_den_ge_one {ι : Type} [Fintype ι] (t : ι → ℚ) : 1 ≤ ∏ l, max_num_den_filtered_submodule_main_theorem t l :=
  Finset.one_le_prod' fun l _ => le_trans (t l).den_pos (le_max_right _ _)

theorem clear_denominators_identity {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → ℚ) (l : ι) :
    (num_times_other_denominators t l : ℚ) = (product_of_denominators_filtered_submodule_main_theorem t : ℤ) * t l := by
  rw [num_times_other_denominators, product_of_denominators_filtered_submodule_main_theorem]
  push_cast
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  rw [← Rat.mul_den_eq_num (t l)]
  ring

theorem padic_val_negative_if_prime_divides_den (q : ℕ) (hq : q.Prime) (r : ℚ) (h : q ∣ r.den) :
    padicValRat q r < 0 := by
  haveI := Fact.mk hq
  have hnum : ¬ (q : ℤ) ∣ r.num := by
    intro hn
    have h1 : q ∣ r.num.natAbs := Int.natCast_dvd.mp hn
    have h2 : q ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h1 h
    rw [r.reduced] at h2
    exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
  have h0 : padicValInt q r.num = 0 := padicValInt.eq_zero_of_not_dvd hnum
  have h3 : 1 ≤ padicValNat q r.den := one_le_padicValNat_of_dvd r.den_nz h
  rw [padicValRat, h0]
  omega

theorem rational_to_integer_clearing_main : rational_to_integer_clearing := by
  intro ι _ t B hB _
  classical
  refine ⟨(product_of_denominators_filtered_submodule_main_theorem t : ℤ), num_times_other_denominators t, ?_, fun l => clear_denominators_identity t l, ?_, fun l => ?_, ?_⟩
  · have : 0 < product_of_denominators_filtered_submodule_main_theorem t := Finset.prod_pos fun l _ => (t l).den_pos
    exact_mod_cast this
  · refine (log_height_bound_by_P _ _ (product_max_num_den_ge_one t) ?_).trans (log_product_height_bound t B hB)
    rw [Int.natAbs_natCast, product_of_denominators_filtered_submodule_main_theorem]
    exact Finset.prod_le_prod' fun l _ => le_max_right _ _
  · refine (log_height_bound_by_P _ _ (product_max_num_den_ge_one t) ?_).trans (log_product_height_bound t B hB)
    rw [num_times_other_denominators, Int.natAbs_mul, ← Nat.cast_prod, Int.natAbs_natCast,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    exact Nat.mul_le_mul (le_max_left _ _) (Finset.prod_le_prod' fun l' _ => le_max_right _ _)
  · intro q hq boolean_component_weight eval_homogeneous_division_equivalence
    have matrix_entry_decomp : q ∣ product_of_denominators_filtered_submodule_main_theorem t := by exact_mod_cast eval_homogeneous_division_equivalence
    rw [product_of_denominators_filtered_submodule_main_theorem] at matrix_entry_decomp
    obtain ⟨l, -, hl⟩ := (Prime.dvd_finset_prod_iff hq.prime _).mp matrix_entry_decomp
    exact absurd (boolean_component_weight l) (not_le.mpr (padic_val_negative_if_prime_divides_den q hq (t l) hl))

end bounded_height_framework.height_bound_implications.filtered_submodule_main_theorem
