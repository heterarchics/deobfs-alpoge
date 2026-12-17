import Mathlib

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.hahn_series_order

theorem valuation_log_val_on_power {k : Type} [Field k] {x : k⸨X⸩} (hx : x ≠ 0) (n : ℕ) : (x ^ n).order = n * x.order := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, HahnSeries.order_mul (pow_ne_zero _ hx) hx, ih]
    push_cast; ring

theorem hahn_series_power_relation_implies_constant {k : Type} [Field k] {g : ℕ} (hg : 0 < g) (B : Subalgebra k k⸨X⸩)
    (hB : ∀ x ∈ B, (∀ n : ℤ, n ≤ 0 → x.coeff n = 0) → x = 0) (y z : k⸨X⸩) (hy : y ∈ B) (hz : z ∈ B)
    (hy0 : y ≠ 0) (norm_nonneg_z : z ≠ 0) (hyo : -((2 * g : ℕ) : ℤ) < y.order)
    (c : k) (hc : c ≠ 0) (h : y ^ (2 * g + 1) = HahnSeries.C c * z ^ (2 * g)) :
    ∃ t : k, t ≠ 0 ∧ z = HahnSeries.C t := by
  have hneg : ∀ x ∈ B, x ≠ 0 → x.order ≤ 0 := by
    intro x hx hx0
    by_contra hpos
    exact hx0 (hB x hx fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega))
  have hpo := hneg y hy hy0
  have h_valuation_nonneg_2 := hneg z hz norm_nonneg_z
  have add_order_eq_n : ((2 * g + 1 : ℕ) : ℤ) * y.order = ((2 * g : ℕ) : ℤ) * z.order := by
    have := congrArg HahnSeries.order h
    rwa [valuation_log_val_on_power hy0, HahnSeries.order_mul (HahnSeries.C_ne_zero hc) (pow_ne_zero _ norm_nonneg_z),
      HahnSeries.order_C, zero_add, valuation_log_val_on_power norm_nonneg_z] at this
  push_cast at add_order_eq_n hyo
  have h_cond : (0 : ℤ) < g := by exact_mod_cast hg
  have order_zero_2 : z.order = 0 := by
    have hp : y.order = 2 * g * (z.order - y.order) := by linarith
    rcases lt_trichotomy (z.order - y.order) 0 with hd | hd | hd
    · have : y.order ≤ -(2 * g) := by rw [hp]; nlinarith
      omega
    · rw [hd, mul_zero] at hp; omega
    · have : 2 * g ≤ y.order := by rw [hp]; nlinarith
      omega
  refine ⟨z.coeff 0, ?_, ?_⟩
  · have := HahnSeries.coeff_order_eq_zero.not.mpr norm_nonneg_z
    rwa [order_zero_2] at this
  · have hC : HahnSeries.C (z.coeff 0) ∈ B := by
      simpa [HahnSeries.algebraMap_apply'] using B.algebraMap_mem (z.coeff 0)
    have hdiff := hB (z - HahnSeries.C (z.coeff 0)) (B.sub_mem hz hC) fun n hn => by
      rcases lt_or_eq_of_le hn with hn | hn
      · rw [HahnSeries.coeff_sub, HahnSeries.coeff_eq_zero_of_lt_order (by omega), HahnSeries.C_apply]
        simp [hn.ne]
      · subst hn; simp [HahnSeries.C_apply]
    exact sub_eq_zero.mp hdiff

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.hahn_series_order
