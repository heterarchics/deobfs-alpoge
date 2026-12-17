module
public import Proofs.weierstrass_isogeny_lattice

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

theorem ht_nat_cast (n : ℕ) : ht (n : F) = log n := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hfin : ∀ w : FinitePlace F, log⁺ (w (n : F)) = 0 := by
    intro w
    rw [posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    rw [← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply, FinitePlace.norm_embedding]
    exact HeightOneSpectrum.adicAbv_natCast_le_one _ _ n
  have hinf : ∀ w : InfinitePlace F, log⁺ (w (n : F)) = log n := by
    intro w
    rw [InfinitePlace.map_natCast, log_of_nat_eq_posLog]
  unfold ht
  rw [NumberField.logHeight₁_eq, finsum_congr hfin, finsum_zero, add_zero]
  simp_rw [hinf]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  field_simp

theorem height_div_bound_valuation_height_bounds_5 (x : F) (n : ℕ) (hn : 1 ≤ n) : ht x ≤ ht (x / n) + log n := by
  have quadratic_form_real_part_nonnegativity : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hmul := Height.logHeight₁_mul_le (x / n) (n : F)
  rw [div_mul_cancel₀ x quadratic_form_real_part_nonnegativity] at hmul
  rw [← ht_nat_cast (F := F) n]
  unfold ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right hmul hd.le

end valuation_height_bounds_4
