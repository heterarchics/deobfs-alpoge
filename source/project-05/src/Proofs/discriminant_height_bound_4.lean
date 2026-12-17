import Proofs.height_bound_substitution

noncomputable section
namespace bounded_height_framework.height_bound_framework
open NumberField Module bounded_height_framework.height_bound_monomial_system

namespace discr_log_bound_nonneg

theorem nonneg_discr_log_bound_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ discr_log_bound_height_bound_monomial_system F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discr_log_bound_height_bound_monomial_system
  linarith

theorem le_sum_mul_ge_one {ι : Type} [Fintype ι] (m u : ι → ℝ) (hm : ∀ v, 1 ≤ m v) (hu : ∀ v, 0 ≤ u v) (w : ι) :
    u w ≤ ∑ v, m v * u v := by
  calc u w ≤ m w * u w := le_mul_of_one_le_left (hu w) (hm w)
    _ ≤ ∑ v, m v * u v :=
      Finset.single_le_sum (f := fun v => m v * u v)
        (fun v _ => mul_nonneg (le_trans zero_le_one (hm v)) (hu v)) (Finset.mem_univ w)

end discr_log_bound_nonneg

open discr_log_bound_nonneg in
theorem prop_implication_c_height_bound_framework_4_3 : discr_log_bound_nonneg := by
  intro hP F _ _ x y hy bound_monotone_exponent w
  set h := diophantine_approximation_height_bounds.ht ((x : F) / y)
  set t : InfinitePlace F → ℝ := fun v => Real.log (max (v (x : F)) (v (y : F))) with ht
  have hsum := hP F x y hy
  have hN : 0 ≤ Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) := Real.log_natCast_nonneg _
  have h_nonzero_conductor : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have h_ih_result_5 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (h + discr_log_bound_height_bound_monomial_system F - t v) ≤ finrank ℚ F * discr_log_bound_height_bound_monomial_system F := by
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * (h + discr_log_bound_height_bound_monomial_system F - t v) =
        (∑ v : InfinitePlace F, (v.mult : ℝ)) * (h + discr_log_bound_height_bound_monomial_system F) - ∑ v : InfinitePlace F, (v.mult : ℝ) * t v := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, h_nonzero_conductor]
    simp only [ht]
    linarith
  have hw := le_sum_mul_ge_one (fun v : InfinitePlace F => (v.mult : ℝ)) (fun v => h + discr_log_bound_height_bound_monomial_system F - t v)
    (fun v => InfinitePlace.one_le_mult) (fun v => by simp only [ht]; linarith [bound_monotone_exponent v]) w
  have hL := nonneg_discr_log_bound_nonneg F
  simp only [ht] at hw
  linarith

end bounded_height_framework.height_bound_framework
