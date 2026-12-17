import Proofs.dual_number_product_coeff

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
namespace vandermonde_main_results
open bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results
namespace nonarchimedean_abs_bounds

theorem max_coeff_sum_le {F ι : Type} [Field F] {w : AbsoluteValue F ℝ} (hw : IsNonarchimedean w)
    (s : Finset ι) (a : ι → F)
    {x : ℝ} (hx : 0 ≤ x) (h : ∀ i ∈ s, w (a i) ≤ x) : w (∑ i ∈ s, a i) ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (hw _ _).trans (sup_le (h b (Finset.mem_insert_self b s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem finite_place_nat_le_one_height_bound_existence {F : Type} [Field F] {w : AbsoluteValue F ℝ}
    (hw : IsNonarchimedean w) (n : ℕ) :
    w n ≤ 1 :=
  hw.apply_natCast_le_one (by simp) (map_one w)

theorem complex_abs_value_bounded_by_factorial_reciprocal (B : ℕ) (hB : 0 < B) : vandermonde_main_results.chain_and_tails_property (NormedField.toAbsoluteValue ℂ) B (1 / B) := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨by positivity, by rw [div_le_one hB0]; exact hB', ?_, ?_⟩
  · intro ι s a x hs hx h
    simp only [NormedField.toAbsoluteValue_apply] at h ⊢
    have h1 : ‖∑ i ∈ s, a i‖ ≤ s.card * x := by
      refine (norm_sum_le _ _).trans ?_
      have := Finset.sum_le_card_nsmul s (fun i => ‖a i‖) x h
      simpa [nsmul_eq_mul] using this
    have h2 : (s.card : ℝ) * x ≤ B * x :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hx
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hB0, mul_comm x]
    exact h1.trans h2
  · intro n hn _
    simp only [NormedField.toAbsoluteValue_apply, Complex.norm_natCast]
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact (div_le_one_of_le₀ hB' hB0.le).trans this

theorem nonarchimedean_factorial_abs_bound (B : ℕ) (F : Type) [Field F] [CharZero F] (w : AbsoluteValue F ℝ)
    (hw : IsNonarchimedean w) : vandermonde_main_results.chain_and_tails_property w B (w B.factorial) := by
  have hle := finite_place_nat_le_one_height_bound_existence hw B.factorial
  refine ⟨w.pos (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero B)), hle, ?_, ?_⟩
  · intro ι s a x _ hx h
    exact (mul_le_of_le_one_left (w.nonneg _) hle).trans (max_coeff_sum_le hw s a hx h)
  · intro n hn hnB
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hn hnB
    rw [hk, Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (w.nonneg _) (finite_place_nat_le_one_height_bound_existence hw k)

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.vandermonde_main_results.nonarchimedean_abs_bounds

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
namespace vandermonde_main_results
open bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results

theorem universal_bounded_av_holds : vandermonde_main_results.nonarchimedean_abs_bounds := fun B hB =>
  ⟨nonarchimedean_abs_bounds.complex_abs_value_bounded_by_factorial_reciprocal B hB, fun F _ _ w hw => nonarchimedean_abs_bounds.nonarchimedean_factorial_abs_bound B F w hw⟩

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.vandermonde_main_results
