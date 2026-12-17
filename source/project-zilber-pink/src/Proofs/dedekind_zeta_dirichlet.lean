import Mathlib
import Proofs.dedekind_zeta_definitions
import Proofs.dirichlet_von_mangoldt_identity
import Proofs.zeta_euler_product
import Proofs.dirichlet_lseries_summability
import Proofs.hecke_lseries_bounds

namespace invariant_function_structure

namespace extended_scheme_height_properties

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem dedekind_zeta_dirichlet_product {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s * partial_euler_product N K s = ∏ χ : DirichletCharacter ℂ N, χ.LFunction s := by
  have hN : N ≠ 0 := NeZero.ne N
  have hs0 : 0 < s.re := by linarith
  have hsum : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)),
      LSeriesSummable
        (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s :=
    fun χ _ ↦ dirichlet_lseries_summability χ hs
  have h_sum_elim_eq : (fun n : ℕ ↦ (spectrum_fiber_properties.ideal_power_sum_real K n : ℂ) / (Real.log n : ℂ)) =
      (∑ χ : DirichletCharacter ℂ N,
        fun n : ℕ ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) +
      fun n : ℕ ↦ (truncated_log_prime_counting_function N K n : ℂ) / (Real.log n : ℂ) := by
    funext n
    rw [Pi.add_apply, Finset.sum_apply, dirichlet_von_mangoldt_identity (N := N) n, add_div,
      Finset.sum_div]
  have hL : LSeries (fun n : ℕ ↦ (spectrum_fiber_properties.ideal_power_sum_real K n : ℂ) / (Real.log n : ℂ)) s =
      ∑ χ : DirichletCharacter ℂ N,
        LSeries (fun n ↦ χ n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s +
      LSeries (fun n : ℕ ↦ (truncated_log_prime_counting_function N K n : ℂ) / (Real.log n : ℂ)) s := by
    rw [h_sum_elim_eq, LSeries_add (LSeriesSummable.sum hsum) (von_mangoldt_ls_series_summable hN hs0),
      LSeries_sum hsum]
  rw [spectrum_fiber_properties.dedekind_zeta_log_formula hs, zeta_exponential_series_identity hN hs0, hL, ← Complex.exp_add,
    add_neg_cancel_right, Complex.exp_sum]
  exact Finset.prod_congr rfl fun χ _ ↦ (dirichlet_lfunction_log_derivative χ hs).symm

end extended_scheme_height_properties

end invariant_function_structure
