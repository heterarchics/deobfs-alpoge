import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.dedekind_zeta_functional_eq
import Proofs.dedekind_zeta_coefficients
import Proofs.dirichlet_series_summability
import Proofs.dedekind_zeta_ideal_counts
import Proofs.dirichlet_ideal_power_sum
import Proofs.dirichlet_log_derivative

namespace invariant_function_structure

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace HeckeCharacter

variable {K : Type*} [Field K] [NumberField K]

private theorem lservice_term_bound_by_vonMangoldt (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (n : ℕ) :
    ‖LSeries.term f s n‖ ≤ d * ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ := by
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
  split_ifs with hn
  · simp
  · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, mul_div_assoc']
    exact div_le_div_of_nonneg_right (hf n) (by positivity)

private theorem lservice_summable_by_vonMangoldt (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n ↦ ‖LSeries.term f s n‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (lservice_term_bound_by_vonMangoldt d f hf s)
    ((ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm.mul_left d)

private theorem lservice_norm_bound_by_vonMangoldt_sum (d : ℝ) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ d * ArithmeticFunction.vonMangoldt n) (s : ℂ) (hs : 1 < s.re) :
    ‖LSeries f s‖ ≤ d * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  have h1 := lservice_summable_by_vonMangoldt d f hf s hs
  have h2 := (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
  calc ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f s n‖ := by
        unfold LSeries; exact norm_tsum_le_tsum_norm h1
    _ ≤ ∑' n, d * ‖LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) s n‖ :=
        Summable.tsum_le_tsum (lservice_term_bound_by_vonMangoldt d f hf s) h1 (h2.mul_left d)
    _ = d * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
        rw [tsum_mul_left]
        congr 1
        refine tsum_congr fun n ↦ ?_
        rw [LSeries.norm_term_eq]
        split_ifs with hn
        · simp [hn]
        · rw [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

private theorem coeff_norm_bound_by_finrank (c : HeckeCharacter K) (n : ℕ) :
    ‖c.ideal_power_sum_complex n‖ ≤ Module.finrank ℚ K * ArithmeticFunction.vonMangoldt n :=
  (c.coeff_norm_le_hecke_character_lseries n).trans (spectrum_fiber_properties.le_finrank_vonMangoldt n)

theorem lservice_summable_for_coeff (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable c.ideal_power_sum_complex s := by
  unfold LSeriesSummable
  exact Summable.of_norm
    (lservice_summable_by_vonMangoldt _ _ (coeff_norm_bound_by_finrank c) s hs)

theorem log_derivative_Lseries_identity (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    c.LSeries_2 s = exp (LSeries (fun n ↦ c.ideal_power_sum_complex n / (Real.log n : ℂ)) s) := by
  exact (spectrum_fiber_properties.dirichlet_series_log_derivative_identity c.coeff_one_eq_one (fun s hs ↦ c.dirichlet_series_summable hs)
    (fun s hs ↦ c.lservice_summable_for_coeff hs) c.dirichlet_convolution_log hs).1

theorem dirichlet_series_nonzero (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) : c.LSeries_2 s ≠ 0 := by
  rw [log_derivative_Lseries_identity c hs]
  exact Complex.exp_ne_zero _

theorem log_deriv_hecke_Lseries (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    -deriv c.LSeries_2 s / c.LSeries_2 s = LSeries c.ideal_power_sum_complex s := by
  exact (spectrum_fiber_properties.dirichlet_series_log_derivative_identity c.coeff_one_eq_one (fun s hs ↦ c.dirichlet_series_summable hs)
    (fun s hs ↦ c.lservice_summable_for_coeff hs) c.dirichlet_convolution_log hs).2

theorem hecke_Lseries_differentiable (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ c.LSeries_2 s := by
  have h : LSeries.abscissaOfAbsConv c.coeff < (s.re : EReal) :=
    lt_of_le_of_lt c.dirichlet_series_abscissa_le_one (by exact_mod_cast hs)
  exact (LSeries_hasDerivAt h).differentiableAt

theorem hecke_Lseries_bound (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries c.ideal_power_sum_complex s‖ ≤
      Module.finrank ℚ K * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  exact lservice_norm_bound_by_vonMangoldt_sum _ _ (coeff_norm_bound_by_finrank c) s hs

end HeckeCharacter

namespace spectrum_fiber_properties

variable {K : Type*} [Field K] [NumberField K]

private theorem dedekind_zeta_eq_hecke_L (K : Type*) [Field K] [NumberField K] :
    dedekindZeta K = (HeckeCharacter.stab_one K).LSeries_2 :=
  funext fun s ↦ (HeckeCharacter.dirichlet_series_eq_dedekind_zeta s).symm

private theorem dedekind_coeff_eq_hecke_coeff (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    (ideal_power_sum_real K n : ℂ) = (HeckeCharacter.stab_one K).ideal_power_sum_complex n :=
  (HeckeCharacter.coeff_equals n).symm

private theorem dedekind_coeff_fun_eq_hecke_coeff_fun (K : Type*) [Field K] [NumberField K] :
    (fun n ↦ (ideal_power_sum_real K n : ℂ)) = (HeckeCharacter.stab_one K).ideal_power_sum_complex :=
  funext (dedekind_coeff_eq_hecke_coeff K)

theorem dedekind_coeff_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (ideal_power_sum_real K n : ℂ)) s := by
  rw [dedekind_coeff_fun_eq_hecke_coeff_fun K]
  exact (HeckeCharacter.stab_one K).lservice_summable_for_coeff hs

theorem dedekind_zeta_log_formula {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = exp (LSeries (fun n ↦ (ideal_power_sum_real K n : ℂ) / (Real.log n : ℂ)) s) := by
  simp only [dedekind_coeff_eq_hecke_coeff K, dedekind_zeta_eq_hecke_L K]
  exact (HeckeCharacter.stab_one K).log_derivative_Lseries_identity hs

theorem dedekind_zeta_nonzero {s : ℂ} (hs : 1 < s.re) : dedekindZeta K s ≠ 0 := by
  rw [dedekind_zeta_eq_hecke_L K]
  exact (HeckeCharacter.stab_one K).dirichlet_series_nonzero hs

theorem dedekind_zeta_log_deriv {s : ℂ} (hs : 1 < s.re) :
    -deriv (dedekindZeta K) s / dedekindZeta K s = LSeries (fun n ↦ (ideal_power_sum_real K n : ℂ)) s := by
  rw [dedekind_zeta_eq_hecke_L K, dedekind_coeff_fun_eq_hecke_coeff_fun K]
  exact (HeckeCharacter.stab_one K).log_deriv_hecke_Lseries hs

theorem dedekind_zeta_differentiable_dedekind_zeta_ideal_counts_3 {s : ℂ} (hs : 1 < s.re) :
    DifferentiableAt ℂ (dedekindZeta K) s := by
  rw [dedekind_zeta_eq_hecke_L K]
  exact (HeckeCharacter.stab_one K).hecke_Lseries_differentiable hs

theorem dedekind_zeta_coeff_bound {s : ℂ} (hs : 1 < s.re) :
    ‖LSeries (fun n ↦ (ideal_power_sum_real K n : ℂ)) s‖ ≤
      Module.finrank ℚ K * ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s.re := by
  rw [dedekind_coeff_fun_eq_hecke_coeff_fun K]
  exact (HeckeCharacter.stab_one K).hecke_Lseries_bound hs

end spectrum_fiber_properties

end invariant_function_structure
