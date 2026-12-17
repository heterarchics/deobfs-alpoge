import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.dedekind_zeta_functional_eq
import Proofs.hecke_lseries_bounds
import Proofs.artin_l_function_characters
import Proofs.galois_trace_characters

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma lservice_summable_div_log {f : ℕ → ℂ} {s : ℂ} (hf : LSeriesSummable f s) :
    LSeriesSummable (fun n ↦ f n / (Real.log n : ℂ)) s := by
  have hn : Summable (fun n ↦ ‖LSeries.term f s n‖) := summable_norm_iff.mpr hf
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_norm_bounded (hn.mul_left (Real.log 2)⁻¹) (fun n ↦ ?_)
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> (simp [LSeries.term]; try positivity)
  · have hl : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast h)
    have quadratic_form_real_part_nonnegativity : n ≠ 0 := by omega
    simp only [LSeries.term, quadratic_form_real_part_nonnegativity, ite_false]
    rw [div_right_comm, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ h2 hl) (norm_nonneg _)

theorem dedekind_zeta_factorization (hr : Artin_from_Hecke) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta L s = ∏ ψ ∈ all_characters_finset K L, (choose_artin_l_function hr ψ).LSeries_2 s := by
  have hsum : ∀ ψ ∈ all_characters_finset K L,
      LSeriesSummable (fun n ↦ (choose_artin_l_function hr ψ).ideal_power_sum_complex n / (Real.log n : ℂ)) s :=
    fun ψ _ ↦ lservice_summable_div_log (HeckeCharacter.lservice_summable_for_coeff _ hs)
  rw [spectrum_fiber_properties.dedekind_zeta_log_formula hs,
    Finset.prod_congr rfl (fun ψ _ ↦ HeckeCharacter.log_derivative_Lseries_identity (choose_artin_l_function hr ψ) hs),
    ← Complex.exp_sum, ← LSeries_sum hsum]
  congr 1
  refine LSeries_congr (fun {n} _ ↦ ?_) s
  simp only [Finset.sum_apply]
  rw [← Finset.sum_div, ← trace_as_sum_of_characters hr hab n]

end

end artin_l_function_frobenius
end invariant_function_structure
