module
public import Proofs.qseries_summability
public import Proofs.qexp_modular_ideal

@[expose] public section
namespace valuation_height_bounds_3

open UpperHalfPlane

variable {N : ℕ} {I J K : AddSubgroup ℂ} {f g : ℍ → ℂ}

theorem growth_with_coefficients_in_subgroup.mul (hN : 0 < N) (hIJ : ∀ x ∈ I, ∀ y ∈ J, x * y ∈ K) (hf : growth_with_coefficients_in_subgroup N I f)
    (hg : growth_with_coefficients_in_subgroup N J g) : growth_with_coefficients_in_subgroup N K fun τ => f τ * g τ := by
  obtain ⟨A, β, hβ, hfd, bilinear_form_sub_left⟩ := hf
  obtain ⟨B, γ, hγ, hgd, hgs⟩ := hg
  refine ⟨A + B,
    fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, β kl.1 * γ kl.2,
    fun n => K.sum_mem fun kl _ => hIJ _ (hβ _) _ (hγ _), hfd.mul hgd, fun τ => ?_⟩
  have hsa := qparam_expansion_property.qseries_summable hN ⟨hfd, bilinear_form_sub_left⟩ τ
  have quadratic_form_bound_by_rank := qparam_expansion_property.qseries_summable hN ⟨hgd, hgs⟩ τ
  set q := Function.Periodic.qParam N τ
  have key :
      (fun n => (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, β kl.1 * γ kl.2) * q ^ n) =
        fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
          β kl.1 * q ^ kl.1 * (γ kl.2 * q ^ kl.2) := by
    funext n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl exists_compatible_beta => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at exists_compatible_beta
    rw [← exists_compatible_beta, pow_add]
    ring
  rw [key]
  convert (summable_norm_sum_mul_antidiagonal_of_summable_norm hsa quadratic_form_bound_by_rank).of_norm.hasSum using 1
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsa quadratic_form_bound_by_rank, (bilinear_form_sub_left τ).tsum_eq,
    (hgs τ).tsum_eq, pow_add]
  ring


theorem growth_with_coefficients_in_subgroup.pow (hN : 0 < N) {S : Subring ℂ} (hf : growth_with_coefficients_in_subgroup N S.toAddSubgroup f) (n : ℕ) :
    growth_with_coefficients_in_subgroup N S.toAddSubgroup fun τ => f τ ^ n := by
  induction n with
  | zero => simpa using growth_with_coefficients_in_subgroup.const (N := N) (I := S.toAddSubgroup) (c := 1) S.one_mem
  | succ n ih =>
    simp only [pow_succ]
    exact growth_with_coefficients_in_subgroup.mul hN (fun x hx y hy => S.mul_mem hx hy) ih hf

end valuation_height_bounds_3
