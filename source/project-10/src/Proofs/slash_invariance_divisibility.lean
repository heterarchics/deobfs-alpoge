module
public import Proofs.conjugate_gamma_divisibility
public import Proofs.slash_action_factorization
public import Proofs.cusp_form_v_operator
public import Proofs.cusp_form_coefficient_vanishing

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem main_result_slash_invariance_implies_p2_divisibility : slash_invariance_implies_p2_divisibility := by
  intro h_symplectic_invariance h_applied_lemma M p f a hp hf imaginary_part_inequality hap
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨N, rfl⟩ : p ∣ M := h_applied_lemma M p f a 0 hp hf imaginary_part_inequality (by simpa using hap)
  by_cases h_prime_contains : p ∣ N
  · obtain ⟨K, rfl⟩ := h_prime_contains
    exact ⟨K, by ring⟩
  exfalso
  obtain ⟨y, x, hxy⟩ : IsCoprime (p : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr h_prime_contains)
  let β : SL(2, ℤ) := ⟨!![1, x; -(N : ℤ), p * y], by simp [Matrix.det_fin_two]; linarith⟩
  have beta_ne_zero : β 0 0 = 1 := rfl
  have one_le_exp_beta : β 1 0 = -N := rfl
  have h_integral_point : (p : ℤ) ∣ β 1 1 := ⟨y, rfl⟩
  have h_mem_norm : (N : ℤ) ∣ β 1 0 := ⟨-1, by rw [one_le_exp_beta]; ring⟩
  set h : ℍ → ℂ := ⇑f ∣[(2 : ℤ)] diag_matrix_gl2 p with hh
  set g : ℍ → ℂ := h ∣[(2 : ℤ)] β⁻¹ with hg
  have valuation_subring_cond : ∀ γ ∈ Gamma0 (p * N), (⇑f : ℍ → ℂ) ∣[(2 : ℤ)] γ = ⇑f := fun γ hγ =>
    SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  have h_destruct_2 : ∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g := by
    intro γ hγ
    obtain ⟨h1, h2⟩ := conjugate_gamma0_divisibility β h_mem_norm h_integral_point hγ
    have e : g ∣[(2 : ℤ)] γ = (h ∣[(2 : ℤ)] (β⁻¹ * γ * β)) ∣[(2 : ℤ)] β⁻¹ := by
      simp only [hg, ← SlashAction.slash_mul]
      group
    rw [e, hh, slash_action_factorization _ valuation_subring_cond h1 h2]
  have hsum : ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j) = 0 := by
    simp only [hg, ← SlashAction.slash_mul, inv_mul_cancel_left]
    exact cusp_form_v_operator_sum_zero hp f a hf hap
  have h_main_result := h_symplectic_invariance N p g β hp beta_ne_zero one_le_exp_beta h_integral_point h_destruct_2
  simp only [hsum, add_zero] at h_main_result
  have deriv_adjoin : g ∣[(2 : ℤ)] β = h := by
    rw [hg, ← SlashAction.slash_mul, inv_mul_cancel, SlashAction.slash_one]
  have h_beta_in_f : β ∈ Gamma0 N := by
    rw [Gamma0_mem, one_le_exp_beta]
    simp
  have h_primes_iff : ModularGroup.T ∈ Gamma0 N := by
    rw [Gamma0_mem]
    simp [ModularGroup.T]
  have hT : h ∣[(2 : ℤ)] ModularGroup.T = h := by
    calc h ∣[(2 : ℤ)] ModularGroup.T = g ∣[(2 : ℤ)] (β * ModularGroup.T) := by
          rw [← deriv_adjoin, SlashAction.slash_mul]
      _ = g := h_main_result _ (Subgroup.mul_mem _ h_beta_in_f h_primes_iff)
      _ = h := by rw [← deriv_adjoin, h_main_result _ h_beta_in_f]
  exact imaginary_part_inequality (cusp_form_coefficient_vanishing hp f a hf hT)

end valuation_height_bounds_4
