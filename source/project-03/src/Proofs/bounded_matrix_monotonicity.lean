module
public import Proofs.recursive_height_bound_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem.recursive_height_bound_chain
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (choice_admissibility mv_polynomial_coefficient_sum_abs)
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst partial_derivative_substitution)
open Fintype (card)

namespace main_log_height_bound

theorem size_monotone_inductive_step_arithmetic {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem size_positive_height_bound_roth_theorem (L : ℕ) : 0 < size L := Nat.pow_pos (by norm_num)

theorem property_monotone_in_b {σ : Type} {X Y L L' : ℕ} {P : MvPolynomial σ ℤ} (hP : choice_admissibility X (size L) P) (hXY : X ≤ Y)
    (hY : 1 ≤ Y) (hL : L ≤ L') : choice_admissibility Y (size L') P :=
  ⟨hP.1.trans (size_monotone_inductive_step_arithmetic hL),
    hP.2.trans ((Nat.pow_le_pow_left hXY _).trans (Nat.pow_le_pow_right hY (size_monotone_inductive_step_arithmetic hL)))⟩

theorem pow_self_monotone {d n : ℕ} (h : d ≤ n) (hn : 1 ≤ n) : d ^ d ≤ n ^ n :=
  (Nat.pow_le_pow_left h d).trans (Nat.pow_le_pow_right hn h)

end main_log_height_bound

open main_log_height_bound in
theorem threshold_divisor : main_log_height_bound := by
  intro h_weight_le_submodule h_zero_locus_line intro_vars s τ _ _ a X L ℓ m J p ω U hsa h_hypothesis_5 h_extra_param_2 hm hX h_aeval_eq_zero hns
  simp only [nonvanishing_condition_recursive_height_bound_chain, not_forall, not_not, exists_prop] at hns
  obtain ⟨H, h_alg_indep_apply, hns_result, hns_third_component⟩ := hns
  by_cases hsub : subst p H = 0
  · obtain ⟨H', height_pos_x, total_coeff_degree, hcoeff, h_coeff_prop⟩ := h_weight_le_submodule (Fin s) U p H h_alg_indep_apply hsub
    refine Or.inl fun hno => hno H' height_pos_x ⟨total_coeff_degree.trans hns_result.1, fun b => ?_⟩ h_coeff_prop
    obtain ⟨e, he⟩ := hcoeff b
    rw [he]
    exact hns_result.2 e
  · obtain ⟨ρ, hρ, het⟩ := h_aeval_eq_zero
    obtain ⟨j, hj, H'', total_coeff_degree, hnorm, h_lifted_bound⟩ := h_zero_locus_line (Fin s) τ p U ρ ω H het hsub hns_third_component
    refine Or.inr ⟨j, hj, Function.update ρ j H'', fun i => ?_, h_lifted_bound⟩
    have hXY : X ≤ max X ⌈Real.exp (J / m)⌉₊ := le_max_left _ _
    have hY : 1 ≤ max X ⌈Real.exp (J / m)⌉₊ := by omega
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      have hcard : card (Fin s ⊕ U) ≤ a := by
        rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
        have := Finset.card_le_univ U
        omega
      have hbound := intro_vars (Fin s ⊕ U) a ℓ m X J H hcard h_hypothesis_5 hm hX hns_result
      refine ⟨total_coeff_degree.trans (hns_result.1.trans (size_monotone_inductive_step_arithmetic (by omega))), hnorm.trans (le_trans ?_ hbound)⟩
      exact Nat.mul_le_mul_right _ (pow_self_monotone hns_result.1 (size_positive_height_bound_roth_theorem ℓ))
    · rw [Function.update_of_ne hij]
      exact property_monotone_in_b (hρ i) hXY hY h_extra_param_2

end bounded_height_framework.V.height_bound_roth_theorem.recursive_height_bound_chain
