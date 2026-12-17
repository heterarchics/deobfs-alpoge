import Proofs.lattice_height_reduction
import Proofs.multi_point_approximation
import Proofs.option_equiv_pderiv

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open MvPolynomial NumberField Module Height bounded_height_framework.V.algebraic_independence_bounding option_polynomial_equiv_lemmas
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

private theorem log_height_bound_via_polynomial (h_alg_indep_basis : polynomial_l1_norm_height) {G : ℕ → ℕ} (hG : parametrized_height_bounds.log_height_bounds_2 G) {F σ ν : Type} [Field F]
    [NumberField F] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {R : ν → MvPolynomial (Option σ) ℤ}
    {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F} (htan : trivial_square_zero_spec (rename_option_to_sum R) x v) {b : ℕ} (l : ν) (hR : main_estimates_and_descent b (R l)) :
    logHeight₁ (x (.inr l)) ≤ G b * (finrank ℚ F + ∑ i, logHeight₁ (x (.inl i))) := by
  have hc : x ∘ (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) = fun o => o.elim (x (.inr l)) (x ∘ Sum.inl) := by
    funext o
    rcases o with _ | s <;> rfl
  have h := hG b F σ (x ∘ .inl) (x (.inr l)) _ (degree_bound_transfer_option_polynomial_equiv_lemmas h_alg_indep_basis hR) (by
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    refine htan.2.1 (Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_)
    rw [Matrix.of_apply]
    by_cases hj : l = j
    · subst hj
      rw [show pderiv (Sum.inr l) (rename_option_to_sum R l) =
          rename (fun o : Option σ => o.elim (Sum.inr l) Sum.inl) (pderiv none (R l)) from
          pderiv_rename (option_elim_injective_option_polynomial_equiv_lemmas l) none (R l), aeval_rename, hc]
      exact pderiv_none_vanishing cubic_diophantine_bound_for_helper_fn
    · rw [pderiv_inr_vanishes R hj, map_zero]) (by
    rw [option_eval2_eq_aeval, ← hc, ← aeval_rename]
    exact htan.1 l)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  simp only [diophantine_approximation_height_bounds.ht, Function.comp, ← Finset.sum_div] at h
  rw [div_le_iff₀ hd] at h
  refine h.trans (le_of_eq ?_)
  field_simp

theorem composite_growth_bound_height_bound_roth_theorem (h_alg_indep_basis : polynomial_l1_norm_height) {G E : ℕ → ℕ} (hG : parametrized_height_bounds.log_height_bounds_2 G)
    (hE : number_field_height.auxiliary_height_bound_multivariable E) : height_bound_statement_height_bound_roth_theorem (fun n β _ => E (nested_power_index G n β)) fun n β d L =>
      E (nested_power_index G n β) * (d * (1 + Real.log d) ^ E (nested_power_index G n β) + L) + d := by
  intro n β σ ν _ _ _ _ R hσ hν hR F _ _ x v htan
  have not_indep_x := fun l => log_height_bound_via_polynomial h_alg_indep_basis hG htan l (hR l)
  have hg : nested_power_index G n β = n + 2 ^ β * (1 + 2 ^ β * G (2 ^ β)) := rfl
  have hB : 1 ≤ 2 ^ β := Nat.one_le_two_pow
  have hcast : (2 : ℝ) ^ β = ((2 ^ β : ℕ) : ℝ) := by push_cast; rfl
  beta_reduce
  rw [hcast]
  generalize nested_power_index G n β = g at hg ⊢
  generalize G (2 ^ β) = K at hg not_indep_x
  generalize 2 ^ β = B at hν hR hg hB ⊢
  have hBg : n + B ≤ g := by nlinarith [Nat.zero_le (B * (B * K))]
  refine (hE g σ ν (rename_option_to_sum R) (by rw [Fintype.card_sum]; omega) (fun l => ?_) F x v htan).imp_right
    fun h a b ha hb => (h a b ha hb).trans ?_
  · have h1 : B ≤ 2 ^ 2 ^ g := le_trans (by omega) (Nat.lt_two_pow_self.le.trans (Nat.lt_two_pow_self (n := 2 ^ g)).le)
    exact (h_alg_indep_basis (Option σ) (σ ⊕ ν) _ 0 (R l) 0).2.2.2.2.2.2.2.2.2.1 ((h_alg_indep_basis (Option σ) σ _ _ (R l) 0).1 h1 (hR l)) _
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have left_kernel_of_one_minus_eps : 0 ≤ ∑ i, logHeight₁ (x (.inl i)) := Finset.sum_nonneg fun i _ => zero_le_logHeight₁ _
  have hsum := Finset.sum_le_card_nsmul Finset.univ _ _ fun l _ => not_indep_x l
  have h_sum_bound_2 : finrank ℚ F * algebraic_number_theory_minkowski.height_error_bound (E g) F =
      E g * (finrank ℚ F * (1 + Real.log (finrank ℚ F)) ^ E g + Real.log |(discr F : ℝ)|) := by
    rw [algebraic_number_theory_minkowski.height_error_bound, algebraic_number_theory_minkowski.normalized_log_discriminant_algebraic_number_theory_minkowski]
    field_simp
  rw [Fintype.sum_sum_type, h_sum_bound_2]
  rw [nsmul_eq_mul, Finset.card_univ] at hsum
  generalize ∑ l, logHeight₁ (x (.inr l)) = J' at hsum ⊢
  generalize ∑ i, logHeight₁ (x (.inl i)) = J at hsum left_kernel_of_one_minus_eps ⊢
  generalize (finrank ℚ F : ℝ) = d at hsum hd ⊢
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hν' : (card ν : ℝ) ≤ B := by exact_mod_cast hν
  have hg' : (B : ℝ) * (1 + B * K) ≤ g + 1 := by
    have : B * (1 + B * K) ≤ g + 1 := by omega
    exact_mod_cast this
  have h1 : J + J' ≤ (1 + B * K) * (J + d) := by
    have : (card ν : ℝ) * (K * (d + J)) ≤ B * (K * (d + J)) := by gcongr
    nlinarith
  have h2 : 1 / ((g : ℝ) + 1) * (J + J') ≤ 1 / B * (J + d) := by
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (J + J') * B ≤ (1 + B * K) * (J + d) * B := by gcongr
      _ = (J + d) * (B * (1 + B * K)) := by ring
      _ ≤ _ := by gcongr
  have h3 : 1 / (B : ℝ) * d ≤ d := mul_le_of_le_one_left hd.le ((div_le_one (by positivity)).2 hB')
  linarith [mul_add (1 / (B : ℝ)) J d]

end bounded_height_framework.V.height_bound_roth_theorem
