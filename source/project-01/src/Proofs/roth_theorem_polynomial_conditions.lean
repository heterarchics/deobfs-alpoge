module
public import Proofs.germ_properties
public import Proofs.size_tower_growth_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem
open MvPolynomial
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (choice_admissibility mv_polynomial_coefficient_sum_abs)
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3.l1_norm_and_coefficient_bounds (mv_polynomial_l1_norm_neg mv_polynomial_l1_norm_mul_le mv_polynomial_l1_norm_finset_sum_le mv_polynomial_l1_norm_monomial)
open Fintype (card)

namespace linear_form_polynomial_properties

def multivariate_polynomial_negative_sum_product (s : ℕ) : MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ :=
  -(∑ i, X (some (Sum.inl i)) * X (some (Sum.inr i))) * X none

theorem degree_one_variable {σ : Type} (i : σ) : mv_polynomial_coefficient_sum_abs (X i : MvPolynomial σ ℤ) = 1 := by
  rw [show (X i : MvPolynomial σ ℤ) = monomial (Finsupp.single i 1) 1 from rfl, mv_polynomial_l1_norm_monomial]
  rfl

theorem polynomial_satisfies_condition {N b s : ℕ} (hb : 3 ≤ b) (hs : s ≤ N ^ b) :
    choice_admissibility N b (multivariate_polynomial_negative_sum_product s) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg, totalDegree_X]
    have : (∑ i, (X (some (Sum.inl i)) * X (some (Sum.inr i)) :
        MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ)).totalDegree ≤ 2 := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X]
    omega
  · refine (mv_polynomial_l1_norm_mul_le _ _).trans ?_
    rw [mv_polynomial_l1_norm_neg, degree_one_variable, mul_one]
    refine (mv_polynomial_l1_norm_finset_sum_le _ _).trans ?_
    refine le_trans ?_ hs
    calc ∑ i : Fin s, mv_polynomial_coefficient_sum_abs (X (some (Sum.inl i)) * X (some (Sum.inr i)) :
          MvPolynomial (Option (Fin s ⊕ Fin s)) ℤ)
        ≤ ∑ _i : Fin s, 1 := Finset.sum_le_sum fun i _ =>
          (mv_polynomial_l1_norm_mul_le _ _).trans (by rw [degree_one_variable, degree_one_variable])
      _ = s := by simp

theorem evaluate_polynomial_identity {K : Type} [Field K] {s : ℕ} (x w : Fin s → K) (z : K) :
    aeval (fun o : Option (Fin s ⊕ Fin s) => o.elim z (Sum.elim x w)) (multivariate_polynomial_negative_sum_product s) =
      -(∑ i, x i * w i) * z := by
  simp [multivariate_polynomial_negative_sum_product, map_sum]

theorem inequality_sum_function (a L : ℕ) : L + 2 + threshold_power a 1 + threshold_power (a + 2) 1 ≤ L + threshold_power a 2 := by
  simp only [threshold_power, pow_one]
  nlinarith

end linear_form_polynomial_properties

open linear_form_polynomial_properties in
theorem main_theorem_placeholder_height_bound_roth_theorem : linear_form_polynomial_properties := by
  intro h_approx_monotone h_main_result_9 _ h_adjoin_norm_bound auxiliary_inequality_main_result hInv h_invariant_4 h_auxiliary F _ 𝒢 a X L f v hR hf ratio_le_sum_cross
  obtain ⟨hsa, h_a_le_l, hX, hno⟩ := hR
  have hX1 : 1 ≤ X := by omega
  have house_pow_le_pow_house : a < 2 ^ a := Nat.lt_two_pow_self
  obtain ⟨Q, -, hq_exists, h_log_height_nonneg_2, q_rewrite⟩ := h_invariant_4 X L 𝒢.s 𝒢.K 𝒢.T f 𝒢.basis.1 hX hf.2
  set y : Option (Fin 𝒢.s) → 𝒢.K := fun o => o.elim f 𝒢.T
  have h_valuation_cond_13 : ∀ o, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 1) (y o) := by
    rintro (_ | i)
    · exact h_approx_monotone F 𝒢 X L X (L + 1) f hX1 le_rfl (by omega) hf
    · exact (h_main_result_9 F 𝒢 X (L + 1) hX).2 i
  have hcard : card (Option (Fin 𝒢.s)) ≤ 2 ^ a := by
    rw [Fintype.card_option, Fintype.card_fin]; omega
  have hw : ∀ o, 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 1 + threshold_power a 1) (aeval y (pderiv o Q)) := fun o =>
    h_adjoin_norm_bound F 𝒢 a X (L + 1) _ y _ hsa (by omega) hX hcard h_valuation_cond_13 (hq_exists o)
  have h_val_compat_3 : 𝒢.valuation_compatibility_state_machine_expansion a X (L + 1 + threshold_power a 1) 0 := by
    refine ⟨hsa, by omega, hX, fun H hH hs => hno H hH (monotone_in_Y_bound hX1 le_rfl (size_monotone_inductive_step_arithmetic ?_) hs)⟩
    have := inequality_sum_function a L
    rw [tower_base_zero]; omega
  have hu0 : 𝒢.z.val (aeval y (pderiv none Q)) ≠ 0 :=
    auxiliary_inequality_main_result F 𝒢 a X (L + 1 + threshold_power a 1) _ h_val_compat_3 (hw none) q_rewrite
  have hui : 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 1 + threshold_power a 1 + 1) (aeval y (pderiv none Q))⁻¹ :=
    hInv F 𝒢 X (L + 1 + threshold_power a 1) _ hX1 (hw none) fun _ => hu0
  have hvf : v f = -(∑ i, v (𝒢.T i) * aeval y (pderiv (some i) Q)) *
      (aeval y (pderiv none Q))⁻¹ := by
    rw [← h_auxiliary 𝒢.K (Fin 𝒢.s) 𝒢.T f Q v h_log_height_nonneg_2, mul_assoc, mul_inv_cancel₀ q_rewrite, mul_one]
  have h_valuation_cond_8 : ∀ o : Option (Fin 𝒢.s ⊕ Fin 𝒢.s), 𝒢.is_regular_at_valuation_homogeneous_polynomials_3 X (L + 2 + threshold_power a 1)
      (o.elim (aeval y (pderiv none Q))⁻¹
        (Sum.elim (fun i => v (𝒢.T i)) fun i => aeval y (pderiv (some i) Q))) := by
    rintro (_ | i | i)
    · exact h_approx_monotone F 𝒢 X _ X _ _ hX1 le_rfl (by omega) hui
    · exact h_approx_monotone F 𝒢 X L X _ _ hX1 le_rfl (by omega) (ratio_le_sum_cross i)
    · exact h_approx_monotone F 𝒢 X _ X _ _ hX1 le_rfl (by omega) (hw (some i))
  have h_antidiag_card_bound : card (Option (Fin 𝒢.s ⊕ Fin 𝒢.s)) ≤ 2 ^ (a + 2) := by
    rw [Fintype.card_option, Fintype.card_sum, Fintype.card_fin, pow_succ, pow_succ]; omega
  have hsize : 3 ≤ size (L + 2 + threshold_power a 1) :=
    (show 3 ≤ size 1 by decide).trans (size_monotone_inductive_step_arithmetic (by omega))
  have poly_sum_expr : 𝒢.s ≤ X ^ size (L + 2 + threshold_power a 1) :=
    ((L_le_size_L _).trans (Nat.lt_pow_self (by omega : 1 < X)).le).trans' (by omega)
  have key := h_adjoin_norm_bound F 𝒢 (a + 2) X (L + 2 + threshold_power a 1) _ _ (multivariate_polynomial_negative_sum_product 𝒢.s) (by omega)
    (by omega) hX h_antidiag_card_bound h_valuation_cond_8 (polynomial_satisfies_condition hsize poly_sum_expr)
  rw [evaluate_polynomial_identity, ← hvf] at key
  exact h_approx_monotone F 𝒢 X _ X _ _ hX1 le_rfl (inequality_sum_function a L) key

end bounded_height_framework_2.V.height_bound_roth_theorem
