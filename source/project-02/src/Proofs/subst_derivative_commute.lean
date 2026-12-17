module

public import Proofs.recursive_height_bound_2
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem.recursive_height_bound_chain
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.algebraic_height_bounds_4 (mv_polynomial_l1_norm_polynomial_l1_norm_height)
open bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain (subst partial_derivative_substitution)

namespace prop_implies_chain_2

theorem subst_aeval_eq {σ υ : Type} (p : σ → ℚ) (x : υ → ℚ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    aeval x (subst p P) = aeval (Sum.elim p x) P := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [map_mul, h]
    rcases k with a | b <;> simp

theorem subst_commutes_with_pderiv_subst_commutes_with_operations {σ υ : Type} [DecidableEq υ] (p : σ → ℚ) (i : υ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (pderiv (Sum.inr i) P) = pderiv i (subst p P) := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, h]
    rcases k with a | b
    · simp
    · by_cases hb : b = i
      · subst hb
        simp
      · have hb' : (Sum.inr b : σ ⊕ υ) ≠ Sum.inr i := fun e => hb (Sum.inr_injective e)
        simp [pderiv_X_of_ne hb', pderiv_X_of_ne hb]

theorem subst_commutes_with_rename {σ υ tau_2 : Type} (p : σ → ℚ) (f : υ → tau_2) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (rename (Sum.map id f) P) = rename f (subst p P) := by
  unfold subst
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P k h =>
    simp only [map_mul, h]
    rcases k with a | b <;> simp

theorem subst_commutes_with_iterated_pderiv_subst_commutes_with_operations {σ υ : Type} [DecidableEq υ] (p : σ → ℚ) (ℓ : List υ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    subst p (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) P) = ℓ.foldr (fun i Q => pderiv i Q) (subst p P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, subst_commutes_with_pderiv_subst_commutes_with_operations, ih]

theorem subst_total_degree_bound {σ υ : Type} (p : σ → ℚ) (P : MvPolynomial (σ ⊕ υ) ℤ) :
    (subst p P).totalDegree ≤ P.totalDegree := by
  unfold subst
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans (le_totalDegree hm))
  refine (totalDegree_pow _ _).trans ?_
  rcases k with a | b
  · simp
  · simp [totalDegree_X]

theorem iterated_pderiv_degree_and_coeff_bound_subst_commutes_with_operations {α κ : Type} (e : α → κ) (ℓ : List α) (P : MvPolynomial κ ℤ) :
    (ℓ.foldr (fun i Q => pderiv (e i) Q) P).totalDegree ≤ P.totalDegree ∧
      mv_polynomial_l1_norm_polynomial_l1_norm_height (ℓ.foldr (fun i Q => pderiv (e i) Q) P) ≤ P.totalDegree ^ ℓ.length * mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  induction ℓ with
  | nil => simp
  | cons i ℓ ih =>
    refine ⟨(polynomial_l1_norm_height.pderiv_total_degree_le_sub_one _ _).trans ih.1, ?_⟩
    calc mv_polynomial_l1_norm_polynomial_l1_norm_height (pderiv (e i) (ℓ.foldr (fun i Q => pderiv (e i) Q) P))
        ≤ (ℓ.foldr (fun i Q => pderiv (e i) Q) P).totalDegree * mv_polynomial_l1_norm_polynomial_l1_norm_height (ℓ.foldr (fun i Q => pderiv (e i) Q) P) :=
          polynomial_l1_norm_height.max_coeff_pderiv_le _ _
      _ ≤ P.totalDegree * (P.totalDegree ^ ℓ.length * mv_polynomial_l1_norm_polynomial_l1_norm_height P) := Nat.mul_le_mul ih.1 ih.2
      _ = P.totalDegree ^ (i :: ℓ).length * mv_polynomial_l1_norm_polynomial_l1_norm_height P := by rw [List.length_cons, pow_succ]; ring

end prop_implies_chain_2

open prop_implies_chain_2 in
theorem derivative_nonvanishing_implies_elimination_step : prop_implies_chain_2 := by
  intro h_k_g_snd σ τ _ _ p U ρ ω H het kernel_nonzero house_zero_eq_zero_house_function_and_theta_polynomials
  have hx' : ∃ x' : U → ℚ, (∀ t : U, (t : τ) ∈ (∅ : Finset τ) → x' t = ω t) ∧ aeval x' (subst p H) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine kernel_nonzero (MvPolynomial.funext fun x => ?_)
    simpa [MvPolynomial.coe_aeval_eq_eval] using hc x (by simp)
  have h_homogeneous_in_set : aeval (fun t : U => ω t) (subst p H) = 0 := by
    rw [subst_aeval_eq]
    exact house_zero_eq_zero_house_function_and_theta_polynomials
  obtain ⟨ℓ, j, -, hlen, h_last_component_21⟩ := h_k_g_snd τ ℚ ℚ U ∅ (fun i => subst p (ρ i)) ω (subst p H) het hx' h_homogeneous_in_set
  have hsize := iterated_pderiv_degree_and_coeff_bound_subst_commutes_with_operations (Sum.inr : U → σ ⊕ U) ℓ H
  have hD : ℓ.length ≤ H.totalDegree := hlen.trans (subst_total_degree_bound p H)
  refine ⟨j, j.2, rename (Sum.map id Subtype.val) (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) H),
    (totalDegree_rename_le _ _).trans hsize.1, ?_, ?_⟩
  · refine (polynomial_l1_norm_height.weight_rename_le _ _).trans (hsize.2.trans (Nat.mul_le_mul_right _ ?_))
    rcases Nat.eq_zero_or_pos H.totalDegree with h0 | hpos
    · have hl : ℓ.length = 0 := by omega
      rw [h0, hl]
    · exact Nat.pow_le_pow_right hpos hD
  · have h_update_col : (fun i => subst p (Function.update ρ (j : τ)
        (rename (Sum.map id Subtype.val) (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) H)) i)) =
        Function.update (fun i => subst p (ρ i)) (j : τ)
          (rename Subtype.val (ℓ.foldr (fun i P => pderiv i P) (subst p H))) := by
      funext i
      rw [Function.apply_update (fun _ => subst p) ρ (j : τ), subst_commutes_with_rename, subst_commutes_with_iterated_pderiv_subst_commutes_with_operations]
    rw [h_update_col]
    exact h_last_component_21

end bounded_height_framework.V.height_bound_roth_theorem.recursive_height_bound_chain
