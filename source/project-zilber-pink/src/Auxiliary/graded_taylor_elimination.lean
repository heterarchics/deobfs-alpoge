module
public import Auxiliary.mv_poly_weight_bounds
public import Auxiliary.mv_poly_variable_split
public import Auxiliary.resultant_valuation_weight_bounds
public import Auxiliary.resultant_weight_bound

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

namespace resultant_weight_bound_2

theorem support_degree_bound_resultant_weight_bound {σ k : Type*} [CommRing k] [DecidableEq σ] (y : σ)
    {P : MvPolynomial σ k} {a : σ →₀ ℕ} (ha : a ∈ P.support) : a y ≤ (coefficient_true_branch y P).natDegree := by
  refine Polynomial.le_natDegree_of_ne_zero fun h => mem_support_iff.mp ha ?_
  have h1 := evalVar_coeff_coeff y P (a y) (a.erase y)
  rw [h] at h1
  simpa [Finsupp.erase_add_single] using h1.symm
theorem graded_endomorphism_taylor_expansion {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ] {rk : σ → ℕ}
    (hrk : Function.Injective rk) {l : ℕ} {y : σ} (hy : rk y = l)
    {τ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k} (hτ : principal_element_conditions rk τ)
    {P : MvPolynomial σ k} (hP : P ∈ supported k {v | rk v < l + 1}) :
    coefficient_true_branch y (τ P) = Polynomial.taylor (τ (X y) - X y)
      ((coefficient_true_branch y P).map (τ : MvPolynomial σ k →+* MvPolynomial σ k)) := by
  have hr : τ (X y) - X y ∈ supported k {v | rk v < l} := hy ▸ hτ y
  have opaque_theorem_in_namespace_Y : y ∉ {v | rk v < l} := by simp [hy]
  rw [supported_eq_adjoin_X] at hP
  induction hP using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, boolean_component_weight, rfl⟩ := hx
    by_cases hvy : v = y
    · subst hvy
      rw [evalVar_X_self, Polynomial.map_X, Polynomial.taylor_X]
      conv_lhs => rw [← add_sub_cancel (X v) (τ (X v))]
      rw [map_add, evalVar_X_self, evalVar_of_unrelated opaque_theorem_in_namespace_Y hr]
    · have v_eval_ratio_eq : rk v < l :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp boolean_component_weight) fun h => hvy (hrk (h.trans hy.symm))
      have h_val_eq_shift : τ (X v) ∈ supported k {u | rk u < l} := by
        have h1 : X v ∈ supported k {u | rk u < l} := X_mem_supported.mpr v_eval_ratio_eq
        have h2 : τ (X v) - X v ∈ supported k {u | rk u < l} :=
          supported_mono (fun u (hu : rk u < rk v) => hu.trans v_eval_ratio_eq) (hτ v)
        simpa only [add_sub_cancel] using add_mem h1 h2
      rw [evalVar_of_unrelated opaque_theorem_in_namespace_Y h_val_eq_shift, evalVar_X_other hvy, Polynomial.map_C, Polynomial.taylor_C]
      rfl
  | algebraMap a => simp [algebraMap_eq, evalVar_C]
  | add x z _ _ hx hz => simp only [map_add, Polynomial.map_add, hx, hz]
  | mul x z _ _ hx hz => simp only [map_mul, Polynomial.map_mul, hx, hz, Polynomial.taylor_mul]
end resultant_weight_bound_2

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

theorem elim (hw : ∀ v, 0 < w v) (hrk : Function.Injective rk) {P Q : MvPolynomial σ k}
    {N s M l : ℕ} (hP : P ≠ 0) (hPQ : IsRelPrime P Q)
    (hPl : P ∈ supported k {v | rk v < l + 1}) (hQl : Q ∈ supported k {v | rk v < l + 1})
    (hPN : mv_polynomial_weight_bounded w N P) (h_sign_map : mv_polynomial_weight_bounded w N Q) (hs : 0 < s) (hM : N ≤ M * s) :
    ∃ (R : MvPolynomial σ k) (N' s' : ℕ), R ≠ 0 ∧ R ∈ supported k {v | rk v < l} ∧ mv_polynomial_weight_bounded w N' R ∧
      0 < s' ∧ N' ≤ 8 * (M + 1) ^ 2 * s' ∧
      ∀ τ, principal_element_conditions rk τ → mv_polynomial_weight_lower_bound w s (τ P) → mv_polynomial_weight_lower_bound w s (τ Q) → mv_polynomial_weight_lower_bound w s' (τ R) := by
  classical
  have hM' : M ≤ 8 * (M + 1) ^ 2 := by nlinarith
  by_cases hl : P ∈ supported k {v | rk v < l}
  · exact ⟨P, N, s, hP, hl, hPN, hs, hM.trans (Nat.mul_le_mul_right s hM'), fun _ _ h _ => h⟩
  obtain ⟨y, hy⟩ : ∃ y, rk y = l := by
    by_contra h
    push_neg at h
    exact hl (supported_mono (fun v (boolean_component_weight : rk v < l + 1) =>
      (lt_of_le_of_ne (Nat.lt_succ_iff.mp boolean_component_weight) (h v) : rk v < l)) hPl)
  have hm : 0 < (resultant_weight_bound_2.coefficient_true_branch y P).natDegree := by
    refine Nat.pos_of_ne_zero fun h0 => hl ?_
    rw [mem_supported] at hPl ⊢
    intro v boolean_component_weight
    obtain ⟨a, ha, hav⟩ := (mem_vars v).1 boolean_component_weight
    refine lt_of_le_of_ne (Nat.lt_succ_iff.mp (hPl boolean_component_weight)) fun v_eval_ratio_eq => ?_
    have h1 := resultant_weight_bound_2.support_degree_bound_resultant_weight_bound y ha
    rw [h0, ← hrk (v_eval_ratio_eq.trans hy.symm)] at h1
    exact Finsupp.mem_support_iff.mp hav (Nat.le_zero.mp h1)
  have hR : Polynomial.resultant (resultant_weight_bound_2.coefficient_true_branch y P) (resultant_weight_bound_2.coefficient_true_branch y Q) ≠ 0 := by
    have e : Polynomial.resultant (resultant_weight_bound_2.coefficient_true_branch y P) (resultant_weight_bound_2.coefficient_true_branch y Q) =
        rename Subtype.val (Polynomial.resultant (resultant_weight_bound_2.teichmuller_lift_one_teichmuller_lift_aggregation (k := k) y P) (resultant_weight_bound_2.teichmuller_lift_one_teichmuller_lift_aggregation y Q)) := by
      simp only [resultant_weight_bound_2.evalVar_natDegree_eq]
      rw [resultant_weight_bound_2.evalVar_decomposition y P, resultant_weight_bound_2.evalVar_decomposition y Q, Polynomial.resultant_map_map]
      rfl
    have hfg : IsRelPrime (resultant_weight_bound_2.teichmuller_lift_one_teichmuller_lift_aggregation (k := k) y P) (resultant_weight_bound_2.teichmuller_lift_one_teichmuller_lift_aggregation y Q) := fun d hdP const_in_ideal => by
      have h1 := map_dvd (resultant_weight_bound_2.teichmuller_lift_one_teichmuller_lift_aggregation (k := k) y).symm hdP
      have h2 := map_dvd (resultant_weight_bound_2.teichmuller_lift_one_teichmuller_lift_aggregation (k := k) y).symm const_in_ideal
      simp only [AlgEquiv.symm_apply_apply] at h1 h2
      simpa using (hPQ h1 h2).map (resultant_weight_bound_2.teichmuller_lift_one_teichmuller_lift_aggregation (k := k) y)
    have hf : resultant_weight_bound_2.teichmuller_lift_one_teichmuller_lift_aggregation (k := k) y P ≠ 0 := fun h => hP ((resultant_weight_bound_2.teichmuller_lift_one_teichmuller_lift_aggregation y).injective (by simp [h]))
    rw [e]
    exact fun h => resultant_weight_bound_2.resultant_ne_zero_relatively_prime hf hfg
      (rename_injective _ Subtype.val_injective (h.trans (map_zero _).symm))
  have h_inner_sum_lt_dim : ((resultant_weight_bound_2.coefficient_true_branch y P).natDegree + (resultant_weight_bound_2.coefficient_true_branch y Q).natDegree) * w y ≤ 2 * N := by
    have h1 := resultant_weight_bound_2.evalVar_natDegree_weight_bound (y := y) hPN
    have h2 := resultant_weight_bound_2.evalVar_natDegree_weight_bound (y := y) h_sign_map
    rw [add_mul]
    linarith
  obtain ⟨hs', hN'⟩ := resultant_weight_bound_2.sum_lower_bound_resultant_weight_bound_3 (by omega) (hw y) hs hM h_inner_sum_lt_dim
  refine ⟨_, _, _, hR, resultant_weight_bound_2.resultant_mem_subring (supported k {v | rk v < l}).toSubring
    (resultant_weight_bound_2.evalVar_coeff_supported_rank hrk hy hPl) (resultant_weight_bound_2.evalVar_coeff_supported_rank hrk hy hQl) _ _,
    resultant_weight_bound_2.resultant_weight_bound (fun i => (resultant_weight_bound_2.evalVar_coeff_weight_bound hPN i).mono (Nat.sub_le _ _))
      (fun i => (resultant_weight_bound_2.evalVar_coeff_weight_bound h_sign_map i).mono (Nat.sub_le _ _)) _ _, hs', hN', ?_⟩
  intro τ hτ aeval_residual_eq h_tau_6
  have e : τ (Polynomial.resultant (resultant_weight_bound_2.coefficient_true_branch y P) (resultant_weight_bound_2.coefficient_true_branch y Q)) = Polynomial.resultant
      (resultant_weight_bound_2.coefficient_true_branch y (τ P)) (resultant_weight_bound_2.coefficient_true_branch y (τ Q)) (resultant_weight_bound_2.coefficient_true_branch y P).natDegree (resultant_weight_bound_2.coefficient_true_branch y Q).natDegree := by
    rw [resultant_weight_bound_2.graded_endomorphism_taylor_expansion hrk hy hτ hPl, resultant_weight_bound_2.graded_endomorphism_taylor_expansion hrk hy hτ hQl,
      resultant_weight_bound_2.taylor_resultant_invariant _ _ _ Polynomial.natDegree_map_le Polynomial.natDegree_map_le,
      Polynomial.resultant_map_map]
    rfl
  rw [e]
  exact resultant_weight_bound_2.resultant_valuation_bound_resultant_weight_bound (fun i => resultant_weight_bound_2.evalVar_coeff_total_degree_bound aeval_residual_eq i) (fun i => resultant_weight_bound_2.evalVar_coeff_total_degree_bound h_tau_6 i) _ _
end valuation_weight_filtration
