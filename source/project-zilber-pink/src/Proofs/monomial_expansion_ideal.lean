import Mathlib

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.Z.analytic_root_selection
open MvPolynomial Finset
open scoped Classical
variable {σ : Type} {N : ℕ}

section
variable [Fintype σ]
variable (N) in
def to_mvpolynomial : ((σ → Fin (N + 1)) → ℂ) →ₗ[ℂ] MvPolynomial σ ℂ := Fintype.linearCombination ℂ fun m => ∏ j, X j ^ (m j).1
theorem monomial_expansion_formula_bounded_degree_poly_eval (c : (σ → Fin (N + 1)) → ℂ) : to_mvpolynomial N c = ∑ m, C (c m) * ∏ j, X j ^ (m j).1 := by
  simp only [to_mvpolynomial, Fintype.linearCombination_apply, smul_eq_C_mul]
theorem total_degree_bounded_polynomial_in_image {P : MvPolynomial σ ℂ} (h : P.totalDegree ≤ N) : ∃ c, to_mvpolynomial N c = P := by
  rw [← LinearMap.mem_range, P.as_sum]
  refine sum_mem fun m k => ⟨Pi.single (fun j => ⟨m j, Nat.lt_succ_of_le
    (((monomial_le_degreeOf j k).trans (degreeOf_le_totalDegree P j)).trans h)⟩) (P.coeff m), ?_⟩
  rw [to_mvpolynomial, Fintype.linearCombination_apply_single, monomial_eq, smul_eq_C_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
theorem def_dense_subspace_set (s : Set (MvPolynomial σ ℂ)) (h : ∀ f ∈ s, f.totalDegree ≤ N) : ∃ n ≤ (N + 1) ^ Fintype.card σ,
    ∃ f : Fin n → MvPolynomial σ ℂ, (∀ i, f i ∈ s) ∧ Ideal.span s ≤ Ideal.span (Set.range f) := by
  have l : Submodule.span ℂ s ≤ LinearMap.range (to_mvpolynomial N) := Submodule.span_le.2 fun f m => total_degree_bounded_polynomial_in_image (h f m)
  have := Submodule.finiteDimensional_of_le l
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ s
  exact ⟨_, ((Submodule.finrank_mono l).trans (LinearMap.finrank_range_le _)).trans_eq (by simp), f, f1,
    Ideal.span_le.2 fun g m => Submodule.span_subset_span ℂ _ _ (f2.ge (Submodule.subset_span m))⟩
end

theorem option_eval_split (x : Option σ → ℂ) (f : MvPolynomial (Option σ) ℂ) :
    aeval x f = (optionEquivLeft ℂ σ f).eval₂ (eval fun j => x (some j)) (x none) := by
  rw [Polynomial.eval₂_eq_eval_map, ← optionEquivLeft_elim_eval, ← aeval_eq_eval]
  exact congrArg (aeval · f) (funext fun o => by cases o <;> rfl)
variable {T : Set (Option σ → ℂ)}
theorem monic_polynomial_vanishing_ideal_element {Q : Polynomial (MvPolynomial σ ℂ)} (m : Q.Monic)
    (h : ∀ x ∈ T, ∃ ω, x none * ω = 1 ∧ Q.eval₂ (eval fun j => x (some j)) ω = 0) : ∃ B, 1 - X none * B ∈ vanishingIdeal ℂ T := by
  refine ⟨-(optionEquivLeft ℂ σ).symm Q.reverse.divX, fun x k => ?_⟩
  obtain ⟨ω, a, b⟩ := h x k
  let _ : Invertible ω := ⟨x none, a, (mul_comm _ _).trans a⟩
  have := (Polynomial.eval₂_reverse_eq_zero_iff _ ω Q).2 b
  rw [← Polynomial.X_mul_divX_add Q.reverse, Polynomial.coeff_zero_reverse, m.leadingCoeff, map_one] at this
  rw [option_eval_split, map_sub, map_mul, map_neg, AlgEquiv.apply_symm_apply, optionEquivLeft_X_none, map_one, mul_neg, sub_neg_eq_add, add_comm]
  exact this
theorem monic_poly_vanishing_on_variety {B : MvPolynomial (Option σ) ℂ} (d : B.totalDegree ≤ N) (h : 1 - X none * B ∈ vanishingIdeal ℂ T) :
    ∃ Q : Polynomial (MvPolynomial σ ℂ), Q.Monic ∧ Q.natDegree ≤ N + 2 ∧ (∀ i, (Q.coeff i).totalDegree ≤ N) ∧
      ∀ (u : σ → ℂ) (ω : ℂ), (ω ≠ 0 → (fun o : Option σ => o.elim ω⁻¹ u) ∈ T) → Q.eval₂ (eval u) ω = 0 := by
  have n : (optionEquivLeft ℂ σ B).natDegree ≤ N := (natDegree_optionEquivLeft ℂ B).trans_le ((degreeOf_le_totalDegree B _).trans d)
  have c := fun i => (totalDegree_coeff_optionEquivLeft_le ℂ σ B i).trans d
  have e : ∀ x ∈ T, 1 = x none * (optionEquivLeft ℂ σ B).eval₂ (eval fun j => x (some j)) (x none) := fun x k => by
    have := mem_vanishingIdeal_iff.1 h x k
    rwa [map_sub, map_mul, map_one, aeval_X, option_eval_split, sub_eq_zero] at this
  generalize optionEquivLeft ℂ σ B = P at n c e
  have r : (P.reflect N).natDegree ≤ N := Polynomial.natDegree_reflect_le.trans (max_le le_rfl n)
  have r' : (P.reflect N).degree < (N + 1 : ℕ) := (Polynomial.degree_le_of_natDegree_le r).trans_lt (by exact_mod_cast N.lt_succ_self)
  refine ⟨_, Polynomial.monic_X.mul (Polynomial.monic_X_pow_sub r'), ?_, fun i => ?_, fun u ω k => ?_⟩
  · compute_degree!; omega
  · rcases i with _ | i
    · simp
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_sub, Polynomial.coeff_reflect, Polynomial.coeff_X_pow]
    exact (totalDegree_sub _ _).trans (max_le (by split_ifs <;> simp) (c _))
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_X, mul_eq_zero, or_iff_not_imp_left]
    intro z
    have := e _ (k z)
    simp only [Option.elim_none, Option.elim_some] at this
    let _ := invertibleOfNonzero (inv_ne_zero z)
    rw [← Polynomial.eval₂_reflect_mul_pow _ ω⁻¹ N _ n, invOf_eq_inv, inv_inv, inv_pow] at this
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, sub_eq_zero, ← mul_one (ω ^ (N + 1)), pow_succ]
    refine (congrArg _ this).trans ?_
    field_simp

end fast_growing_bounds_algebraic.Z.analytic_root_selection
