module
public import Proofs.rigid_pair_iteration

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open MvPolynomial rigid_pair

def quadratic_form_pair_valuation_height_bounds_5 : rigid_pair ℚ 2 where
  form := ![X 0 ^ 2 + X 1 ^ 2, X 1 ^ 2]
  homogeneous := by
    intro e
    fin_cases e
    · exact (isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)
    · exact isHomogeneous_X_pow 1 2
  coeff_norm_nullstellensatz := by
    intro x h
    have h0 := h 0
    have h1 := h 1
    simp at h0 h1
    funext e
    fin_cases e
    · simpa [h1] using h0
    · simpa using h1

variable {F : Type} [Field F] {d : ℕ} (f : rigid_pair F d)

theorem aeval_iterate_eq (i : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    (fun e => aeval x (f.iterated_polynomial_substitution_resultant_iteration i e)) = f.aeval_at_point^[i] x := by
  induction i with
  | zero => funext e; simp [iterated_polynomial_substitution_resultant_iteration]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext e
    simp only [iterated_polynomial_substitution_resultant_iteration, aeval_at_point, aeval_bind₁]

theorem iterate_nonzero_valuation_height_bounds_5 (i : ℕ) {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) :
    f.aeval_at_point^[i] x ≠ 0 := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact fun h => ih (f.coeff_norm_nullstellensatz _ fun e => congrFun h e)

theorem iterate_homogeneous_degree_valuation_height_bounds_5 (i : ℕ) (e : Fin 2) : (f.iterated_polynomial_substitution_resultant_iteration i e).IsHomogeneous (d ^ i) := by
  induction i generalizing e with
  | zero => simpa [iterated_polynomial_substitution_resultant_iteration] using isHomogeneous_X F e
  | succ i ih =>
    have := (f.homogeneous e).aeval (f.iterated_polynomial_substitution_resultant_iteration i) ih
    simpa [iterated_polynomial_substitution_resultant_iteration, pow_succ, aeval_eq_bind₁] using this

theorem aeval_dehomogenize {A : Type*} [CommRing A] [Algebra F A] (G : MvPolynomial (Fin 2) F) (a : A) :
    Polynomial.aeval a (specialized_aeval G) = aeval ![a, 1] G := by
  have h : (fun e => Polynomial.aeval a ((![Polynomial.X, 1] : Fin 2 → Polynomial F) e)) =
      ![a, 1] := by
    ext e; fin_cases e <;> simp
  rw [specialized_aeval, ← AlgHom.comp_apply, comp_aeval, h]

theorem dehomogenize_eval_eq_eval (G : MvPolynomial (Fin 2) F) (a : F) : (specialized_aeval G).eval a = eval ![a, 1] G := by
  rw [← Polynomial.coe_aeval_eq_eval, aeval_dehomogenize]
  rfl

theorem eval_homogeneous_smul_matrix_quadratic_forms {K : Type*} [CommRing K] {G : MvPolynomial (Fin 2) K} {m : ℕ}
    (hG : G.IsHomogeneous m) (c : K) (x : Fin 2 → K) : eval (c • x) G = c ^ m * eval x G := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s 0 + s 1 = m := by
    have := hG (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  simp only [Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow, ← hs', pow_add]
  ring

namespace rigid_pair

theorem apply_nonzero_on_nonzero {x : Fin 2 → F} (hx : x ≠ 0) : f.apply x ≠ 0 := by
  intro h
  have h0 := f.coeff_norm_nullstellensatz (algebraMap F (AlgebraicClosure F) ∘ x) fun e => by
    rw [MvPolynomial.aeval_algebraMap_apply]
    simpa [apply] using congrArg (algebraMap F (AlgebraicClosure F)) (congrFun h e)
  exact hx (funext fun e => (algebraMap F (AlgebraicClosure F)).injective (by
    simpa using congrFun h0 e))

theorem iterate_apply_nonzero {x : Fin 2 → F} (hx : x ≠ 0) (k : ℕ) : f.apply^[k] x ≠ 0 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact f.apply_nonzero_on_nonzero ih

theorem iterate_apply_scaling (c : F) (x : Fin 2 → F) (k : ℕ) :
    f.apply^[k] (c • x) = c ^ d ^ k • f.apply^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext e
    simp only [apply, Pi.smul_apply, smul_eq_mul, eval_homogeneous_smul_matrix_quadratic_forms (f.homogeneous e),
      pow_succ, pow_mul]

end rigid_pair

theorem coprime_dehomogenized_factors (β : F) (i : ℕ) :
    IsCoprime (specialized_aeval (f.difference_polynomial_resultant_iteration β i)) (specialized_aeval (f.iterated_polynomial_substitution_resultant_iteration i 1)) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed
    (K := AlgebraicClosure F) _ _ _).2 ?_
  intro a
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  rw [aeval_dehomogenize] at h0 h1
  have kernel_nonzero : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  apply iterate_nonzero_valuation_height_bounds_5 f i kernel_nonzero
  rw [← aeval_iterate_eq]
  funext e
  fin_cases e
  · simpa [difference_polynomial_resultant_iteration, h1] using h0
  · simpa using h1

end valuation_height_bounds_4
