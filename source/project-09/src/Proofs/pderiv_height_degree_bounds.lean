import Proofs.schanuel_height_framework
import Proofs.polynomial_l1_norm_bounds

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.degree_bounds_and_partial_derivatives

open MvPolynomial V.extended_scheme_height_properties V.algebraic_independence_bounding implication_to_2

section Bounds

variable (hB : polynomial_l1_norm_height)
include hB

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  (hB σ σ g g' P P).1 h hP

theorem rename_preserved {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (f : σ → τ) :
    main_estimates_and_descent g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hB σ τ g g P P
  exact h hP f

theorem pderiv_doubles_bound {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (i : σ) :
    main_estimates_and_descent (2 * g) (pderiv i P) := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hB σ σ g g P P
  exact h hP i

theorem option_equiv_preserves_height {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : main_estimates_and_descent g R) :
    bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hB σ σ g g 0 0
  exact h R hR

theorem iterated_pderiv_height_bound_degree_bounds_and_partial_derivatives {σ : Type} (i : σ) (k : ℕ) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent (2 ^ k * g) ((pderiv i)^[k] P) := by
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_comm (2 ^ k) 2, mul_assoc]
    exact pderiv_doubles_bound hB ih i

end Bounds

theorem aeval_option_equiv_decomposition {n : ℕ} (a : ℂ) (t : Fin n → ℂ) (G : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o => o.elim a t) G = ((optionEquivLeft ℤ (Fin n) G).map (aeval t).toRingHom).eval a := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem pderiv_none_eq_polynomial_derivative_degree_bounds_and_partial_derivatives {n : ℕ} (G : MvPolynomial (Option (Fin n)) ℤ) :
    optionEquivLeft ℤ (Fin n) (pderiv none G) = Polynomial.derivative (optionEquivLeft ℤ (Fin n) G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i <;> simp [hp, Derivation.leibniz, pderiv_X, Polynomial.derivative_mul, optionEquivLeft_X_none,
      optionEquivLeft_X_some, mul_comm]

theorem iterated_pderiv_none_eq_iterated_derivative {n : ℕ} (k : ℕ) (G : MvPolynomial (Option (Fin n)) ℤ) :
    optionEquivLeft ℤ (Fin n) ((pderiv none)^[k] G) = Polynomial.derivative^[k] (optionEquivLeft ℤ (Fin n) G) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pderiv_none_eq_polynomial_derivative_degree_bounds_and_partial_derivatives, ih]

theorem fin_succ_equiv_cons_decomposition (x : ℕ → ℂ) (i : ℕ) (T : List ℕ) :
    (fun l : Fin (T.length + 1) => x ((i :: T).get l)) =
      (fun o => o.elim (x i) fun l => x (T.get l)) ∘ _root_.finSuccEquiv T.length := by
  funext l
  cases l using Fin.cases <;> simp

theorem cons_list_elim_composition (x : ℕ → ℂ) (i : ℕ) (T : List ℕ) :
    (cons_nat (x i) (indicator_fin2 T x) ∘ Fin.val) ∘ (_root_.finSuccEquiv T.length).symm =
      fun o => o.elim (x i) fun l => x (T.get l) := by
  funext o
  cases o with
  | none => simp [cons_nat]
  | some j =>
    simp only [Function.comp_apply, finSuccEquiv_symm_some, Fin.val_succ, Option.elim_some]
    show indicator_fin2 T x j = _
    simp [indicator_fin2]

theorem root_multiplicity_exists {p : Polynomial ℂ} {a : ℂ} (hp : p ≠ 0) (ha : p.eval a = 0) :
    ∃ k, k + 1 ≤ p.natDegree ∧ (Polynomial.derivative^[k] p).eval a = 0 ∧
      (Polynomial.derivative^[k + 1] p).eval a ≠ 0 := by
  open Polynomial in
  have hm0 : 0 < p.rootMultiplicity a := (rootMultiplicity_pos hp).2 ha
  refine ⟨p.rootMultiplicity a - 1, ?_, isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega), ?_⟩
  · rw [Nat.sub_add_cancel hm0, ← count_roots]
    exact (Multiset.count_le_card _ _).trans (card_roots' p)
  · rw [Nat.sub_add_cancel hm0, eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
      (eval_divByMonic_pow_rootMultiplicity_ne_zero a hp)

theorem non_nodup_list_witness (s : ℕ) {T : List ℕ} (x : ℕ → ℂ) (h : ¬ T.Nodup) : indexed_height_bound (s * s + s + 1) T x := by
  rw [List.nodup_iff_injective_get] at h
  simp only [Function.Injective, not_forall] at h
  obtain ⟨a, b, hab, kernel_nonzero⟩ := h
  simp only [List.get_eq_getElem] at hab
  refine ⟨X a - X b, fun h0 => kernel_nonzero (X_injective (sub_eq_zero.1 h0)), ⟨?_, ?_⟩, by simp [hab]⟩
  · exact (totalDegree_sub _ _).trans (by simp [totalDegree_X])
  · show sum_natAbs_coeffs (X a - X b) ≤ _
    have h1 := sum_nat_abs_coefficients_add_le (X a : MvPolynomial (Fin T.length) ℤ) (-X b)
    rw [l1_norm_neg, ← sub_eq_add_neg, X, X, norm_monomial, norm_monomial] at h1
    exact h1.trans ((Nat.pow_le_pow_right (n := 2) (by norm_num) (Nat.le_add_left 1 (s * s + s))).trans' le_rfl)

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.degree_bounds_and_partial_derivatives
