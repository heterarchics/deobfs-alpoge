module
public import Proofs.polynomial_l1_norm_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.One.directional_derivations
open MvPolynomial bounded_height_framework.height_bound_implications.algebraic_height_bounds_4

section support_bound_condition
variable {τ : Type} [Fintype τ]

def directional_derivative_form_directional_derivations (x v : τ → ℚ) (P : MvPolynomial τ ℤ) : ℚ := ∑ l, aeval x (pderiv l P) * v l

variable (x v : τ → ℚ)

theorem directional_form_additive (P Q : MvPolynomial τ ℤ) :
    directional_derivative_form_directional_derivations x v (P + Q) = directional_derivative_form_directional_derivations x v P + directional_derivative_form_directional_derivations x v Q := by
  simp [directional_derivative_form_directional_derivations, add_mul, Finset.sum_add_distrib]

theorem directional_form_subtractive (P Q : MvPolynomial τ ℤ) :
    directional_derivative_form_directional_derivations x v (P - Q) = directional_derivative_form_directional_derivations x v P - directional_derivative_form_directional_derivations x v Q := by
  simp [directional_derivative_form_directional_derivations, sub_mul, Finset.sum_sub_distrib]

theorem derivation_const_zero_directional_derivations (z : ℤ) : directional_derivative_form_directional_derivations x v (C z) = 0 := by simp [directional_derivative_form_directional_derivations]

theorem derivation_variable_directional_derivations [DecidableEq τ] (u : τ) : directional_derivative_form_directional_derivations x v (X u) = v u := by
  simp [directional_derivative_form_directional_derivations, pderiv_X, Pi.single_apply]

theorem derivation_mul_levniz (P Q : MvPolynomial τ ℤ) :
    directional_derivative_form_directional_derivations x v (P * Q) = aeval x P * directional_derivative_form_directional_derivations x v Q + aeval x Q * directional_derivative_form_directional_derivations x v P := by
  simp only [directional_derivative_form_directional_derivations, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

theorem derivation_const_mul (z : ℤ) (P : MvPolynomial τ ℤ) : directional_derivative_form_directional_derivations x v (C z * P) = z * directional_derivative_form_directional_derivations x v P := by
  rw [derivation_mul_levniz, derivation_const_zero_directional_derivations]
  simp

theorem derivation_pow (P : MvPolynomial τ ℤ) (n : ℕ) :
    directional_derivative_form_directional_derivations x v (P ^ n) = n * aeval x P ^ (n - 1) * directional_derivative_form_directional_derivations x v P := by
  simp only [directional_derivative_form_directional_derivations, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_natCast, map_pow,
    Finset.mul_sum, mul_assoc]

theorem derivation_sum {ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    directional_derivative_form_directional_derivations x v (∑ i ∈ t, f i) = ∑ i ∈ t, directional_derivative_form_directional_derivations x v (f i) := by
  simp only [directional_derivative_form_directional_derivations, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem derivation_equals_partial [DecidableEq τ] (j : τ) (P : MvPolynomial τ ℤ) :
    directional_derivative_form_directional_derivations x (fun l => if l = j then 1 else 0) P = aeval x (pderiv j P) := by
  simp [directional_derivative_form_directional_derivations]

omit [Fintype τ] in
theorem pderiv_chain_rule_directional_derivations {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul, Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm, mul_left_comm]

omit [Fintype τ] in
theorem subst_aeval_eq {σ : Type} (φ : σ → MvPolynomial τ ℤ) (p : MvPolynomial σ ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem derivation_aeval_formula_directional_derivations {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) :
    directional_derivative_form_directional_derivations x v (aeval φ p) = ∑ l, aeval (fun m => aeval x (φ m)) (pderiv l p) * directional_derivative_form_directional_derivations x v (φ l) := by
  simp only [directional_derivative_form_directional_derivations, pderiv_chain_rule_directional_derivations, map_sum, map_mul, subst_aeval_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end support_bound_condition

def double_variable_polynomial_map {σ : Type} (q : ℤ) (c : ℕ) (P : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ P.support, monomial m (P.coeff m * q ^ (c - m.sum fun _ e => e))

theorem aeval_double_variable_splitting_identity {σ R : Type} [CommRing R] [Algebra ℤ R] (q : ℤ) {c : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.totalDegree ≤ c) (z : σ → R) :
    aeval (fun l => algebraMap ℤ R q * z l) (double_variable_polynomial_map q c P) = algebraMap ℤ R q ^ c * aeval z P := by
  conv_rhs => rw [P.as_sum]
  simp only [double_variable_polynomial_map, map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' := (le_totalDegree hm).trans hP
  have H_product_rule : (m.prod fun l e => (algebraMap ℤ R q * z l) ^ e) =
      algebraMap ℤ R q ^ (m.sum fun _ e => e) * m.prod fun l e => z l ^ e := by
    simp only [mul_pow, Finsupp.prod_mul]
    congr 1
    simp [Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  have hc : algebraMap ℤ R q ^ c =
      algebraMap ℤ R q ^ (c - m.sum fun _ e => e) * algebraMap ℤ R q ^ (m.sum fun _ e => e) := by
    rw [← pow_add, Nat.sub_add_cancel hm']
  rw [H_product_rule, hc, map_mul, map_pow]
  ring

theorem scaled_polynomial_pderiv_identity {d : ℕ} (q : ℤ) {c : ℕ} {P : MvPolynomial (Fin d) ℤ} (hP : P.totalDegree ≤ c)
    (a t : Fin d → ℚ) :
    ∑ l, aeval (fun m => (q : ℚ) * a m) (pderiv l (double_variable_polynomial_map q c P)) * ((q : ℚ) * t l) =
      (q : ℚ) ^ c * ∑ l, aeval a (pderiv l P) * t l := by
  have h := congrArg (directional_derivative_form_directional_derivations a t) (aeval_double_variable_splitting_identity q hP (X : Fin d → MvPolynomial (Fin d) ℤ))
  have e : ∀ m, directional_derivative_form_directional_derivations a t (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * t m := by
    intro m
    rw [MvPolynomial.algebraMap_eq, derivation_const_mul, derivation_variable_directional_derivations]
  have idempotent_commutes_with_a : ∀ m, aeval a (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * a m := by
    intro m
    simp [MvPolynomial.algebraMap_eq]
  rw [derivation_aeval_formula_directional_derivations] at h
  simp only [e, idempotent_commutes_with_a] at h
  rw [MvPolynomial.algebraMap_eq, ← map_pow, derivation_const_mul, aeval_X_left_apply] at h
  simpa [directional_derivative_form_directional_derivations] using h

theorem norm_const_x {σ : Type} (z : ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (C z : MvPolynomial σ ℤ) = z.natAbs := by
  rw [C_apply, mv_polynomial_l1_norm_monomial]

theorem norm_variable {σ : Type} (u : σ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (X u : MvPolynomial σ ℤ) = 1 :=
  (mv_polynomial_l1_norm_monomial (Finsupp.single u 1) 1).trans Int.natAbs_one

theorem norm_const_times_var {σ : Type} (z : ℤ) (u : σ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (C z * X u : MvPolynomial σ ℤ) = z.natAbs := by
  rw [C_mul_X_eq_monomial, mv_polynomial_l1_norm_monomial]

theorem constant_times_var_total_degree_le_one {σ : Type} (z : ℤ) (u : σ) :
    (C z * X u : MvPolynomial σ ℤ).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))

theorem sub_triangular {σ : Type} (P Q : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (P - Q) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P + mv_polynomial_l1_norm_polynomial_l1_norm_height Q := by
  rw [sub_eq_add_neg]
  exact (mv_polynomial_l1_norm_add_le _ _).trans (by rw [mv_polynomial_l1_norm_neg])

theorem sum_degree_bound_by_card_times_B {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, mv_polynomial_l1_norm_polynomial_l1_norm_height (f i) ≤ B) : mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ i ∈ t, f i) ≤ t.card * B :=
  (mv_polynomial_l1_norm_finset_sum_le _ _).trans (by simpa using Finset.sum_le_card_nsmul t _ B h)

theorem sum_degree_le_max_degree {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, (f i).totalDegree ≤ B) : (∑ i ∈ t, f i).totalDegree ≤ B :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem rename_invariant_lifted_polynomial_coefficient_bounds {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height (rename f P) = mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  classical
  unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

end bounded_height_framework.One.directional_derivations
