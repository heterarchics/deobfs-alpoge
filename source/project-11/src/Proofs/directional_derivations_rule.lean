import Proofs.mv_polynomial_l1_norm
import Mathlib.Algebra.MvPolynomial.PDeriv

section

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence.directional_derivations
open MvPolynomial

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

theorem derivation_product_rule_derivation_norm_properties (P Q : MvPolynomial τ ℤ) :
    directional_derivative_form_directional_derivations x v (P * Q) = aeval x P * directional_derivative_form_directional_derivations x v Q + aeval x Q * directional_derivative_form_directional_derivations x v P := by
  simp only [directional_derivative_form_directional_derivations, Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem derivation_constant_multiple (z : ℤ) (P : MvPolynomial τ ℤ) : directional_derivative_form_directional_derivations x v (C z * P) =
    z * directional_derivative_form_directional_derivations x v P := by
  rw [derivation_product_rule_derivation_norm_properties, derivation_const_zero_directional_derivations]
  simp

theorem derivation_power_rule_derivation_norm_properties (P : MvPolynomial τ ℤ) (n : ℕ) :
    directional_derivative_form_directional_derivations x v (P ^ n) = n * aeval x P ^ (n - 1) * directional_derivative_form_directional_derivations x v P := by
  simp only [directional_derivative_form_directional_derivations, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, map_mul, map_natCast,
    map_pow, Finset.mul_sum, mul_assoc]

theorem derivation_sum {ι : Type} (t : Finset ι) (f : ι → MvPolynomial τ ℤ) :
    directional_derivative_form_directional_derivations x v (∑ i ∈ t, f i) = ∑ i ∈ t, directional_derivative_form_directional_derivations x v (f i) := by
  simp only [directional_derivative_form_directional_derivations, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem derivation_equals_partial [DecidableEq τ] (j : τ) (P : MvPolynomial τ ℤ) :
    directional_derivative_form_directional_derivations x (fun l => if l = j then 1 else 0) P = aeval x (pderiv j P) := by
  simp [directional_derivative_form_directional_derivations]

omit [Fintype τ] in
theorem pderiv_aeval_chain_rule_derivation_norm_properties {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) (j : τ) : pderiv j (aeval φ p) = ∑ l,
        aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    rw [map_mul, aeval_X, Derivation.leibniz, h]
    simp only [Derivation.leibniz, pderiv_X, map_add, smul_eq_mul, map_mul, add_mul,
        Finset.sum_add_distrib]
    simp [Pi.single_apply, Finset.mul_sum, mul_comm, mul_left_comm]

omit [Fintype τ] in
theorem subst_then_aeval_eq_eval {σ : Type} (φ : σ → MvPolynomial τ ℤ) (p : MvPolynomial σ ℤ) :
    aeval x (aeval φ p) = aeval (fun l => aeval x (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C z => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

theorem derivation_aeval_expansion {σ : Type} [Fintype σ] [DecidableEq σ] (φ : σ → MvPolynomial τ ℤ)
    (p : MvPolynomial σ ℤ) :
    directional_derivative_form_directional_derivations x v (aeval φ p) = ∑ l, aeval (fun m => aeval x (φ m)) (pderiv l p) * directional_derivative_form_directional_derivations x v
        (φ l) := by
  simp only [directional_derivative_form_directional_derivations, pderiv_aeval_chain_rule_derivation_norm_properties, map_sum, map_mul, subst_then_aeval_eq_eval, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end support_bound_condition

def reindex_mvpoly {σ : Type} (q : ℤ) (c : ℕ) (P : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ P.support, monomial m (P.coeff m * q ^ (c - m.sum fun _ e => e))

theorem scaled_polynomial_eval_directional_derivations {σ R : Type} [CommRing R] [Algebra ℤ R] (q : ℤ) {c : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.totalDegree ≤ c) (z : σ → R) :
    aeval (fun l => algebraMap ℤ R q * z l) (reindex_mvpoly q c P) = algebraMap ℤ R q ^ c * aeval z P := by
  conv_rhs => rw [P.as_sum]
  simp only [reindex_mvpoly, map_sum, Finset.mul_sum, aeval_monomial]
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
    ∑ l, aeval (fun m => (q : ℚ) * a m) (pderiv l (reindex_mvpoly q c P)) * ((q : ℚ) * t l) =
      (q : ℚ) ^ c * ∑ l, aeval a (pderiv l P) * t l := by
  have h := congrArg (directional_derivative_form_directional_derivations a t) (scaled_polynomial_eval_directional_derivations q hP (X : Fin d → MvPolynomial (Fin d) ℤ))
  have e : ∀ m, directional_derivative_form_directional_derivations a t (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * t m := by
    intro m
    rw [MvPolynomial.algebraMap_eq, derivation_constant_multiple, derivation_variable_directional_derivations]
  have idempotent_commutes_with_a : ∀ m, aeval a (algebraMap ℤ (MvPolynomial (Fin d) ℤ) q * X m) = q * a m := by
    intro m
    simp [MvPolynomial.algebraMap_eq]
  rw [derivation_aeval_expansion] at h
  simp only [e, idempotent_commutes_with_a] at h
  rw [MvPolynomial.algebraMap_eq, ← map_pow, derivation_constant_multiple, aeval_X_left_apply] at h
  simpa [directional_derivative_form_directional_derivations] using h

theorem norm_of_constant_polynomial {σ : Type} (z : ℤ) : multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (C z : MvPolynomial σ ℤ) = z.natAbs := by
  rw [C_apply, multivariate_polynomial_homogeneous.coeff_nat_abs_monomial]

theorem norm_of_variable_polynomial {σ : Type} (u : σ) : multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (X u : MvPolynomial σ ℤ) = 1 :=
  (multivariate_polynomial_homogeneous.coeff_nat_abs_monomial (Finsupp.single u 1) 1).trans Int.natAbs_one

theorem norm_of_monomial_degree_one {σ : Type} (z : ℤ) (u : σ) : multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (C z * X u : MvPolynomial σ ℤ) =
    z.natAbs := by
  rw [C_mul_X_eq_monomial, multivariate_polynomial_homogeneous.coeff_nat_abs_monomial]

theorem constant_times_var_total_degree_le_one {σ : Type} (z : ℤ) (u : σ) :
    (C z * X u : MvPolynomial σ ℤ).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))

theorem norm_sub_triangle_inequality {σ : Type} (P Q : MvPolynomial σ ℤ) : multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (P - Q) ≤
    multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height P + multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height Q := by
  rw [sub_eq_add_neg]
  exact (multivariate_polynomial_homogeneous.coeff_nat_abs_add_le _ _).trans (by rw [multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_neg])

theorem norm_sum_bound_derivation_norm_properties {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (f i) ≤ B) : multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ i ∈ t, f i) ≤ t.card * B :=
  (multivariate_polynomial_homogeneous.coeff_nat_abs_finset_sum_le _ _).trans (by simpa using Finset.sum_le_card_nsmul t _ B h)

theorem totalDegree_sum_le {σ ι : Type} (t : Finset ι) (f : ι → MvPolynomial σ ℤ) {B : ℕ}
    (h : ∀ i ∈ t, (f i).totalDegree ≤ B) : (∑ i ∈ t, f i).totalDegree ≤ B :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

theorem norm_rename_injective_derivation_norm_properties {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (rename f P) = multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  classical
  unfold multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h =>
      Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.hensel_lift_transcendence.directional_derivations
