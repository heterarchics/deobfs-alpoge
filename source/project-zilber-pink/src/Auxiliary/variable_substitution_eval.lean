module
public import Auxiliary.weight_bounded_filtration

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace valuation_weight_filtration
namespace derivation_variable_substitution
open MvPolynomial
open scoped Polynomial

section Theta
variable {σ k : Type*} [CommRing k] [Nontrivial k] [DecidableEq σ]

def scaled_length (v : σ) : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X] :=
  aeval fun u => if u = v then Polynomial.X else Polynomial.C (X u)

private theorem eval_var_X (v u : σ) : scaled_length (k := k) v (X u) =
    if u = v then Polynomial.X else Polynomial.C (X u) := by
  simp [scaled_length]

private theorem eval_var_C (v : σ) (a : k) : scaled_length (k := k) v (C a) = Polynomial.C (C a) := by
  simp [scaled_length, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]

theorem eval_var_self_X (v : σ) : scaled_length (k := k) v (X v) = Polynomial.X := by
  simp [eval_var_X]
theorem eval_var_eval_at_X (v : σ) (f : MvPolynomial σ k) : (scaled_length v f).eval (X v) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [eval_var_C, Polynomial.eval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p u hp =>
    rw [map_mul, Polynomial.eval_mul, hp, eval_var_X]
    split_ifs with h <;> simp [h]
theorem eval_var_of_independent {v : σ} {s : Set σ} (boolean_component_weight : v ∉ s) {g : MvPolynomial σ k}
    (hg : g ∈ supported k s) : scaled_length v g = Polynomial.C g := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hg
  obtain ⟨p, rfl⟩ := hg
  induction p using MvPolynomial.induction_on with
  | C a => rw [rename_C, eval_var_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p u hp =>
    rw [map_mul, map_mul, hp, rename_X, eval_var_X, if_neg (fun h : (u : σ) = v => boolean_component_weight (h ▸ u.2)),
      Polynomial.C_mul]
def poly_coefficients_in_subalgebra (S : Subalgebra k (MvPolynomial σ k)) (P : (MvPolynomial σ k)[X]) : Prop :=
  ∀ r, P.coeff r ∈ S

variable {S : Subalgebra k (MvPolynomial σ k)} {P Q : (MvPolynomial σ k)[X]}

theorem poly_coefficients_in_subalgebra.add (hP : poly_coefficients_in_subalgebra S P) (hQ : poly_coefficients_in_subalgebra S Q) : poly_coefficients_in_subalgebra S (P + Q) := by
  intro r
  rw [Polynomial.coeff_add]
  exact S.add_mem (hP r) (hQ r)
theorem poly_coefficients_in_subalgebra.sub_2 (hP : poly_coefficients_in_subalgebra S P) (hQ : poly_coefficients_in_subalgebra S Q) : poly_coefficients_in_subalgebra S (P - Q) := by
  intro r
  rw [Polynomial.coeff_sub]
  exact S.sub_mem (hP r) (hQ r)
theorem poly_coefficients_in_subalgebra.mul (hP : poly_coefficients_in_subalgebra S P) (hQ : poly_coefficients_in_subalgebra S Q) : poly_coefficients_in_subalgebra S (P * Q) := by
  intro r
  rw [Polynomial.coeff_mul]
  exact S.sum_mem fun x _ => S.mul_mem (hP x.1) (hQ x.2)
theorem poly_coefficients_in_subalgebra.C {a : MvPolynomial σ k} (ha : a ∈ S) : poly_coefficients_in_subalgebra S (Polynomial.C a) := by
  intro r
  rw [Polynomial.coeff_C]
  split_ifs
  exacts [ha, S.zero_mem]
theorem poly_coefficients_in_subalgebra.graded_poly_condition_X_pow (m : ℕ) : poly_coefficients_in_subalgebra S (Polynomial.X ^ m) := by
  intro r
  rw [Polynomial.coeff_X_pow]
  split_ifs
  exacts [S.one_mem, S.zero_mem]
theorem poly_coefficients_in_subalgebra.X : poly_coefficients_in_subalgebra S Polynomial.X := by
  simpa using poly_coefficients_in_subalgebra.graded_poly_condition_X_pow (S := S) 1
theorem poly_coefficients_in_subalgebra.bounded_complexity_derivative (hP : poly_coefficients_in_subalgebra S P) : poly_coefficients_in_subalgebra S (Polynomial.derivative P) := by
  intro r
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hP _) (S.add_mem (Subalgebra.natCast_mem S r) S.one_mem)
theorem variable_substitution_preserves_support {v : σ} {s : Set σ} {f : MvPolynomial σ k} (hf : f ∈ supported k s) :
    poly_coefficients_in_subalgebra (supported k (s \ {v})) (scaled_length v f) := by
  rw [supported_eq_range_rename, AlgHom.mem_range] at hf
  obtain ⟨p, rfl⟩ := hf
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [rename_C, eval_var_C]
    exact poly_coefficients_in_subalgebra.C (Subalgebra.algebraMap_mem _ a)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p u hp =>
    rw [map_mul, map_mul, rename_X, eval_var_X]
    refine hp.mul ?_
    split_ifs with h
    exacts [poly_coefficients_in_subalgebra.X, poly_coefficients_in_subalgebra.C (X_mem_supported.mpr ⟨u.2, h⟩)]
theorem substitution_eval_inverse {v : σ} {s : Set σ} (boolean_component_weight : v ∉ s) (hP : poly_coefficients_in_subalgebra (supported k s) P) :
    scaled_length v (P.eval (X v)) = P := by
  conv_rhs => rw [P.as_sum_range_C_mul_X_pow]
  rw [Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow, eval_var_self_X, eval_var_of_independent boolean_component_weight (hP r)]
theorem eval_zero_implies_zero_derivation_variable_substitution {v : σ} {s : Set σ} (boolean_component_weight : v ∉ s) (hP : poly_coefficients_in_subalgebra (supported k s) P)
    (h : P.eval (X v) = 0) : P = 0 := by
  rw [← substitution_eval_inverse boolean_component_weight hP, h, map_zero]
end Theta

section Dc
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

def col_dot_symm (δ : Derivation k A A) (P : A[X]) : A[X] :=
  ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.monomial r (δ (P.coeff r))

theorem derivation_coefficient_formula_derivation_variable_substitution (δ : Derivation k A A) (P : A[X]) (r : ℕ) :
    (col_dot_symm δ P).coeff r = δ (P.coeff r) := by
  simp only [col_dot_symm, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.mem_range]
  split_ifs
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
theorem derivation_evaluation_rule (δ : Derivation k A A) (P : A[X]) (x : A) :
    δ (P.eval x) = (col_dot_symm δ P).eval x + (Polynomial.derivative P).eval x * δ x := by
  have bound_add_diophantine_approximation_bounds_7 : ∀ P Q : A[X], col_dot_symm δ (P + Q) = col_dot_symm δ P + col_dot_symm δ Q := fun P Q => by
    ext; simp [derivation_coefficient_formula_derivation_variable_substitution]
  have h_nat_degree_bound_3 : ∀ n (a : A), col_dot_symm δ (Polynomial.monomial n a) = Polynomial.monomial n (δ a) :=
    fun n a => by ext; simp [derivation_coefficient_formula_derivation_variable_substitution, Polynomial.coeff_monomial, apply_ite δ]
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add, map_add, hP, hQ, bound_add_diophantine_approximation_bounds_7, Polynomial.derivative_add]
    ring
  | monomial n a =>
    simp [h_nat_degree_bound_3, Polynomial.derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow]
    ring
end Dc

end derivation_variable_substitution
end valuation_weight_filtration
