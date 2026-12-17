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

def scaled_width_nnreal (v : σ) : MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X] :=
  aeval fun u => if u = v then Polynomial.X else Polynomial.C (X u)

theorem substitute_variable_maps_X_to_X (v : σ) : scaled_width_nnreal (k := k) v (X v) = Polynomial.X := by simp [scaled_width_nnreal]

theorem substitute_variable_eval_recovers_original (v : σ) (f : MvPolynomial σ k) : (scaled_width_nnreal v f).eval (X v) = f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [scaled_width_nnreal, Polynomial.algebraMap_apply]
  | add f g hf hg => rw [map_add, Polynomial.eval_add, hf, hg]
  | mul_X f u hf =>
    rw [map_mul, Polynomial.eval_mul, hf]
    simp only [scaled_width_nnreal, aeval_X]
    split_ifs with h <;> simp [h]

theorem substitute_variable_acts_as_constant_on_disjoint_support {v : σ} {s : Set σ} (boolean_component_weight : v ∉ s) {g : MvPolynomial σ k}
    (hg : g ∈ supported k s) : scaled_width_nnreal v g = Polynomial.C g := by
  rw [supported_eq_adjoin_X] at hg
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    have : u ≠ v := fun h => boolean_component_weight (h ▸ hu)
    simp [scaled_width_nnreal, this]
  | algebraMap r => simp [scaled_width_nnreal, Polynomial.algebraMap_apply]
  | add x y _ _ hx hy => rw [map_add, hx, hy, Polynomial.C_add]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy, Polynomial.C_mul]

def poly_coefficients_in_subalgebra (S : Subalgebra k (MvPolynomial σ k)) (P : (MvPolynomial σ k)[X]) : Prop :=
  ∀ r, P.coeff r ∈ S

variable {S : Subalgebra k (MvPolynomial σ k)} {P Q : (MvPolynomial σ k)[X]}

theorem poly_coefficients_in_subalgebra.add (hP : poly_coefficients_in_subalgebra S P) (hQ : poly_coefficients_in_subalgebra S Q) : poly_coefficients_in_subalgebra S (P + Q) := fun r => by
  rw [Polynomial.coeff_add]; exact S.add_mem (hP r) (hQ r)

theorem poly_coefficients_in_subalgebra.sub_2 (hP : poly_coefficients_in_subalgebra S P) (hQ : poly_coefficients_in_subalgebra S Q) : poly_coefficients_in_subalgebra S (P - Q) := fun r => by
  rw [Polynomial.coeff_sub]; exact S.sub_mem (hP r) (hQ r)

theorem poly_coefficients_in_subalgebra.mul (hP : poly_coefficients_in_subalgebra S P) (hQ : poly_coefficients_in_subalgebra S Q) : poly_coefficients_in_subalgebra S (P * Q) := fun r => by
  rw [Polynomial.coeff_mul]; exact S.sum_mem fun x _ => S.mul_mem (hP _) (hQ _)

theorem poly_coefficients_in_subalgebra.C {a : MvPolynomial σ k} (ha : a ∈ S) : poly_coefficients_in_subalgebra S (Polynomial.C a) := fun r => by
  rw [Polynomial.coeff_C]; split_ifs
  · exact ha
  · exact S.zero_mem

theorem poly_coefficients_in_subalgebra.predicate_contains_x_pow (m : ℕ) : poly_coefficients_in_subalgebra S (Polynomial.X ^ m) := fun r => by
  rw [Polynomial.coeff_X_pow]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem poly_coefficients_in_subalgebra.X : poly_coefficients_in_subalgebra S Polynomial.X := by
  simpa using poly_coefficients_in_subalgebra.predicate_contains_x_pow (S := S) 1

theorem poly_coefficients_in_subalgebra.predicate_closed_under_derivative (hP : poly_coefficients_in_subalgebra S P) : poly_coefficients_in_subalgebra S (Polynomial.derivative P) := fun r => by
  rw [Polynomial.coeff_derivative]
  exact S.mul_mem (hP _) (S.add_mem (S.natCast_mem r) S.one_mem)

theorem variable_removal_preserves_predicate {v : σ} {s : Set σ} {f : MvPolynomial σ k} (hf : f ∈ supported k s) :
    poly_coefficients_in_subalgebra (supported k (s \ {v})) (scaled_width_nnreal v f) := by
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    by_cases h : u = v
    · simp only [scaled_width_nnreal, aeval_X, h, if_true]; exact poly_coefficients_in_subalgebra.X
    · simp only [scaled_width_nnreal, aeval_X, h, if_false]
      exact poly_coefficients_in_subalgebra.C (X_mem_supported.mpr ⟨hu, h⟩)
  | algebraMap r =>
    rw [AlgHom.commutes, Polynomial.algebraMap_apply]
    exact poly_coefficients_in_subalgebra.C (Subalgebra.algebraMap_mem _ r)
  | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
  | mul x y _ _ hx hy => rw [map_mul]; exact hx.mul hy

theorem eval_X_inverse_of_variable_removal {v : σ} {s : Set σ} (boolean_component_weight : v ∉ s) (hP : poly_coefficients_in_subalgebra (supported k s) P) :
    scaled_width_nnreal v (P.eval (X v)) = P := by
  calc scaled_width_nnreal v (P.eval (X v))
      = scaled_width_nnreal v (∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * X v ^ r) := by
        rw [Polynomial.eval_eq_sum_range]
    _ = ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.C (P.coeff r) * Polynomial.X ^ r := by
        simp only [map_sum, map_mul, map_pow, substitute_variable_acts_as_constant_on_disjoint_support boolean_component_weight (hP _), substitute_variable_maps_X_to_X]
    _ = P := P.as_sum_range_C_mul_X_pow.symm

theorem eval_X_zero_implies_zero {v : σ} {s : Set σ} (boolean_component_weight : v ∉ s) (hP : poly_coefficients_in_subalgebra (supported k s) P)
    (h : P.eval (X v) = 0) : P = 0 := by
  rw [← eval_X_inverse_of_variable_removal boolean_component_weight hP, h, map_zero]

end Theta

section Dc
variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

def derivation_lift_to_poly (δ : Derivation k A A) (P : A[X]) : A[X] :=
  ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.monomial r (δ (P.coeff r))

theorem derivation_lift_coeff (δ : Derivation k A A) (P : A[X]) (r : ℕ) : (derivation_lift_to_poly δ P).coeff r = δ (P.coeff r) := by
  classical
  simp only [derivation_lift_to_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at h; omega), map_zero]

theorem derivation_eval_leibniz_rule (δ : Derivation k A A) (P : A[X]) (x : A) :
    δ (P.eval x) = (derivation_lift_to_poly δ P).eval x + (Polynomial.derivative P).eval x * δ x := by
  have hd : Polynomial.derivative P = ∑ r ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff r * r) * Polynomial.X ^ (r - 1) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    simp only [map_sum, Polynomial.derivative_C_mul_X_pow]
  rw [Polynomial.eval_eq_sum_range, hd, derivation_lift_to_poly]
  simp only [map_sum, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

end Dc

end derivation_variable_substitution
end valuation_weight_filtration
