module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open MvPolynomial

namespace iterate_frobenius_2

theorem iterate_succ_apply_right {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f (f^[n] x) :=
  Function.iterate_succ_apply' f n x

theorem iterate_succ_apply_left {α : Type*} (f : α → α) (n : ℕ) (x : α) : f^[n + 1] x = f^[n] (f x) :=
  Function.iterate_succ_apply f n x

theorem iterate_additive {R : Type*} [CommRing R] (d : R → R) (bound_add_diophantine_approximation_bounds_7 : ∀ x y, d (x + y) = d x + d y) (n : ℕ)
    (x y : R) : d^[n] (x + y) = d^[n] x + d^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply_right, ih, bound_add_diophantine_approximation_bounds_7, iterate_succ_apply_right, iterate_succ_apply_right]

theorem iterate_levitation {R : Type*} [CommRing R] (d : R → R) (bound_add_diophantine_approximation_bounds_7 : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = d x * y + x * d y) (n : ℕ) (x y : R) :
    d^[n] (x * y) = ∑ nat_log_eval ∈ Finset.HasAntidiagonal.antidiagonal n, n.choose nat_log_eval.1 • (d^[nat_log_eval.1] x * d^[nat_log_eval.2] y) := by
  have hsum : ∀ (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → R), d (∑ i ∈ s, F i) = ∑ i ∈ s, d (F i) :=
    fun s F => map_sum (AddMonoidHom.mk' d bound_add_diophantine_approximation_bounds_7) F s
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (k : ℕ) (z : R), d (k • z) = k • d z := fun k z => map_nsmul (AddMonoidHom.mk' d bound_add_diophantine_approximation_bounds_7) k z
  have hs : ∀ (k : ℕ) (z : R), d (d^[k] z) = d^[k + 1] z := fun k z => (iterate_succ_apply_right d k z).symm
  induction n with
  | zero => simp
  | succ n ih =>
    have key := Finset.sum_antidiagonal_choose_succ_nsmul (M := R) (fun i j => d^[i] x * d^[j] y) n
    rw [key, iterate_succ_apply_right, ih, hsum]
    simp only [aeval_scaling_homogeneous_norm_and_integral_dependence, hmul, smul_add, Finset.sum_add_distrib, hs]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun nat_log_eval hij => by
      rw [Nat.choose_symm_of_eq_add (Finset.HasAntidiagonal.mem_antidiagonal.mp hij).symm]

theorem iterate_prime_levitation {R : Type*} [CommRing R] (d : R → R) (bound_add_diophantine_approximation_bounds_7 : ∀ x y, d (x + y) = d x + d y)
    (hmul : ∀ x y, d (x * y) = d x * y + x * d y) (p : ℕ) (hp : p.Prime)
    (hc : ∀ k, 0 < k → k < p → ∀ z : R, p.choose k • z = 0) (x y : R) :
    d^[p] (x * y) = d^[p] x * y + x * d^[p] y := by
  rw [iterate_levitation d bound_add_diophantine_approximation_bounds_7 hmul, Finset.sum_eq_add_of_mem (p, 0) (0, p) (by simp) (by simp)
    (by simp [hp.ne_zero])]
  · simp
  · rintro ⟨i, j⟩ hij kernel_nonzero
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [ne_eq, Prod.mk.injEq] at kernel_nonzero
    exact hc i (by omega) (by omega) _

section
variable (p : ℕ) [Fact p.Prime] (b : ℕ)

def pderiv_poly_map (f : poly_over_mv_poly p) : poly_over_mv_poly p := f.sum fun j q => Polynomial.monomial j (pderiv 0 q)

theorem pderiv_poly_map_coeff (f : poly_over_mv_poly p) (n : ℕ) : (pderiv_poly_map p f).coeff n = pderiv 0 (f.coeff n) := by
  rw [pderiv_poly_map, Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> first | rfl | simp [h] | simp_all

theorem pderiv_poly_map_add (f g : poly_over_mv_poly p) : pderiv_poly_map p (f + g) = pderiv_poly_map p f + pderiv_poly_map p g := by
  ext n
  simp only [pderiv_poly_map_coeff, Polynomial.coeff_add, map_add]

theorem pderiv_poly_map_mul (f g : poly_over_mv_poly p) :
    pderiv_poly_map p (f * g) = pderiv_poly_map p f * g + f * pderiv_poly_map p g := by
  refine Polynomial.ext fun n => ?_
  simp only [Polynomial.coeff_add, Polynomial.coeff_mul, pderiv_poly_map_coeff, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  refine (add_comm _ _).trans ?_
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

theorem pderiv_poly_map_C (q : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) : pderiv_poly_map p (Polynomial.C q) = Polynomial.C (pderiv 0 q) := by
  ext n
  rw [pderiv_poly_map_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
  split_ifs <;> simp

theorem pderiv_poly_map_X : pderiv_poly_map p (Polynomial.X : poly_over_mv_poly p) = 0 := by
  ext n
  rw [pderiv_poly_map_coeff, Polynomial.coeff_X, Polynomial.coeff_zero]
  split_ifs <;> simp

theorem frobenius_semilinear_map_formula (f : poly_over_mv_poly p) : twisted_derivative_operator p b f =
    pderiv_poly_map p f - Polynomial.C (C (b : base_ring_p p) * X 1 ^ p * X 0 ^ (p - 1)) * Polynomial.derivative f := rfl

theorem frobenius_semilinear_map_add (f g : poly_over_mv_poly p) : twisted_derivative_operator p b (f + g) = twisted_derivative_operator p b f + twisted_derivative_operator p b g := by
  rw [frobenius_semilinear_map_formula, frobenius_semilinear_map_formula, frobenius_semilinear_map_formula, pderiv_poly_map_add, Polynomial.derivative_add]
  ring

theorem frobenius_semilinear_map_mul (f g : poly_over_mv_poly p) : twisted_derivative_operator p b (f * g) = twisted_derivative_operator p b f * g + f * twisted_derivative_operator p b g := by
  rw [frobenius_semilinear_map_formula, frobenius_semilinear_map_formula, frobenius_semilinear_map_formula, pderiv_poly_map_mul, Polynomial.derivative_mul]
  ring

theorem frobenius_semilinear_map_C (q : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) : twisted_derivative_operator p b (Polynomial.C q) = Polynomial.C (pderiv 0 q) := by
  rw [frobenius_semilinear_map_formula, pderiv_poly_map_C, Polynomial.derivative_C, mul_zero, sub_zero]

theorem twisted_deriv_x_eq_explicit : twisted_derivative_operator p b Polynomial.X = -Polynomial.C (C (b : base_ring_p p) * X 1 ^ p * X 0 ^ (p - 1)) := by
  rw [frobenius_semilinear_map_formula, pderiv_poly_map_X, Polynomial.derivative_X, mul_one, zero_sub]

theorem twisted_deriv_iterated_on_constant (n : ℕ) (q : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) :
    (twisted_derivative_operator p b)^[n] (Polynomial.C q) =
      Polynomial.C ((⇑(pderiv 0 : Derivation (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)))^[n] q) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply_right, ih, frobenius_semilinear_map_C, iterate_succ_apply_right]

theorem pderiv_iterated_mul_const (c q : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (hc : pderiv 0 c = 0) (n : ℕ) :
    (⇑(pderiv 0 : Derivation (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)))^[n] (c * q) =
      c * (⇑(pderiv 0 : Derivation (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)))^[n] q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply_right, ih, Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
      iterate_succ_apply_right]

theorem formal_derivative_x0_pow_succ (m : ℕ) : pderiv 0 (X 0 ^ (m + 1) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) = ((m : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) + 1) * X 0 ^ m := by
  simp [Derivation.leibniz_pow, pderiv_X_self, nsmul_eq_mul]

theorem pderiv_iterated_x0_pow_self (m : ℕ) :
    (⇑(pderiv 0 : Derivation (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)))^[m] (X 0 ^ m) = (m.factorial : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply_left, formal_derivative_x0_pow_succ, pderiv_iterated_mul_const p _ _ (by simp), ih,
      Nat.factorial_succ]
    push_cast
    ring

theorem pderiv_sq_xi_zero (i : Fin 2) : pderiv 0 (pderiv 0 (X i : mv_poly_ring_weighted_homogeneity_frobenius_approximation p)) = 0 := by
  by_cases h : i = 0
  · subst h
    simp [pderiv_X_self]
  · simp [pderiv_X, Pi.single_apply, h]

theorem pderiv_iter_p_zero_if_sq_zero (q : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (hq : pderiv 0 (pderiv 0 q) = 0) :
    (⇑(pderiv 0 : Derivation (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)))^[p] q = 0 := by
  have hp := (Fact.out : p.Prime).two_le
  have h : ∀ n, (⇑(pderiv 0 : Derivation (base_ring_p p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) (mv_poly_ring_weighted_homogeneity_frobenius_approximation p)))^[n + 1 + 1] q = 0 := fun n => by
    rw [iterate_succ_apply_left, iterate_succ_apply_left, hq]
    exact Function.iterate_fixed (map_zero _) n
  have h2 := h (p - 2)
  rwa [show p - 2 + 1 + 1 = p by omega] at h2

theorem wilson_theorem : (((p - 1).factorial : ℕ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) = -1 := by
  have hK : (((p - 1).factorial : ℕ) : base_ring_p p) = -1 := by
    rw [← map_natCast (algebraMap (ZMod p) (base_ring_p p)), ZMod.wilsons_lemma, map_neg, map_one]
  have hC : (((p - 1).factorial : ℕ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) = C (((p - 1).factorial : ℕ) : base_ring_p p) := by simp
  rw [hC, hK, map_neg, map_one]

theorem binomial_coeff_smul_zero (k : ℕ) (hk : 0 < k) (hkp : k < p) (z : poly_over_mv_poly p) : p.choose k • z = 0 := by
  have h0 : ((p.choose k : ℕ) : base_ring_p p) = 0 := by
    rw [← map_natCast (algebraMap (ZMod p) (base_ring_p p)),
      (CharP.cast_eq_zero_iff (ZMod p) p _).mpr ((Fact.out : p.Prime).dvd_choose_self hk.ne' hkp), map_zero]
  have h1 : ((p.choose k : ℕ) : poly_over_mv_poly p) = Polynomial.C (C ((p.choose k : ℕ) : base_ring_p p)) := by simp
  rw [nsmul_eq_mul, h1, h0, map_zero, map_zero, zero_mul]

theorem twisted_deriv_iter_p_additive (x y : poly_over_mv_poly p) :
    (twisted_derivative_operator p b)^[p] (x + y) = (twisted_derivative_operator p b)^[p] x + (twisted_derivative_operator p b)^[p] y :=
  iterate_additive (twisted_derivative_operator p b) (frobenius_semilinear_map_add p b) p x y

theorem twisted_deriv_iter_p_leibniz (x y : poly_over_mv_poly p) :
    (twisted_derivative_operator p b)^[p] (x * y) = (twisted_derivative_operator p b)^[p] x * y + x * (twisted_derivative_operator p b)^[p] y :=
  iterate_prime_levitation (twisted_derivative_operator p b) (frobenius_semilinear_map_add p b) (frobenius_semilinear_map_mul p b) p Fact.out (binomial_coeff_smul_zero p) x y

theorem twisted_deriv_iter_p_const_zero (q : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) : (twisted_derivative_operator p b)^[p] (Polynomial.C q) = 0 := by
  induction q using MvPolynomial.induction_on
  next a => rw [twisted_deriv_iterated_on_constant, pderiv_iter_p_zero_if_sq_zero p _ (by simp), map_zero]
  next q_bracket_bound pm_identity h1 h2 => rw [map_add Polynomial.C q_bracket_bound pm_identity, twisted_deriv_iter_p_additive, h1, h2, add_zero]
  next q i h =>
    rw [map_mul Polynomial.C q (X i), twisted_deriv_iter_p_leibniz, h, twisted_deriv_iterated_on_constant,
      pderiv_iter_p_zero_if_sq_zero p _ (pderiv_sq_xi_zero p i), map_zero, zero_mul, mul_zero, add_zero]

theorem twisted_deriv_iter_p_x : (twisted_derivative_operator p b)^[p] Polynomial.X = Polynomial.C (C (b : base_ring_p p) * X 1 ^ p) := by
  have hp := (Fact.out : p.Prime).one_lt
  have h := iterate_succ_apply_left (twisted_derivative_operator p b) (p - 1) Polynomial.X
  rw [Nat.sub_add_cancel hp.le] at h
  have hc : pderiv 0 (-(C (b : base_ring_p p) * X 1 ^ p) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) = 0 := by
    simp [Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, Pi.single_apply]
  rw [h, twisted_deriv_x_eq_explicit, ← Polynomial.C_neg, twisted_deriv_iterated_on_constant, ← neg_mul, pderiv_iterated_mul_const p _ _ hc,
    pderiv_iterated_x0_pow_self, wilson_theorem, mul_neg_one, neg_neg]

theorem twisted_deriv_iter_p_pow_x (n : ℕ) : (twisted_derivative_operator p b)^[p] (Polynomial.X ^ n) =
    Polynomial.C (C (b : base_ring_p p) * X 1 ^ p) * Polynomial.derivative (Polynomial.X ^ n : poly_over_mv_poly p) := by
  induction n with
  | zero => rw [pow_zero, Polynomial.derivative_one, mul_zero, ← Polynomial.C_1, twisted_deriv_iter_p_const_zero]
  | succ n ih =>
    rw [pow_succ, twisted_deriv_iter_p_leibniz, ih, twisted_deriv_iter_p_x, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring

end

end iterate_frobenius_2

theorem main_theorem_17 : iterate_frobenius_2 := by
  intro p _ b f
  induction f using Polynomial.induction_on'
  next g h hg hh => rw [iterate_frobenius_2.twisted_deriv_iter_p_additive, hg, hh, Polynomial.derivative_add, mul_add]
  next n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, iterate_frobenius_2.twisted_deriv_iter_p_leibniz, iterate_frobenius_2.twisted_deriv_iter_p_const_zero,
      iterate_frobenius_2.twisted_deriv_iter_p_pow_x, Polynomial.derivative_C_mul]
    ring

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
