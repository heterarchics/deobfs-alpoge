import Proofs.derivation_height_bundle

noncomputable section

namespace bounded_height_framework.height_conjecture_bundle.mv_poly_derivations_coefficient_bounds

open MvPolynomial

variable {σ τ F : Type} [Field F]

section Dir

variable [Fintype σ]

theorem formal_derivative_eval_add (x u : σ → F) (p q : MvPolynomial σ ℤ) : one_point_from_gamma x u (p + q) = one_point_from_gamma x u p + one_point_from_gamma x u q := by
  simp only [one_point_from_gamma, map_add, mul_add, Finset.sum_add_distrib]

theorem evaluation_subtractive_mv_poly_derivations_coefficient_bounds (x u : σ → F) (p q : MvPolynomial σ ℤ) : one_point_from_gamma x u (p - q) = one_point_from_gamma x u p - one_point_from_gamma x u q := by
  simp only [one_point_from_gamma, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem evaluation_leibniz_rule (x u : σ → F) (p q : MvPolynomial σ ℤ) :
    one_point_from_gamma x u (p * q) = one_point_from_gamma x u p * aeval x q + aeval x p * one_point_from_gamma x u q := by
  unfold one_point_from_gamma
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

theorem formal_derivative_eval_const (x u : σ → F) (c : ℤ) : one_point_from_gamma x u (C c) = 0 := by
  simp only [one_point_from_gamma, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero]

theorem formal_derivative_eval_X (x u : σ → F) (l : σ) : one_point_from_gamma x u (X l) = u l := by
  unfold one_point_from_gamma
  rw [Finset.sum_eq_single l (fun b _ hb => by rw [pderiv_X_of_ne (Ne.symm hb), map_zero, mul_zero])
    (fun h => absurd (Finset.mem_univ l) h), pderiv_X_self, map_one, mul_one]

theorem derivative_eval_at_power (x u : σ → F) (b : σ) (e : ℕ) : one_point_from_gamma x u (X b ^ e) * x b = e * u b * x b ^ e := by
  induction e with
  | zero => rw [pow_zero, ← C_1, formal_derivative_eval_const]; simp
  | succ e ih =>
    rw [pow_succ, evaluation_leibniz_rule, map_pow, aeval_X, formal_derivative_eval_X]
    push_cast
    linear_combination x b * ih

theorem derivative_commutes_with_bind [Fintype τ] (φ : σ → MvPolynomial τ ℤ) (x u : τ → F) (P : MvPolynomial σ ℤ) :
    one_point_from_gamma x u (bind₁ φ P) = one_point_from_gamma (fun a => aeval x (φ a)) (fun a => one_point_from_gamma x u (φ a)) P := by
  induction P using MvPolynomial.induction_on
  next c => rw [bind₁_C_right, formal_derivative_eval_const, formal_derivative_eval_const]
  next p q hp hq => rw [map_add, formal_derivative_eval_add, formal_derivative_eval_add, hp, hq]
  next p n hp => rw [map_mul, evaluation_leibniz_rule, evaluation_leibniz_rule, hp, bind₁_X_right, formal_derivative_eval_X, aeval_bind₁, aeval_X]

theorem aeval_homogeneous_scaling {m : ℕ} {r : MvPolynomial σ ℤ} (hr : r.IsHomogeneous m) (c : F) (z : σ → F) :
    aeval (c • z) r = c ^ m * aeval z r := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hr.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

theorem derivative_homogeneous_scaling {m : ℕ} {r : MvPolynomial σ ℤ} (hr : r.IsHomogeneous m) (c : F) (z u : σ → F) :
    one_point_from_gamma (c • z) (c • u) r = c ^ m * one_point_from_gamma z u r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨a, ha⟩ : ∃ a, r = C a :=
      ⟨_, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hr.totalDegree_le)⟩
    rw [ha, formal_derivative_eval_const, formal_derivative_eval_const, mul_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    unfold one_point_from_gamma
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h := hr.pderiv (i := l)
    rw [Nat.add_sub_cancel] at h
    rw [aeval_homogeneous_scaling h]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

end Dir

end bounded_height_framework.height_conjecture_bundle.mv_poly_derivations_coefficient_bounds
