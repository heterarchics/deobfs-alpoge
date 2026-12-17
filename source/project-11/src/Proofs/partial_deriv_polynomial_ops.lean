import Proofs.homogeneous_height_lift

noncomputable section
namespace multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
open bounded_height_framework
open D Polynomial

variable {F : Type} [Field F]

private theorem partial_deriv_coeff (i : Fin 2) (G : (analytic_growth_bounds F)[X]) (n : ℕ) :
    (monomial_weight i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  by_cases h : G.coeff n = 0 <;> simp [monomial_weight, Polynomial.coeff_monomial, h]

private theorem partial_deriv_additive (i : Fin 2) (G H : (analytic_growth_bounds F)[X]) : monomial_weight i (G + H) = monomial_weight i G + monomial_weight i H := by
  ext1 n
  simp [partial_deriv_coeff]

private theorem pderiv_mul_rule (i : Fin 2) (G H : (analytic_growth_bounds F)[X]) : monomial_weight i (G * H) = monomial_weight i G * H + G * monomial_weight i H := by
  ext1 n
  simp only [partial_deriv_coeff, Polynomial.coeff_add, Polynomial.coeff_mul, map_sum, Derivation.leibniz,
      smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem pderiv_constant (i : Fin 2) (a : analytic_growth_bounds F) : monomial_weight i (Polynomial.C a) =
    Polynomial.C (MvPolynomial.pderiv i a) := by
  ext1 n
  by_cases hn : n = 0 <;> simp [partial_deriv_coeff, Polynomial.coeff_C, hn]

private theorem partial_deriv_X_zero (i : Fin 2) : monomial_weight i (Polynomial.X : (analytic_growth_bounds F)[X]) = 0 := by
  ext1 n
  by_cases hn : n = 1 <;> simp [partial_deriv_coeff, Polynomial.coeff_X, hn, eq_comm]

private theorem chain_property (u v : F) (δ : (analytic_growth_bounds F)[X] → (analytic_growth_bounds F)[X]) (bound_add_diophantine_approximation_bounds_7 : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = δ a * b + a * δ b)
    (hC : ∀ c : F, δ (Polynomial.C (MvPolynomial.C c)) = 0)
    (Q : MvPolynomial (Fin 3) F) :
    δ (adjoin_subalgebra u v Q) =
      ∑ j, adjoin_subalgebra u v (MvPolynomial.pderiv j Q) * δ (adjoin_subalgebra u v (MvPolynomial.X j)) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [hC]
  | add p q hp hq => simp only [map_add, bound_add_diophantine_approximation_bounds_7, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    rw [map_mul, hmul, hp]
    fin_cases n <;>
      simp [Fin.sum_univ_three, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

private theorem subst_var0_image (u v : F) :
    adjoin_subalgebra u v (MvPolynomial.X 0) =
      Polynomial.C (MvPolynomial.X 0) + Polynomial.C (MvPolynomial.C u) * Polynomial.X := by
  simp [adjoin_subalgebra]

private theorem subst_var1_image (u v : F) : adjoin_subalgebra u v (MvPolynomial.X 1) = Polynomial.X := by
  simp [adjoin_subalgebra]

private theorem subst_var2_image (u v : F) :
    adjoin_subalgebra u v (MvPolynomial.X 2) =
      Polynomial.C (MvPolynomial.X 1) + Polynomial.C (MvPolynomial.C v) * Polynomial.X := by
  simp [adjoin_subalgebra]

private theorem partial_deriv0_substitution (u v : F) (Q : MvPolynomial (Fin 3) F) :
    monomial_weight 0 (adjoin_subalgebra u v Q) = adjoin_subalgebra u v (MvPolynomial.pderiv 0 Q) := by
  rw [chain_property u v (monomial_weight 0) (partial_deriv_additive 0) (pderiv_mul_rule 0) (fun c => by simp [pderiv_constant]),
    Fin.sum_univ_three, subst_var0_image, subst_var1_image, subst_var2_image]
  simp [partial_deriv_additive, pderiv_mul_rule, pderiv_constant, partial_deriv_X_zero, MvPolynomial.pderiv_X]

private theorem partial_deriv2_substitution (u v : F) (Q : MvPolynomial (Fin 3) F) :
    monomial_weight 1 (adjoin_subalgebra u v Q) = adjoin_subalgebra u v (MvPolynomial.pderiv 2 Q) := by
  rw [chain_property u v (monomial_weight 1) (partial_deriv_additive 1) (pderiv_mul_rule 1) (fun c => by simp [pderiv_constant]),
    Fin.sum_univ_three, subst_var0_image, subst_var1_image, subst_var2_image]
  simp [partial_deriv_additive, pderiv_mul_rule, pderiv_constant, partial_deriv_X_zero, MvPolynomial.pderiv_X]

private theorem derivative_expansion_formula_homogeneous_height_bounds (u v : F) (Q : MvPolynomial (Fin 3) F) :
    derivative (adjoin_subalgebra u v Q) = Polynomial.C (MvPolynomial.C u) * adjoin_subalgebra u v
        (MvPolynomial.pderiv 0 Q) +
      adjoin_subalgebra u v (MvPolynomial.pderiv 1 Q) + Polynomial.C (MvPolynomial.C v) * adjoin_subalgebra u v
          (MvPolynomial.pderiv 2 Q) := by
  rw [chain_property u v derivative (fun a b => derivative_add) (fun a b => derivative_mul)
      (fun c => derivative_C),
    Fin.sum_univ_three, subst_var0_image, subst_var1_image, subst_var2_image]
  simp
  ring

private theorem lift_eval_substitution (L : Type) [Field L] [Algebra F L] (u v : F) (x y z : L)
    (P : MvPolynomial (Fin 3) F) :
    tensor_table_evaluate (lift L (adjoin_subalgebra u v P)) x y z =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  unfold tensor_table_evaluate lift
  induction P using MvPolynomial.induction_on with
  | C a => simp [adjoin_subalgebra, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [adjoin_subalgebra]

private theorem lift_const_mul_eq_smul (L : Type) [Field L] [Algebra F L] (k : F) (H : (analytic_growth_bounds F)[X])
    (x y z : L) :
    tensor_table_evaluate (lift L (Polynomial.C (MvPolynomial.C k) * H)) x y z =
        algebraMap F L k * tensor_table_evaluate (lift L H) x y z := by
  unfold tensor_table_evaluate lift
  simp [Polynomial.map_mul, Polynomial.eval₂_mul]

private theorem lift_eval_additive (L : Type) [Field L] [Algebra F L] (A B : (analytic_growth_bounds F)[X]) (x y z : L) :
    tensor_table_evaluate (lift L (A + B)) x y z = tensor_table_evaluate (lift L A) x y z + tensor_table_evaluate (lift L B) x y z := by
  unfold tensor_table_evaluate lift
  simp [Polynomial.map_add, Polynomial.eval₂_add]

theorem nonvanishing_lift_derivative {N : ℕ} {G : MvPolynomial (Fin 3) F} (hS : smooth_homogeneous N G) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) {x y z : AlgebraicClosure F}
    (hp : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    tensor_table_evaluate (lift _ (monomial_weight 0 (normalized_aeval G u v))) x y z ≠ 0 ∨ tensor_table_evaluate (lift _ (monomial_weight 1 (normalized_aeval G u v))) x y z ≠ 0 ∨
      tensor_table_evaluate (lift _ (derivative (normalized_aeval G u v))) x y z ≠ 0 := by
  obtain ⟨P, h_p_def⟩ : ∃ P : Fin 3 → AlgebraicClosure F,
      P = ![x + algebraMap F _ u * y, y, z + algebraMap F _ v * y] := ⟨_, rfl⟩
  have hk : algebraMap F (AlgebraicClosure F) (MvPolynomial.eval ![u, 1, v] G)⁻¹ ≠ 0 := by
    rw [map_inv₀]
    exact inv_ne_zero ((_root_.map_ne_zero _).2 hc)
  have h_forall_k_j : ∀ i : Fin 2, monomial_weight i (normalized_aeval G u v) =
      Polynomial.C (MvPolynomial.C (MvPolynomial.eval ![u, 1, v] G)⁻¹) * monomial_weight i (adjoin_subalgebra u v G) := by
    intro i
    rw [normalized_aeval, pderiv_mul_rule, pderiv_constant, MvPolynomial.pderiv_C]
    simp
  have hP : P ≠ 0 := by
    intro h
    have hy : y = 0 := by simpa [h_p_def] using congrFun h 1
    have hx : x = 0 := by simpa [h_p_def, hy] using congrFun h 0
    have hz : z = 0 := by simpa [h_p_def, hy] using congrFun h 2
    rcases hp with hp | hp | hp
    exacts [hp hx, hp hy, hp hz]
  obtain ⟨i, hi⟩ := hS.2 P hP
  rw [MvPolynomial.pderiv_map, MvPolynomial.eval_map, ← MvPolynomial.aeval_def] at hi
  by_contra kernel_nonzero
  simp only [not_or, not_not] at kernel_nonzero
  obtain ⟨e0, e1, e2⟩ := kernel_nonzero
  rw [h_forall_k_j, lift_const_mul_eq_smul, partial_deriv0_substitution, lift_eval_substitution, ← h_p_def, mul_eq_zero,
      or_iff_right hk] at e0
  rw [h_forall_k_j, lift_const_mul_eq_smul, partial_deriv2_substitution, lift_eval_substitution, ← h_p_def, mul_eq_zero,
      or_iff_right hk] at e1
  rw [normalized_aeval, derivative_mul, derivative_C, zero_mul, zero_add, lift_const_mul_eq_smul, derivative_expansion_formula_homogeneous_height_bounds,
    lift_eval_additive, lift_eval_additive, lift_const_mul_eq_smul, lift_const_mul_eq_smul, lift_eval_substitution,
        lift_eval_substitution,
    lift_eval_substitution, ← h_p_def, mul_eq_zero, or_iff_right hk, e0, e1] at e2
  simp only [mul_zero, add_zero, zero_add] at e2
  have cubic_diophantine_bound_for_helper_fn : ∀ j : Fin 3, MvPolynomial.aeval P (MvPolynomial.pderiv j G) = 0 := by
    intro j
    fin_cases j
    exacts [e0, e2, e1]
  exact hi (cubic_diophantine_bound_for_helper_fn i)

end multivariate_polynomial_homogeneous.counting_degree_bounds.homogeneous_height_bounds
