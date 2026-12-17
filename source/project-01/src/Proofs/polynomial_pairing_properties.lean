import Proofs.local_data_structures

set_option autoImplicit false
open MvPolynomial

namespace ideal_saturation_main_theorems.K.polynomial_pairing
variable {R σ : Type} [CommRing R]

theorem sup_2 (P Q : MvPolynomial σ R) {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    computable_pair_computable_function_closure_5_2 P Q = ∑ α ∈ s, (α.prod fun _ k => (k.factorial : R)) * P.coeff α * Q.coeff α :=
  Finset.sum_subset h fun α _ n => by rw [notMem_support_iff.1 n, mul_zero, zero_mul]

theorem add (P P' Q : MvPolynomial σ R) : computable_pair_computable_function_closure_5_2 (P + P') Q = computable_pair_computable_function_closure_5_2 P Q + computable_pair_computable_function_closure_5_2 P' Q := by
  classical
  rw [sup_2 _ _ support_add, sup_2 P Q Finset.subset_union_left, sup_2 P' Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by simp [mul_add, add_mul]

theorem mono (α : σ →₀ ℕ) (a : R) (Q : MvPolynomial σ R) :
    computable_pair_computable_function_closure_5_2 (monomial α a) Q = (α.prod fun _ k => (k.factorial : R)) * a * Q.coeff α := by
  classical
  rw [sup_2 _ _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem zero_2 (Q : MvPolynomial σ R) : computable_pair_computable_function_closure_5_2 0 Q = 0 := by simp [computable_pair_computable_function_closure_5_2]

theorem pairing_mul_var_left (P Q : MvPolynomial σ R) (a : R) (i : σ) : computable_pair_computable_function_closure_5_2 (P * (C a * X i)) Q = a * computable_pair_computable_function_closure_5_2 P (pderiv i Q) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, add, add, hp, hq, mul_add]
  | monomial α b =>
    have e : ((α + Finsupp.single i 1).prod fun _ k => (k.factorial : R)) = (α.prod fun _ k => (k.factorial : R)) * (α i + 1) := by
      rw [← Finsupp.mul_prod_erase' _ i _ (by simp), ← Finsupp.mul_prod_erase' α i _ (by simp), Finsupp.erase_add,
        Finsupp.erase_single, add_zero]
      simp [Nat.factorial_succ]
      ring
    rw [C_mul_X_eq_monomial, monomial_mul_monomial, mono, mono, coeff_pderiv, e]
    ring

theorem pairing_finset_sum_left {κ : Type} (s : Finset κ) (P : κ → MvPolynomial σ R) (Q : MvPolynomial σ R) :
    computable_pair_computable_function_closure_5_2 (∑ j ∈ s, P j) Q = ∑ j ∈ s, computable_pair_computable_function_closure_5_2 (P j) Q :=
  map_sum (AddMonoidHom.mk' (computable_pair_computable_function_closure_5_2 · Q) fun a b => add a b Q) P s

theorem pairing_finset_sum_right {κ : Type} (s : Finset κ) (P : MvPolynomial σ R) (a : κ → R) (Q : κ → MvPolynomial σ R) :
    computable_pair_computable_function_closure_5_2 P (∑ j ∈ s, C (a j) * Q j) = ∑ j ∈ s, a j * computable_pair_computable_function_closure_5_2 P (Q j) := by
  simp only [computable_pair_computable_function_closure_5_2, coeff_sum, coeff_C_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem parametrized_family_existence [Fintype σ] (f : σ → MvPolynomial σ R) (i : σ) (Q : MvPolynomial σ R) :
    pderiv i (aeval f Q) = ∑ l, pderiv i (f l) * aeval f (pderiv l Q) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add, pderiv_X, mul_add, Finset.sum_add_distrib,
      Pi.single_apply, apply_ite (aeval f), map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [mul_comm]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)

end ideal_saturation_main_theorems.K.polynomial_pairing

namespace ideal_saturation_main_theorems.K
open polynomial_pairing

theorem factorial_pairing_symmetry_and_nonvanishing_derivation_valuation_framework_2 : factorial_pairing_symmetry_and_nonvanishing_derivation_valuation_framework_3 := by
  refine ⟨fun R σ _ _ M P => ?_, fun σ P h => ne_of_gt (Finset.sum_pos (fun α m => ?_) (support_nonempty.2 h))⟩
  · classical
    induction P using MvPolynomial.induction_on with
    | C a =>
      intro Q
      have : (constantCoeff : MvPolynomial σ R →+* R).comp (aeval fun i => ∑ j, C (M i j) * X j : _ →ₐ[R] _).toRingHom =
        constantCoeff := ringHom_ext (by simp) (by simp)
      rw [aeval_C, algebraMap_eq, C_apply, mono, mono]
      exact congrArg _ (RingHom.congr_fun this Q)
    | add p q hp hq => exact fun Q => by rw [map_add, add, add, hp, hq]
    | mul_X p i hp =>
      intro Q
      have d : ∀ l, pderiv i (∑ j, C (M l j) * X j : MvPolynomial σ R) = C (M l i) := fun l => by
        simp [pderiv_X, Pi.single_apply]
      have := pairing_mul_var_left p (aeval (fun i => ∑ j, C (M i j) * X j) Q) 1 i
      rw [C_1, one_mul, one_mul] at this
      simp only [this, parametrized_family_existence, d, pairing_finset_sum_right, hp, map_mul, aeval_X, Finset.mul_sum, pairing_finset_sum_left, pairing_mul_var_left]
  · rw [mul_assoc]
    exact mul_pos (Finset.prod_pos fun _ _ => Nat.cast_pos.2 (Nat.factorial_pos _)) (mul_self_pos.2 (mem_support_iff.1 m))

end ideal_saturation_main_theorems.K
