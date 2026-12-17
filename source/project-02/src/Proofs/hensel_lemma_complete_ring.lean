import Mathlib

noncomputable section

open Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hensel_laurent_derivatives.hensel_lemma_complete_ring

theorem hensel_lemma_hensel_lemma_complete_ring {A : Type} [CommRing A] (I : Ideal A) [IsAdicComplete I A] (f : A[X]) (a₀ : A)
    (h₁ : f.eval a₀ ∈ I) (h₂ : IsUnit (f.derivative.eval a₀)) : ∃ a, f.IsRoot a ∧ a - a₀ ∈ I := by
  have h_deriv_is_unit : ∀ b, b - a₀ ∈ I → IsUnit (f.derivative.eval b) := by
    intro b hb
    obtain ⟨u, hu⟩ := h₂
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub b a₀ f.derivative
    have delta_bound_hypothesis : f.derivative.eval b - f.derivative.eval a₀ ∈ Ideal.jacobson (⊥ : Ideal A) :=
      IsAdicComplete.le_jacobson_bot I (hq ▸ I.mul_mem_right q hb)
    have hsplit : (u : A) * ((f.derivative.eval b - f.derivative.eval a₀) * ↑u⁻¹ + 1) =
        f.derivative.eval b := by
      rw [← hu]
      linear_combination (f.derivative.eval b - ↑u) * u.mul_inv
    exact hsplit ▸ u.isUnit.mul (Ideal.mem_jacobson_bot.mp delta_bound_hypothesis _)
  set power_sum_newton_identity : A → A := fun b => b - f.eval b * Ring.inverse (f.derivative.eval b) with h_newton_def
  have move : ∀ b, power_sum_newton_identity b - b = -(f.eval b * Ring.inverse (f.derivative.eval b)) := fun b => by
    rw [h_newton_def]; ring
  have lift_preserves_val_reduction : ∀ (n : ℕ) (b : A), b - a₀ ∈ I → f.eval b ∈ I ^ (n + 1) →
      power_sum_newton_identity b - b ∈ I ^ (n + 1) ∧ f.eval (power_sum_newton_identity b) ∈ I ^ (n + 2) := by
    intro n b hb hfb
    have reduce_polynomial_identity_to_S : power_sum_newton_identity b - b ∈ I ^ (n + 1) := move b ▸ (Ideal.neg_mem_iff _).mpr (Ideal.mul_mem_right _ _ hfb)
    refine ⟨reduce_polynomial_identity_to_S, ?_⟩
    obtain ⟨r, hr⟩ := Polynomial.binomExpansion f b (power_sum_newton_identity b - b)
    have h_linear_map_2 : f.eval b + f.derivative.eval b * (power_sum_newton_identity b - b) = 0 := by
      rw [move, mul_neg, mul_left_comm, Ring.mul_inverse_cancel _ (h_deriv_is_unit b hb), mul_one,
        add_neg_cancel]
    rw [add_sub_cancel, h_linear_map_2, zero_add] at hr
    rw [hr]
    have hsq : (power_sum_newton_identity b - b) ^ 2 ∈ I ^ ((n + 1) * 2) := pow_mul I (n + 1) 2 ▸ Ideal.pow_mem_pow reduce_polynomial_identity_to_S 2
    exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) hsq)
  set seq : ℕ → A := fun n => power_sum_newton_identity^[n] a₀ with hseq
  have h_seq_recurrence : ∀ n, seq (n + 1) = power_sum_newton_identity (seq n) := fun n => Function.iterate_succ_apply' power_sum_newton_identity n a₀
  have height_one_set : ∀ n, seq n - a₀ ∈ I ∧ f.eval (seq n) ∈ I ^ (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [hseq], by simpa [hseq] using h₁⟩
    | succ n ih =>
      obtain ⟨homogeneous_component_preserved_under_move, complex_sign_to_zmod2⟩ := lift_preserves_val_reduction n (seq n) ih.1 ih.2
      rw [h_seq_recurrence]
      refine ⟨?_, complex_sign_to_zmod2⟩
      have hsum : power_sum_newton_identity (seq n) - a₀ = (power_sum_newton_identity (seq n) - seq n) + (seq n - a₀) := by ring
      exact hsum ▸ I.add_mem (Ideal.pow_le_self n.succ_ne_zero homogeneous_component_preserved_under_move) ih.1
  have ideal_pow_eq : ∀ m : ℕ, (I ^ m • ⊤ : Submodule A A) = I ^ m := fun m => by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have convolution_sum_bound : ∀ {m n : ℕ}, m ≤ n → seq m ≡ seq n [SMOD (I ^ m • ⊤ : Submodule A A)] := by
    intro m n hmn
    rw [SModEq.sub_mem, ideal_pow_eq]
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ k main_conjunction_third_group_holds ih =>
      have hdiff : seq m - seq (k + 1) = (seq m - seq k) - (power_sum_newton_identity (seq k) - seq k) := by
        rw [h_seq_recurrence]; ring
      rw [hdiff]
      exact Ideal.sub_mem _ ih (Ideal.pow_le_pow_right (by omega)
        (lift_preserves_val_reduction k (seq k) (height_one_set k).1 (height_one_set k).2).1)
  obtain ⟨a, ha⟩ := IsPrecomplete.prec' seq convolution_sum_bound
  have close : ∀ n, seq n - a ∈ I ^ n := fun n => by
    have := ha n
    rwa [SModEq.sub_mem, ideal_pow_eq] at this
  refine ⟨a, ?_, ?_⟩
  · refine IsHausdorff.haus' (I := I) (f.eval a) fun n => ?_
    rw [SModEq.sub_mem, sub_zero, ideal_pow_eq]
    obtain ⟨q, hq⟩ := Polynomial.sub_dvd_eval_sub (seq n) a f
    have h_integrable_9 : f.eval a = f.eval (seq n) - (seq n - a) * q := by rw [← hq]; ring
    rw [h_integrable_9]
    exact Ideal.sub_mem _ (Ideal.pow_le_pow_right (by omega) (height_one_set n).2)
      (Ideal.mul_mem_right _ _ (close n))
  · have hsum : a - a₀ = (seq 1 - a₀) - (seq 1 - a) := by ring
    rw [hsum]
    exact I.sub_mem (height_one_set 1).1 (by simpa using close 1)

theorem aeval_pderiv_commute {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (G : MvPolynomial σ R) (v : σ → A) (k : σ) :
    derivative (MvPolynomial.aeval (fun j => if j = k then X else C (v j)) G) =
      MvPolynomial.aeval (fun j => if j = k then X else C (v j)) (MvPolynomial.pderiv k G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, derivative_mul, hp, Derivation.leibniz, MvPolynomial.pderiv_X]
    by_cases h : n = k
    · subst h
      simp
      ring
    · simp [h, mul_comm]

theorem aeval_eval_substitute_variable {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (G : MvPolynomial σ R) (v : σ → A) (k : σ) (a : A) :
    (MvPolynomial.aeval (fun j => if j = k then X else C (v j)) G).eval a =
      MvPolynomial.aeval (Function.update v k a) G := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [map_mul, eval_mul, hp, map_mul]
    by_cases h : n = k
    · subst h
      simp
    · simp [h]

theorem hahn_series_root_uniqueness {R A σ : Type} [CommRing R] [CommRing A] [Algebra R A] [DecidableEq σ]
    (G : MvPolynomial σ R) (v w : σ → A) (k : σ) (hvw : ∀ j ≠ k, v j = w j)
    (frame_derivative_formula : MvPolynomial.aeval v G = 0) (hw : MvPolynomial.aeval w G = 0)
    (hu : IsUnit (MvPolynomial.aeval v (MvPolynomial.pderiv k G)))
    (hd : w k - v k ∈ Ideal.jacobson (⊥ : Ideal A)) : v = w := by
  set f := MvPolynomial.aeval (fun j => if j = k then X else C (v j)) G with hf
  have hw' : w = Function.update v k (w k) := by
    funext j
    by_cases h : j = k
    · subst h; simp
    · rw [Function.update_of_ne h, hvw j h]
  obtain ⟨c, hc⟩ := binomExpansion f (v k) (w k - v k)
  rw [add_sub_cancel, hf, aeval_eval_substitute_variable, aeval_eval_substitute_variable, ← hw', hw, Function.update_eq_self,
    frame_derivative_formula, ← hf, aeval_pderiv_commute, aeval_eval_substitute_variable, Function.update_eq_self, zero_add] at hc
  obtain ⟨u, hu'⟩ := hu
  have hunit : IsUnit (MvPolynomial.aeval v (MvPolynomial.pderiv k G) + c * (w k - v k)) := by
    have h1 := (Ideal.mem_jacobson_bot.mp hd) (↑u⁻¹ * c)
    have : MvPolynomial.aeval v (MvPolynomial.pderiv k G) + c * (w k - v k) =
        ↑u * ((w k - v k) * (↑u⁻¹ * c) + 1) := by
      rw [← hu']
      rw [mul_add, mul_one, ← mul_assoc, mul_comm (↑u : A) (w k - v k), mul_assoc, ← mul_assoc (↑u : A),
        Units.mul_inv, one_mul]
      ring
    rw [this]
    exact u.isUnit.mul h1
  have house_zero_eq_zero_house_function_and_theta_polynomials : (w k - v k) = 0 := by
    have : (MvPolynomial.aeval v (MvPolynomial.pderiv k G) + c * (w k - v k)) * (w k - v k) = 0 := by
      linear_combination -hc
    exact (hunit.mul_right_eq_zero).mp this
  rw [hw']
  funext j
  by_cases h : j = k
  · subst h; simp only [Function.update_self]; exact (sub_eq_zero.mp house_zero_eq_zero_house_function_and_theta_polynomials).symm
  · rw [Function.update_of_ne h, hvw j h]

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hensel_laurent_derivatives.hensel_lemma_complete_ring
