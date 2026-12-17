module
public import Proofs.prime_ideal_factorization

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.prime_ideal_derivations

open MvPolynomial Module Fintype

variable {κ σ L : Type} [Fintype κ] [Field L]

def directional_derivative_eval_prime_ideal_derivations (φ : MvPolynomial κ ℚ →+* L) (v : κ → L) (p : MvPolynomial κ ℚ) : L :=
  ∑ j, φ (pderiv j p) * v j

variable (φ : MvPolynomial κ ℚ →+* L) (v : κ → L)

theorem directional_derivative_additive_prime_ideal_derivations (p r : MvPolynomial κ ℚ) :
    directional_derivative_eval_prime_ideal_derivations φ v (p + r) = directional_derivative_eval_prime_ideal_derivations φ v p + directional_derivative_eval_prime_ideal_derivations φ v r := by
  simp only [directional_derivative_eval_prime_ideal_derivations, map_add, add_mul, Finset.sum_add_distrib]

theorem directional_derivative_subtractive_prime_ideal_derivations (p r : MvPolynomial κ ℚ) :
    directional_derivative_eval_prime_ideal_derivations φ v (p - r) = directional_derivative_eval_prime_ideal_derivations φ v p - directional_derivative_eval_prime_ideal_derivations φ v r := by
  simp only [directional_derivative_eval_prime_ideal_derivations, map_sub, sub_mul, Finset.sum_sub_distrib]

theorem derivation_mul_rule (p r : MvPolynomial κ ℚ) :
    directional_derivative_eval_prime_ideal_derivations φ v (p * r) = φ p * directional_derivative_eval_prime_ideal_derivations φ v r + φ r * directional_derivative_eval_prime_ideal_derivations φ v p := by
  simp only [directional_derivative_eval_prime_ideal_derivations, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem derivation_const_rule (c : ℚ) : directional_derivative_eval_prime_ideal_derivations φ v (C c) = 0 := by
  simp [directional_derivative_eval_prime_ideal_derivations]

theorem derivation_one_eq_zero_prime_ideal_derivations : directional_derivative_eval_prime_ideal_derivations φ v 1 = 0 := by
  simp [directional_derivative_eval_prime_ideal_derivations]

theorem derivation_variable_rule [DecidableEq κ] (k : κ) : directional_derivative_eval_prime_ideal_derivations φ v (X k) = v k := by
  rw [directional_derivative_eval_prime_ideal_derivations, Finset.sum_eq_single k]
  · simp [pderiv_X_self]
  · intro j _ hj
    simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj]
  · simp

theorem derivation_pow_rule (p : MvPolynomial κ ℚ) (n : ℕ) :
    directional_derivative_eval_prime_ideal_derivations φ v (p ^ n) = n * φ p ^ (n - 1) * directional_derivative_eval_prime_ideal_derivations φ v p := by
  induction n with
  | zero => simp [derivation_one_eq_zero_prime_ideal_derivations]
  | succ n ih =>
    rw [pow_succ, derivation_mul_rule, ih]
    rcases n with _ | n
    · simp
    · simp only [map_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem derivation_vanishes_on_ideal_subset {q : Ideal (MvPolynomial κ ℚ)} (hφ : ∀ x, φ x = 0 ↔ x ∈ q)
    (s : Set (MvPolynomial κ ℚ)) (hs : ∀ g ∈ s, directional_derivative_eval_prime_ideal_derivations φ v g = 0) (hsq : Ideal.span s ≤ q)
    {a : MvPolynomial κ ℚ} (ha : a ∈ Ideal.span s) : directional_derivative_eval_prime_ideal_derivations φ v a = 0 := by
  induction ha using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp [directional_derivative_eval_prime_ideal_derivations]
  | add x y _ _ hx hy => rw [directional_derivative_additive_prime_ideal_derivations, hx, hy, add_zero]
  | smul c x hxm hx =>
    rw [smul_eq_mul, derivation_mul_rule, hx, (hφ x).2 (hsq hxm)]
    ring

theorem derivation_rename_formula [Fintype σ] [DecidableEq σ] [DecidableEq κ] (t : σ → κ) (g : MvPolynomial σ ℚ) :
    directional_derivative_eval_prime_ideal_derivations φ v (rename t g) = ∑ j, φ (rename t (pderiv j g)) * v (t j) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [derivation_const_rule]
  | add p r hp hr =>
    simp only [map_add, directional_derivative_additive_prime_ideal_derivations, hp, hr, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    rw [map_mul, rename_X, derivation_mul_rule, derivation_variable_rule, hp]
    have h1 : ∑ j, φ (rename t p) * φ (rename t (pderiv j (X i))) * v (t j) = φ (rename t p) * v (t i) := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [pderiv_X, Pi.single_apply, hj, Ne.symm hj])
        (by simp)]
      simp
    rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul,
      rename_X]
    ring

theorem eval_map_ring_hom_commute {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (ρ : A →+* B) (ψ : B →+* C)
    (G : Polynomial A) (x : B) : ψ ((G.map ρ).eval x) = (G.map (ψ.comp ρ)).eval (ψ x) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]

theorem derivation_eval_map_formula (ρ : MvPolynomial σ ℚ →+* MvPolynomial κ ℚ)
    (hρ : ∀ g, directional_derivative_eval_prime_ideal_derivations φ v (ρ g) = 0) (x : MvPolynomial κ ℚ) (G : Polynomial (MvPolynomial σ ℚ)) :
    directional_derivative_eval_prime_ideal_derivations φ v ((G.map ρ).eval x) = φ ((G.map ρ).derivative.eval x) * directional_derivative_eval_prime_ideal_derivations φ v x := by
  induction G using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Polynomial.derivative_add, directional_derivative_additive_prime_ideal_derivations, hp, hr,
      map_add, add_mul]
  | monomial n c =>
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.derivative_monomial,
      derivation_mul_rule, derivation_pow_rule, hρ, map_mul, map_pow, map_natCast]
    ring

theorem exists_factor_nonvanishing_derivative {A : Type} [CommRing A] [CharZero L] (ψ : A →+* L) (x : L) (G : Polynomial A)
    (hG : G.map ψ ≠ 0) (hx : (G.map ψ).eval x = 0) :
    ∃ H : Polynomial A, (H.map ψ).eval x = 0 ∧ (H.derivative.map ψ).eval x ≠ 0 := by
  obtain ⟨d, hd⟩ : ∃ d, (G.map ψ).natDegree = d := ⟨_, rfl⟩
  induction d using Nat.strong_induction_on generalizing G with
  | _ d ih =>
    by_cases h0 : (G.derivative.map ψ).eval x = 0
    · have total_coeff_degree : (G.map ψ).natDegree ≠ 0 := by
        intro h
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, Polynomial.eval_C] at hx
        apply hG
        rw [Polynomial.eq_C_of_natDegree_eq_zero h, hx, map_zero]
      have kernel_nonzero : G.derivative.map ψ ≠ 0 := by
        rw [← Polynomial.derivative_map]
        exact fun h => total_coeff_degree (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
      have hlt : (G.derivative.map ψ).natDegree < d := by
        rw [← Polynomial.derivative_map, ← hd]
        exact Polynomial.natDegree_derivative_lt total_coeff_degree
      exact ih _ hlt G.derivative kernel_nonzero h0 rfl
    · exact ⟨G, hx, h0⟩

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.prime_ideal_derivations
