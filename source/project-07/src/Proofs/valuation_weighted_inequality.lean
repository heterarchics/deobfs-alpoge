module
public import Proofs.modular_invariant_axioms
public import Proofs.valuation_power_of_two

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem valuation_weighted_inequality_valuation_height_bounds_5 (h_smul_collinear : valuation_root_bound_valuation_height_bounds_5) {M : Type} [Field M] [NumberField M]
    (w' : HeightOneSpectrum (𝓞 M)) (μ : ℕ) (x₀ x : Fin 2 → M)
    (Q : Polynomial (MvPolynomial (Fin 2) M)) (y : M) (hQ : Q.Monic)
    (hint : ∀ k, w'.valuation M (x₀ k) ≤ 1 ∧ w'.valuation M (x k) ≤ 1)
    (hcoeff : ∀ i (s : Fin 2 →₀ ℕ), w'.valuation M ((MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff s) ≤ 1)
    (ideal_restriction_norm_bound : ∀ i (s : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff s ≠ 0 →
        (Q.natDegree - i) * μ ≤ s 0 + s 1)
    (bounded_integral_power_and_root : (Q.map (MvPolynomial.eval x)).eval y = 0) (ϖ : M) (hϖ : ϖ ≠ 0)
    (h_approx_bound_6 : ∀ k, w'.valuation M ((x k - x₀ k) ^ 2) ≤ w'.valuation M ϖ) (hy : y ≠ 0) :
    (μ : ℝ) * valuation_log_at w' ϖ ≤ 2 * valuation_log_at w' y := by
  set f : WithZero (Multiplicative ℤ) →*₀ NNReal := WithZeroMulInt.toNNReal (e := 2) two_ne_zero
  have hf : Monotone f := (WithZeroMulInt.toNNReal_strictMono (e := 2) one_lt_two).monotone
  set v : Valuation M NNReal := (w'.valuation M).map f hf
  have boolean_component_weight : ∀ a : M, v a = f (w'.valuation M a) := fun _ => rfl
  have padic_val_bound : ∀ a : M, w'.valuation M a ≤ 1 → v a ≤ 1 := fun a ha => by
    rw [boolean_component_weight, ← map_one f]; exact hf ha
  have cl_plus_aj_bound := h_smul_collinear M v μ (fun _ => 1) x₀ x Q y (fun _ => one_pos) hQ
    (fun k => ⟨padic_val_bound _ (hint k).1, padic_val_bound _ (hint k).2⟩) (fun i s => padic_val_bound _ (hcoeff i s))
    (fun i s hs => by simpa using ideal_restriction_norm_bound i s hs) bounded_integral_power_and_root
  simp only [Nat.cast_one, div_one, NNReal.rpow_one] at cl_plus_aj_bound
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := fun k => v (x k - x₀ k))
  rw [← hk₀] at cl_plus_aj_bound
  have hd : v (x k₀ - x₀ k₀) ^ 2 ≤ v ϖ := by
    rw [← map_pow, boolean_component_weight, boolean_component_weight]; exact hf (h_approx_bound_6 k₀)
  have hsq : v y ^ 2 ≤ v ϖ ^ μ :=
    calc v y ^ 2 ≤ (v (x k₀ - x₀ k₀) ^ μ) ^ 2 := pow_le_pow_left₀ (by positivity) cl_plus_aj_bound 2
      _ = (v (x k₀ - x₀ k₀) ^ 2) ^ μ := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ v ϖ ^ μ := pow_le_pow_left₀ (by positivity) hd μ
  have hR : ((v y : ℝ)) ^ 2 ≤ ((v ϖ : ℝ)) ^ μ := by exact_mod_cast hsq
  rw [boolean_component_weight, boolean_component_weight, valuation_as_power_of_two w' y hy, valuation_as_power_of_two w' ϖ hϖ,
    ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
    zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)] at hR
  have morphism_evaluation_at_points : (μ : ℤ) * valuation_log_at w' ϖ ≤ 2 * valuation_log_at w' y := by push_cast at hR; linarith
  exact_mod_cast morphism_evaluation_at_points

end valuation_height_bounds_4
