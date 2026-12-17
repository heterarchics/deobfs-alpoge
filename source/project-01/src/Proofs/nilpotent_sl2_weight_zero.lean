import Mathlib

set_option autoImplicit false

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem index_type_option.index_type_constructor {A : Type} [Ring A] [Algebra ℂ A] {L Λ h X : A} {m : ℕ} (s1 : L * Λ - Λ * L = h) (s2 : h * Λ - Λ * h = (-2 : ℂ) • Λ) (main_theorem_chain_2_main_implication_chains : IsNilpotent Λ) (c : Commute L X)
    (w : h * X - X * h = -((m : ℂ) + 1) • X) : X = 0 := by
  obtain ⟨Y, N, residual_vector, st, z⟩ : ∃ (Y : ℕ → A) (N : ℕ), Y 0 = X ∧ (∀ k, Y (k + 1) = Λ * Y k - Y k * Λ) ∧ Y N = 0 := by
    obtain ⟨N, e⟩ := (LinearMap.commute_mulLeft_right (R := ℂ) Λ Λ).isNilpotent_sub ((LinearMap.isNilpotent_mulLeft_iff ℂ Λ).2 main_theorem_chain_2_main_implication_chains) ((LinearMap.isNilpotent_mulRight_iff ℂ Λ).2 main_theorem_chain_2_main_implication_chains)
    exact ⟨fun k => ((LinearMap.mulLeft ℂ Λ - LinearMap.mulRight ℂ Λ) ^ k) X, N, rfl, fun k => LinearMap.congr_fun (pow_succ' (LinearMap.mulLeft ℂ Λ - LinearMap.mulRight ℂ Λ) k) X, LinearMap.congr_fun e X⟩
  have i : ∀ T Z : A, T * (Λ * Z - Z * Λ) - (Λ * Z - Z * Λ) * T = (T * Λ - Λ * T) * Z - Z * (T * Λ - Λ * T) + (Λ * (T * Z - Z * T) - (T * Z - Z * T) * Λ) := fun T Z => by noncomm_ring
  have a : ∀ k : ℕ, h * Y k - Y k * h = -((m : ℂ) + 1 + 2 * k) • Y k := fun k => by
    induction k with
    | zero => rw [residual_vector, Nat.cast_zero, mul_zero, add_zero]; exact w
    | succ k ih =>
      rw [st, i, ih, s2, Nat.cast_succ]
      simp only [smul_mul_assoc, mul_smul_comm]
      module
  have b : ∀ k : ℕ, L * Y (k + 1) - Y (k + 1) * L = -(((k + 1) * (m + k + 1) : ℕ) : ℂ) • Y k := fun k => by
    induction k with
    | zero => rw [st, i, s1, a, residual_vector, c.eq, sub_self]; simp
    | succ k ih =>
      rw [st (k + 1), i, s1, a, ih, smul_mul_assoc, mul_smul_comm, ← smul_sub, ← st, ← add_smul]
      congr 1
      push_cast
      ring
  induction N with
  | zero => exact residual_vector.symm.trans z
  | succ N ih =>
    have := b N
    rw [z, mul_zero, zero_mul, sub_self] at this
    exact ih ((smul_eq_zero.1 this.symm).resolve_left (neg_ne_zero.2 (Nat.cast_ne_zero.2 (by positivity))))

end ideal_saturation_main_theorems.spectral_sl2_analytic
