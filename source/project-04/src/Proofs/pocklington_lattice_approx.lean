module
public import Proofs.modular_invariant_axioms

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



theorem pocklington_lattice_approximation (hT : axiom_bundle_for_modular_invariant_program) (p : ℕ) [Fact p.Prime] (l : ℕ) (hl : l.Prime)
    (h_witness_48 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) (τ₁ τ₂ : ℍ) (A₁ A₂ : Matrix (Fin 2) (Fin 2) ℤ)
    (hA₁ : A₁.det = l) (hA₂ : A₂.det = l) (hτ₁ : perm_preserves_agreement_sets A₁ τ₁ τ₁) (hτ₂ : perm_preserves_agreement_sets A₂ τ₂ τ₂)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det ≠ 0)
    (h_degree_cond : ψ * A₁.map ((↑) : ℤ → ZMod p) = A₂.map ((↑) : ℤ → ZMod p) * ψ ∨
      (τ₁ = τ₂ ∧ A₁ = A₂ ∧ ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧
        J.trace = 0 ∧ J ≠ 0 ∧ A₁.map ((↑) : ℤ → ZMod p) * J = c • (J * A₁.map ((↑) : ℤ → ZMod p)))) :
    ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, perm_preserves_agreement_sets X₀ τ₁ τ₂ ∧ ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → bounded_matrix_condition_valuation_height_bounds_5 ψ ((k : ℤ) • X₀) := by
  have hns : ∀ (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → ∀ s : ℤ, A ≠ s • 1 := by
    intro A hA s hs
    rw [hs, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hA
    have h2 : (s.natAbs ^ 2 : ℕ) = l := by
      have := congrArg Int.natAbs hA
      rwa [Int.natAbs_pow, Int.natAbs_natCast] at this
    exact Nat.Prime.not_prime_pow le_rfl (h2 ▸ hl)
  rcases h_degree_cond with h | ⟨rfl, rfl, a, c, J, rfl, h_witness_105, -, left_kernel_of_one_minus_eps⟩
  · exact hT.lattice_approx_conj p l h_witness_48 A₁ A₂ hA₁ hA₂ (hns A₁ hA₁) (hns A₂ hA₂) τ₁ τ₂ hτ₁ hτ₂ _ hψ h
  · by_cases hc : c = 1
    · subst hc
      rw [one_smul] at left_kernel_of_one_minus_eps
      refine hT.lattice_approx_conj p l h_witness_48 A₁ A₁ hA₁ hA₁ (hns A₁ hA₁) (hns A₁ hA₁) τ₁ τ₁ hτ₁ hτ₁ _ hψ ?_
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, left_kernel_of_one_minus_eps]
    · exact ⟨_, hT.trace_zero_conj_prop p l h_witness_48 A₁ hA₁ (hns A₁ hA₁) τ₁ hτ₁ J c h_witness_105 hc left_kernel_of_one_minus_eps a⟩

end valuation_height_bounds_4
