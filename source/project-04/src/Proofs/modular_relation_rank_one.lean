module
public import Proofs.torsion_bound_weierstrass

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

theorem rank_one_implies_modular_relation {τ₁ τ₂ : ℍ} {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    {φ : Matrix (Fin 2) (Fin 2) (ZMod p)} (h_x_nonneg : ∀ X, perm_preserves_agreement_sets X τ₁ τ₂ → ∃ k : ℤ, X = k • X₀)
    (hY : (X₀.map ((↑) : ℤ → ZMod p)).det ≠ 0) (pred_trace : φ.trace ≠ 0) (hφ : ¬ is_scalar_matrix φ) :
    modular_matrix_vanishing (X₀.map ((↑) : ℤ → ZMod p) * φ) τ₁ τ₂ := by
  intro X hX hM
  obtain ⟨k, rfl⟩ := h_x_nonneg X hX
  set Y := X₀.map ((↑) : ℤ → ZMod p) with h_y_def_4
  have height_invariance_under_field_embedding : (k • X₀).map ((↑) : ℤ → ZMod p) = (k : ZMod p) • Y := by
    ext i j
    simp only [Y, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  unfold ideal_supported_on_set at hM
  rw [height_invariance_under_field_embedding] at hM ⊢
  suffices hk : (k : ZMod p) = 0 by simp [hk]
  rcases hM with h | ⟨c, hc⟩
  · have htrace : ((k : ZMod p) • Y * (Y * φ).adjugate).trace = (k : ZMod p) * Y.det * φ.trace := by
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, adjugate_fin_two]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [htrace] at h
    rcases mul_eq_zero.mp h with h | h
    · exact (mul_eq_zero.mp h).resolve_right hY
    · exact absurd h pred_trace
  · have hadj := congrArg (fun M => Y.adjugate * M) hc
    simp only [Matrix.mul_smul, ← Matrix.mul_assoc, adjugate_mul, smul_smul] at hadj
    rw [smul_mul_assoc, Matrix.one_mul, smul_smul] at hadj
    by_cases hc0 : c = 0
    · rw [hc0, zero_mul, zero_smul] at hadj
      have h1 := congrArg (fun M => M 0 0) hadj
      simp at h1
      exact h1.resolve_right hY
    · exfalso
      apply hφ
      refine ⟨(k : ZMod p) / c, ?_⟩
      have kernel_nonzero : c * Y.det ≠ 0 := mul_ne_zero hc0 hY
      calc φ = ((c * Y.det)⁻¹ * (c * Y.det)) • φ := by rw [inv_mul_cancel₀ kernel_nonzero, one_smul]
        _ = (c * Y.det)⁻¹ • ((k : ZMod p) * Y.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
          rw [← smul_smul, ← hadj]
        _ = ((k : ZMod p) / c) • 1 := by
          rw [smul_smul]
          congr 1
          field_simp

theorem no_relation_implies_modular_relation {τ₁ τ₂ : ℍ} (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ X, ¬ perm_preserves_agreement_sets X τ₁ τ₂) : modular_matrix_vanishing ψ τ₁ τ₂ := by
  intro X hX
  exact absurd hX (h X)

end valuation_height_bounds_4.entropy_structure
