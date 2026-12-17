module
public import Proofs.matrix_quadratic_relation
public import Proofs.hom_space_cyclic_module

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma scalar_mul_homogeneity_j_invariant_torsion (k : ℤ) (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    determinant_over_linear_form (k • X) τ = k * determinant_over_linear_form X τ := by
  unfold determinant_over_linear_form
  rw [Matrix.det_smul]
  simp only [Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow]
  rw [show (k : ℂ) * X 1 0 * τ + k * X 1 1 = k * (X 1 0 * τ + X 1 1) by ring, mul_div_mul_comm, sq,
    mul_self_div_self]

private lemma scalar_mul_preserves_matrix_condition {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : perm_preserves_agreement_sets X τ₁ τ₂) {k : ℤ}
    (hk : k ≠ 0) : perm_preserves_agreement_sets (k • X) τ₁ τ₂ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (by positivity) hX.1
  · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
    linear_combination (k : ℂ) * hX.2

private lemma identity_relates_same_tau (τ : ℍ) : perm_preserves_agreement_sets 1 τ τ :=
  ⟨by simp, by simp⟩

theorem unique_minimal_matrix_relation {τ₁ τ₂ : ℍ}
    (preservation : ∀ α : ℂ, (∀ ω ∈ (period_pair_from_tau τ₁).lattice, α * ω ∈ (period_pair_from_tau τ₁).lattice) → ∃ n : ℤ, α = n)
    (h : ∃ X, perm_preserves_agreement_sets X τ₁ τ₂) :
    ∃ X₀, perm_preserves_agreement_sets X₀ τ₁ τ₂ ∧ ∀ X, perm_preserves_agreement_sets X τ₁ τ₂ → ∃ k : ℤ, X = k • X₀ := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨β₀, hβ₀, h_beta_nonzero, hgen⟩ := homomorphism_space_is_cyclic preservation
    (in_coset hX) (nonzero_j_invariant_torsion hX)
  obtain ⟨X₀, h_x_nonneg, hμ₀⟩ := existence_of_matrix_for_target hβ₀ h_beta_nonzero
  refine ⟨X₀, h_x_nonneg, fun Y hY ↦ ?_⟩
  obtain ⟨k, hk⟩ := hgen _ (in_coset hY)
  have transition_matrix_existence : k ≠ 0 := by
    rintro rfl
    exact nonzero_j_invariant_torsion hY (by simpa using hk)
  refine ⟨k, matrix_uniqueness_by hY (scalar_mul_preserves_matrix_condition h_x_nonneg transition_matrix_existence) ?_⟩
  rw [scalar_mul_homogeneity_j_invariant_torsion, hμ₀, hk]

theorem self_relation_implies_scalar_identity {τ : ℍ}
    (preservation : ∀ α : ℂ, (∀ ω ∈ (period_pair_from_tau τ).lattice, α * ω ∈ (period_pair_from_tau τ).lattice) → ∃ n : ℤ, α = n)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : perm_preserves_agreement_sets X τ τ) : ∃ c : ℤ, X = c • 1 := by
  obtain ⟨c, hc⟩ := preservation _ (in_coset hX)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact nonzero_j_invariant_torsion hX (by simpa using hc)
  refine ⟨c, matrix_uniqueness_by hX (scalar_mul_preserves_matrix_condition (identity_relates_same_tau τ) hc0) ?_⟩
  rw [scalar_mul_homogeneity_j_invariant_torsion, hc]
  simp [determinant_over_linear_form]

end valuation_height_bounds_4.entropy_structure
