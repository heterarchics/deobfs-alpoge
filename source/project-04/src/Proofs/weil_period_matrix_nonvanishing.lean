module
public import Proofs.galois_torsion_weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem integer_matrix_scalar_if_diagonalizable {F : Type} [Field F] (W : WeierstrassCurve F) (σ₀ : F →+* ℂ)
    (h : has_complex_multiplication W σ₀) (Λ : PeriodPair) (hΛ : period_pair_matches_invariants (W.map σ₀) Λ) (τ : ℍ)
    (hτ : (τ : ℂ) = Λ.ω₁ / Λ.ω₂) (X : Matrix (Fin 2) (Fin 2) ℤ) (hX : perm_preserves_agreement_sets X τ τ) :
    ∃ k : ℤ, X = k • 1 := by
  obtain ⟨-, hc⟩ := hX
  have hω₂ : Λ.ω₂ ≠ 0 := by
    have := Λ.indep.ne_zero 1
    simpa using this
  have h₁ : Λ.ω₁ = (τ : ℂ) * Λ.ω₂ := by rw [hτ]; field_simp
  have hmul : ∀ ω ∈ Λ.lattice, ((X 1 0 : ℂ) * τ + X 1 1) * ω ∈ Λ.lattice := by
    intro ω hω
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
    refine PeriodPair.mem_lattice.mpr ⟨m * X 0 0 + n * X 1 0, m * X 0 1 + n * X 1 1, ?_⟩
    rw [h₁]
    push_cast
    linear_combination ((m : ℂ) * Λ.ω₂) * hc
  obtain ⟨k, hk⟩ := h Λ hΛ _ hmul
  have hasFDeriv_im_of_hasDerivAt := τ.im_pos
  have hc0 : X 1 0 = 0 := by
    have := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      UpperHalfPlane.coe_im, zero_mul, add_zero] at this
    have h' : (X 1 0 : ℝ) = 0 := by
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' hasFDeriv_im_of_hasDerivAt.ne'
    exact_mod_cast h'
  rw [hc0] at hk hc
  have hd : X 1 1 = k := by
    simp only [Int.cast_zero, zero_mul, zero_add] at hk
    exact_mod_cast hk
  rw [hd] at hc
  simp only [Int.cast_zero, zero_mul, zero_add] at hc
  have ha : X 0 0 = k := by
    have := congrArg Complex.im hc
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      UpperHalfPlane.coe_im, zero_mul, add_zero] at this
    have h' : (X 0 0 : ℝ) = k := mul_right_cancel₀ hasFDeriv_im_of_hasDerivAt.ne' this
    exact_mod_cast h'
  rw [ha] at hc
  have hb : X 0 1 = 0 := by
    have h' : (X 0 1 : ℂ) = 0 := by linear_combination hc
    exact_mod_cast h'
  refine ⟨k, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hb, hc0, hd]

theorem nonvanishing_of_R_at_psi {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : kohnen_structure t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (pred_trace : ψ.trace ≠ 0)
    (hns : ∀ s : ZMod p, ψ ≠ s • 1) (τ : ℍ)
    (hτ : ∀ X : Matrix (Fin 2) (Fin 2) ℤ, perm_preserves_agreement_sets X τ τ → ∃ k : ℤ, X = k • 1) : R ψ τ τ ≠ 0 := by
  refine hR.ne_zero ψ τ τ hψ fun X hX hM => ?_
  obtain ⟨k, rfl⟩ := hτ X hX
  have height_invariance_under_field_embedding : (k • (1 : Matrix (Fin 2) (Fin 2) ℤ)).map ((↑) : ℤ → ZMod p) =
      (k : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hk : (k : ZMod p) = 0 := by
    rw [ideal_supported_on_set, height_invariance_under_field_embedding] at hM
    rcases hM with h | ⟨s, hs⟩
    · rw [smul_mul_assoc, one_mul, trace_smul, smul_eq_mul] at h
      rcases mul_eq_zero.mp h with h | h
      · exact h
      · refine absurd ?_ pred_trace
        rw [trace_fin_two]
        rw [adjugate_fin_two, trace_fin_two] at h
        simpa [add_comm] using h
    · by_contra transition_matrix_existence
      have hs0 : s ≠ 0 := by
        rintro rfl
        have := congrFun (congrFun hs 0) 0
        simp at this
        exact transition_matrix_existence this
      refine hns (s⁻¹ * k) ?_
      rw [mul_smul, hs, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  obtain ⟨k', rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hk
  exact ⟨k', 1, by simp⟩

end valuation_height_bounds_4
