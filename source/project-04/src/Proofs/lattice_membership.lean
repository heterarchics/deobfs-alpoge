module
public import Proofs.j_invariant_torsion_2

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem upper_half_plane_int_linear_independence (τ : ℍ) {m k m' k' : ℤ} :
    (m : ℂ) + k * τ = m' + k' * τ ↔ m = m' ∧ k = k' := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, coe_im,
    coe_re, zero_mul, zero_add, add_zero] at hasFDeriv_im_of_hasDerivAt
  have hk : k = k' := by exact_mod_cast mul_right_cancel₀ τ.im_pos.ne' hasFDeriv_im_of_hasDerivAt
  subst hk
  exact ⟨by exact_mod_cast add_right_cancel h, rfl⟩

theorem standard_lattice_mem_iff {τ : ℍ} {ω : ℂ} :
    ω ∈ (period_pair_from_tau τ).lattice ↔ ∃ m k : ℤ, ω = m + k * τ := by
  rw [PeriodPair.mem_lattice]
  exact ⟨fun ⟨m, k, h⟩ ↦ ⟨m, k, by rw [← h]; simp [period_pair_from_tau]⟩,
    fun ⟨m, k, h⟩ ↦ ⟨m, k, by rw [h]; simp [period_pair_from_tau]⟩⟩

theorem scaled_standard_lattice_mem_iff {Λ : PeriodPair} {c : ℂ} {τ : ℍ}
    (hΛ : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (period_pair_from_tau τ).lattice, z = c * ω) (z : ℂ) :
    z ∈ Λ.lattice ↔ ∃ m k : ℤ, z = c * (m + k * τ) := by
  rw [hΛ]
  constructor
  · rintro ⟨ω, hω, rfl⟩
    obtain ⟨m, k, rfl⟩ := standard_lattice_mem_iff.mp hω
    exact ⟨m, k, rfl⟩
  · rintro ⟨m, k, rfl⟩
    exact ⟨_, standard_lattice_mem_iff.mpr ⟨m, k, rfl⟩, rfl⟩

theorem matrix_action_decomposition_j_invariant_torsion {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : perm_preserves_agreement_sets X τ₁ τ₂) :
    determinant_over_linear_form X τ₁ = X 0 0 - X 1 0 * τ₂ ∧ determinant_over_linear_form X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  have hD : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := fun hD ↦
    nonzero_j_invariant_torsion hX (by rw [determinant_over_linear_form, hD, div_zero])
  have det_bound_divisibility : (X.det : ℂ) = X 0 0 * X 1 1 - X 0 1 * X 1 0 := by
    rw [det_fin_two]
    push_cast
    ring
  have h := hX.2
  constructor
  · rw [determinant_over_linear_form, div_eq_iff hD, det_bound_divisibility]
    linear_combination (-(X 1 0 : ℂ)) * h
  · rw [determinant_over_linear_form, div_mul_eq_mul_div, div_eq_iff hD, det_bound_divisibility]
    linear_combination (X 1 1 : ℂ) * h

theorem matrix_action_scalar_mul (k : ℤ) (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    determinant_over_linear_form (k • X) τ = k * determinant_over_linear_form X τ := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [determinant_over_linear_form]
  have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  simp only [determinant_over_linear_form, det_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul,
    Int.cast_mul, Int.cast_pow]
  rw [show (k : ℂ) * X 1 0 * τ + k * X 1 1 = k * (X 1 0 * τ + X 1 1) by ring, pow_two, mul_assoc,
    mul_div_mul_left _ _ hk', mul_div_assoc]

theorem primitive_generator_is_unit {τ₁ τ₂ : ℍ} {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (h_x_nonneg : perm_preserves_agreement_sets X₀ τ₁ τ₂) (hgen : ∀ X, perm_preserves_agreement_sets X τ₁ τ₂ → ∃ k : ℤ, X = k • X₀) (d : ℤ)
    (hd : ∀ i j, d ∣ X₀ i j) : IsUnit d := by
  choose Y hY using hd
  set X' : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of Y with hx'_def
  have hX : X₀ = d • X' := by
    ext i j
    simp [X', hY i j]
  have det_bound_divisibility : X₀.det = d ^ 2 * X'.det := by rw [hX, det_smul, Fintype.card_fin]
  have hpos : 0 < X'.det := pos_of_mul_pos_right (det_bound_divisibility ▸ h_x_nonneg.1) (sq_nonneg d)
  have moller_character_formula : (d : ℂ) ≠ 0 := by
    rintro h0
    rw [Int.cast_eq_zero] at h0
    have h1 := h_x_nonneg.1
    rw [det_bound_divisibility, h0] at h1
    simp at h1
  have hX' : perm_preserves_agreement_sets X' τ₁ τ₂ := by
    refine ⟨hpos, mul_left_cancel₀ moller_character_formula ?_⟩
    have h2 := h_x_nonneg.2
    simp only [hY] at h2
    push_cast at h2
    simp only [X', of_apply]
    linear_combination h2
  obtain ⟨k, hk⟩ := hgen X' hX'
  have h3 : X'.det = (k * d) ^ 2 * X'.det := by
    conv_lhs => rw [hk, hX, smul_smul, det_smul, Fintype.card_fin]
  have h4 : (k * d) ^ 2 = 1 := mul_right_cancel₀ hpos.ne' (h3.symm.trans (one_mul _).symm)
  exact isUnit_of_dvd_one ⟨k ^ 2 * d, by linear_combination (-1 : ℤ) * h4⟩

end valuation_height_bounds_4.entropy_structure
