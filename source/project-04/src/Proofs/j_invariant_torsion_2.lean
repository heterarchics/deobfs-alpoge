module
public import Proofs.det_over_linear_form

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ τ₃ : ℍ}

private lemma lattice_membership_via_tau {τ : ℍ} {x : ℂ} :
    x ∈ (period_pair_from_tau τ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + n * τ = x := by
  rw [PeriodPair.mem_lattice]
  simp [period_pair_from_tau]

private lemma matrix_entry_nonzero_j_invariant_torsion_3 (hX : perm_preserves_agreement_sets X τ₁ τ₂) : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := by
  intro h
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h
  have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, coe_re,
    coe_im, zero_mul, add_zero, Complex.zero_im, mul_eq_zero] at hasFDeriv_im_of_hasDerivAt
  have hc : X 1 0 = 0 := by
    rcases hasFDeriv_im_of_hasDerivAt with h | h
    · exact_mod_cast h
    · exact absurd h τ₁.im_pos.ne'
  have hd : X 1 1 = 0 := by simpa [hc] using hasFDeriv_re_of_hasDerivAt
  have det_bound_divisibility := hX.1
  rw [Matrix.det_fin_two, hc, hd] at det_bound_divisibility
  simp at det_bound_divisibility

private lemma formula_tau1 (hX : perm_preserves_agreement_sets X τ₁ τ₂) :
    determinant_over_linear_form X τ₁ = X 0 0 - X 1 0 * τ₂ := by
  rw [determinant_over_linear_form, div_eq_iff (matrix_entry_nonzero_j_invariant_torsion_3 hX), Matrix.det_fin_two]
  push_cast
  linear_combination (-(X 1 0 : ℂ)) * hX.2

private lemma times_tau1_formula (hX : perm_preserves_agreement_sets X τ₁ τ₂) :
    determinant_over_linear_form X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  rw [determinant_over_linear_form, div_mul_eq_mul_div, div_eq_iff (matrix_entry_nonzero_j_invariant_torsion_3 hX),
    Matrix.det_fin_two]
  push_cast
  linear_combination (X 1 1 : ℂ) * hX.2

theorem nonzero_j_invariant_torsion (hX : perm_preserves_agreement_sets X τ₁ τ₂) : determinant_over_linear_form X τ₁ ≠ 0 :=
  div_ne_zero (by exact_mod_cast hX.1.ne') (matrix_entry_nonzero_j_invariant_torsion_3 hX)

theorem in_coset (hX : perm_preserves_agreement_sets X τ₁ τ₂) :
    determinant_over_linear_form X τ₁ ∈ annihilator_set (period_pair_from_tau τ₁) (period_pair_from_tau τ₂) := by
  intro ω hω
  obtain ⟨m, n, rfl⟩ := lattice_membership_via_tau.1 hω
  refine lattice_membership_via_tau.2 ⟨m * X 0 0 - n * X 0 1, n * X 1 1 - m * X 1 0, ?_⟩
  push_cast
  linear_combination (-(m : ℂ)) * formula_tau1 hX - (n : ℂ) * times_tau1_formula hX

theorem congruence_mod_p (hX : perm_preserves_agreement_sets X τ₁ τ₂) (p : ℕ) [Fact p.Prime]
    (v : Fin 2 → ZMod p) :
    determinant_over_linear_form X τ₁ * combined_index_map p v τ₁ -
      combined_index_map p (X.map ((↑) : ℤ → ZMod p) *ᵥ v) τ₂ ∈ (period_pair_from_tau τ₂).lattice := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
  set w := X.map ((↑) : ℤ → ZMod p) *ᵥ v with hw
  have h0 : ((X 0 0 * (v 0).val + X 0 1 * (v 1).val : ℤ) : ZMod p) = (((w 0).val : ℤ) : ZMod p) := by
    simp [hw]
  have h1 : ((X 1 0 * (v 0).val + X 1 1 * (v 1).val : ℤ) : ZMod p) = (((w 1).val : ℤ) : ZMod p) := by
    simp [hw]
  obtain ⟨k₀, hk₀⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h0
  obtain ⟨k₁, hk₁⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have hk₀' := congrArg (Int.cast : ℤ → ℂ) hk₀
  have h_int_map_ne_zero := congrArg (Int.cast : ℤ → ℂ) hk₁
  push_cast at hk₀' h_int_map_ne_zero
  refine lattice_membership_via_tau.2 ⟨-k₀, k₁, ?_⟩
  rw [combined_index_map, combined_index_map, mul_div_assoc', div_sub_div_same, eq_div_iff hp]
  push_cast
  linear_combination hk₀' - (τ₂ : ℂ) * h_int_map_ne_zero - ((v 0).val : ℂ) * formula_tau1 hX +
    ((v 1).val : ℂ) * times_tau1_formula hX

theorem mobius_composition_valuation_height_bounds_5_3 (h₁ : perm_preserves_agreement_sets X τ₁ τ₂) (h₂ : perm_preserves_agreement_sets X' τ₂ τ₃) : perm_preserves_agreement_sets (X' * X) τ₁ τ₃ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos h₂.1 h₁.1, ?_⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ₁ + X 1 1) * h₂.2 + ((X' 0 0 : ℂ) - X' 1 0 * τ₃) * h₁.2

theorem multiplicative_j_invariant_torsion (h₁ : perm_preserves_agreement_sets X τ₁ τ₂) :
    determinant_over_linear_form (X' * X) τ₁ = determinant_over_linear_form X' τ₂ * determinant_over_linear_form X τ₁ := by
  have hc : ((X' * X) 1 0 : ℂ) * τ₁ + (X' * X) 1 1 =
      ((X 1 0 : ℂ) * τ₁ + X 1 1) * ((X' 1 0 : ℂ) * τ₂ + X' 1 1) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
    linear_combination (X' 1 0 : ℂ) * h₁.2
  rw [determinant_over_linear_form, determinant_over_linear_form, determinant_over_linear_form, hc, Matrix.det_mul, Int.cast_mul,
    mul_comm ((X 1 0 : ℂ) * τ₁ + X 1 1), mul_div_mul_comm]

end valuation_height_bounds_4.entropy_structure
