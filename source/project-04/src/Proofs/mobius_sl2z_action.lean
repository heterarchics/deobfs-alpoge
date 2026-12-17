module
public import Proofs.qexp_companion_eisenstein

@[expose] public section
namespace valuation_height_bounds_4

open UpperHalfPlane
open scoped MatrixGroups

private theorem upper_half_plane_linear_vanishing {c d : ℤ} {τ : ℍ} (h : (c : ℂ) * τ + d = 0) : c = 0 ∧ d = 0 := by
  have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at hasFDeriv_im_of_hasDerivAt
  have hc : c = 0 := by
    rcases mul_eq_zero.1 hasFDeriv_im_of_hasDerivAt with hc | hc
    · exact_mod_cast hc
    · exact absurd hc τ.im_ne_zero
  subst hc
  refine ⟨rfl, ?_⟩
  simpa using h

private theorem sl2_bottom_row_nonvanishing_valuation_height_bounds_5 (g : SL(2, ℤ)) (τ : ℍ) :
    ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h
  obtain ⟨h0, h1⟩ := upper_half_plane_linear_vanishing h
  have det_bound_divisibility := g.2
  rw [Matrix.det_fin_two] at det_bound_divisibility
  simp [h0, h1] at det_bound_divisibility

private theorem matrix_entry_bottom_row_property (l : ℕ) (hl : 0 < l) (B : Option (Fin l)) :
    congruence_matrix_family l B 1 0 = 0 ∧ congruence_matrix_family l B 1 1 ≠ 0 := by
  cases B <;> simp [congruence_matrix_family, hl.ne']

private theorem mobius_action_formula {l : ℕ} (hl : 0 < l) (B : Option (Fin l)) (τ : ℍ) :
    ((farey_transform l B τ : ℍ) : ℂ) =
      (((congruence_matrix_family l B 0 0 : ℤ) : ℂ) * τ + ((congruence_matrix_family l B 0 1 : ℤ) : ℂ)) /
        (((congruence_matrix_family l B 1 0 : ℤ) : ℂ) * τ + ((congruence_matrix_family l B 1 1 : ℤ) : ℂ)) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  cases B with
  | none =>
    have hasFDeriv_im_of_hasDerivAt : 0 < ((l : ℂ) * τ).im := by
      simpa using mul_pos hl' τ.im_pos
    simp only [farey_transform, congruence_matrix_family]
    rw [ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt]
    simp
  | some k =>
    have hasFDeriv_im_of_hasDerivAt : 0 < (((τ : ℂ) + k.val) / l).im := by
      simpa using div_pos τ.im_pos hl'
    simp only [farey_transform, congruence_matrix_family]
    rw [ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt]
    simp

private theorem mobius_composition_valuation_height_bounds_5_2 (M N : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ)
    (hN : ((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ) ≠ 0) :
    (((M 0 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) /
        (((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ))) + ((M 0 1 : ℤ) : ℂ)) /
      (((M 1 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) /
        (((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ))) + ((M 1 1 : ℤ) : ℂ)) =
    ((((M * N) 0 0 : ℤ) : ℂ) * z + (((M * N) 0 1 : ℤ) : ℂ)) /
      ((((M * N) 1 0 : ℤ) : ℂ) * z + (((M * N) 1 1 : ℤ) : ℂ)) := by
  set D := ((N 1 0 : ℤ) : ℂ) * z + ((N 1 1 : ℤ) : ℂ) with hD
  have e : ∀ i : Fin 2, ((M i 0 : ℤ) : ℂ) * ((((N 0 0 : ℤ) : ℂ) * z + ((N 0 1 : ℤ) : ℂ)) / D) +
      ((M i 1 : ℤ) : ℂ) = ((((M * N) i 0 : ℤ) : ℂ) * z + (((M * N) i 1 : ℤ) : ℂ)) / D := by
    intro i
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    push_cast
    field_simp
    ring
  rw [e 0, e 1, div_div_div_cancel_right₀ hN]

theorem equivariant_map_under_sl2z {l : ℕ} (hl : 0 < l) {B B' : Option (Fin l)} {g γ : SL(2, ℤ)}
    (h : congruence_matrix_family l B * g.1 = γ.1 * congruence_matrix_family l B') (τ : ℍ) :
    farey_transform l B (g • τ) = γ • farey_transform l B' τ := by
  have hB' : ((congruence_matrix_family l B' 1 0 : ℤ) : ℂ) * τ + ((congruence_matrix_family l B' 1 1 : ℤ) : ℂ) ≠ 0 := by
    obtain ⟨h0, h1⟩ := matrix_entry_bottom_row_property l hl B'
    simpa [h0] using h1
  apply UpperHalfPlane.ext
  rw [mobius_action_formula hl, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply,
    mobius_action_formula hl]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [mobius_composition_valuation_height_bounds_5_2 _ _ _ (sl2_bottom_row_nonvanishing_valuation_height_bounds_5 g τ), mobius_composition_valuation_height_bounds_5_2 _ _ _ hB', h]

end valuation_height_bounds_4
