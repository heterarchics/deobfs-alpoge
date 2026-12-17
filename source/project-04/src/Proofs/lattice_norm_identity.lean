module

public import Proofs.sl2z_fundamental_domain
public import Proofs.factorization_triple_complex

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace modular_forms_q_expansion

theorem lattice_norm_squared_identity {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ divisors_antidiagonal_triple_set m)
    (τ : ℍ) : ∃ c e : ℤ, (c, e) ≠ 0 ∧
      sup_im_sl2z_orbit (triple_to_upper_half_plane x τ) * ‖(c : ℂ) * (x.1 * τ + x.2.1) + e * x.2.2‖ ^ 2 = m * τ.im := by
  obtain ⟨γ, hγ⟩ := exists_sl2z_reducing_imaginary_part (triple_to_upper_half_plane x τ)
  obtain ⟨block_sign_matrix, hm, -⟩ := mem_factorization_set_iff.mp hx
  have moller_character_formula : x.2.2 ≠ 0 := by
    rintro h
    exact hm (by rw [← block_sign_matrix, h, mul_zero])
  have hd : (x.2.2 : ℂ) ≠ 0 := by exact_mod_cast moller_character_formula
  have hτ' := factorization_triple_to_complex hx τ
  set w : ℂ := ((γ 1 0 : ℤ) : ℂ) * (x.1 * τ + x.2.1) + ((γ 1 1 : ℤ) : ℂ) * x.2.2 with hw
  have hden : denom γ (triple_to_upper_half_plane x τ) = w / x.2.2 := by
    rw [ModularGroup.denom_apply, hτ', hw]
    field_simp
  have hasFDeriv_im_of_hasDerivAt : (triple_to_upper_half_plane x τ).im = x.1 * τ.im / x.2.2 := by
    rw [← UpperHalfPlane.coe_im, hτ']
    simp [Complex.div_natCast_im]
  refine ⟨γ 1 0, γ 1 1, ?_, ?_⟩
  · intro h
    have det_bound_divisibility := γ.det_coe
    rw [Matrix.det_fin_two] at det_bound_divisibility
    simp only [Prod.mk_eq_zero] at h
    rw [h.1, h.2] at det_bound_divisibility
    simp at det_bound_divisibility
  · have hw0 : w ≠ 0 := by
      intro h0
      apply UpperHalfPlane.denom_ne_zero (γ : GL (Fin 2) ℝ) (triple_to_upper_half_plane x τ)
      rw [show denom (γ : GL (Fin 2) ℝ) (triple_to_upper_half_plane x τ) = denom γ (triple_to_upper_half_plane x τ) from rfl,
        hden, h0, zero_div]
    rw [← hγ, ModularGroup.im_smul_eq_div_normSq, hden, hasFDeriv_im_of_hasDerivAt, Complex.normSq_div,
      Complex.normSq_natCast, ← Complex.sq_norm, ← block_sign_matrix]
    have hw' : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
    have hd' : (x.2.2 : ℝ) ≠ 0 := by exact_mod_cast moller_character_formula
    push_cast
    field_simp
    rfl

end modular_forms_q_expansion
