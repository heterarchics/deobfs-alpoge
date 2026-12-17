module
public import Proofs.qexp_companion_eisenstein

@[expose] public section
namespace valuation_height_bounds_4

open UpperHalfPlane

private theorem multiplication_by_p_mod_l_injective {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (ring_equiv_mul_div_identity : l ≠ p) :
    Function.Injective fun j : Fin l => (⟨p * j % l, Nat.mod_lt _ hl.pos⟩ : Fin l) := by
  intro i j h
  have h' : p * (i : ℕ) ≡ p * j [MOD l] := congrArg Fin.val h
  have hc : Nat.gcd l p = 1 := (Nat.coprime_primes hl hp).2 ring_equiv_mul_div_identity
  have h'' := Nat.ModEq.cancel_left_of_coprime hc h'
  exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h'')

theorem modular_transformation_permutation (hW : theta_modular_covariance) (k : Fin 3) (p l : ℕ) [Fact p.Prime]
    (hl : l.Prime) (ring_equiv_mul_div_identity : l ≠ p) :
    ∃ e : Fin l ≃ Fin l, ∀ (b : Fin l) (a : Fin 2 → ZMod p) (τ : ℍ),
      scaled_weierstrass_triple k p (((congruence_matrix_family l (some b)).map ((↑) : ℤ → ZMod p)).mulVec a)
          (farey_transform l (some b) τ) =
        scaled_weierstrass_triple k p ![a 0, (l : ZMod p) * a 1] (ofComplex (((τ : ℂ) + p * (e b : ℕ)) / l)) := by
  have hp : p.Prime := Fact.out
  let f : Fin l → Fin l := fun j => ⟨p * j % l, Nat.mod_lt _ hl.pos⟩
  have hf : Function.Bijective f := Finite.injective_iff_bijective.1 (multiplication_by_p_mod_l_injective hp hl ring_equiv_mul_div_identity)
  refine ⟨(Equiv.ofBijective f hf).symm, fun b a τ => ?_⟩
  set j := (Equiv.ofBijective f hf).symm b
  have h_filter_cond : p * (j : ℕ) % l = b := congrArg Fin.val ((Equiv.ofBijective f hf).apply_symm_apply b)
  set m : ℕ := p * (j : ℕ) / l
  have log_height_division_bound : p * (j : ℕ) = l * m + b := by rw [← h_filter_cond]; exact (Nat.div_add_mod _ _).symm
  have v_le_bound_expr : ((-(m : ℤ) : ℤ) : ZMod p) * (l : ZMod p) = ((b : ℕ) : ZMod p) := by
    have h := congrArg (Nat.cast : ℕ → ZMod p) log_height_division_bound
    push_cast at h
    rw [ZMod.natCast_self, zero_mul] at h
    push_cast
    linear_combination h
  have h_last_bound_2 : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have hasFDeriv_im_of_hasDerivAt : 0 < (((τ : ℂ) + p * (j : ℕ)) / l).im := by
    have h : (((τ : ℂ) + p * (j : ℕ)) / l).im = τ.im / l := by simp [Complex.div_natCast_im]
    rw [h]
    exact div_pos τ.im_pos h_last_bound_2
  rw [← hW k p (ModularGroup.T ^ (-(m : ℤ))) ![a 0, (l : ZMod p) * a 1]
    (ofComplex (((τ : ℂ) + p * (j : ℕ)) / l))]
  congr 1
  · ext i
    simp only [ModularGroup.coe_T_zpow]
    fin_cases i
    · simp [congruence_matrix_family, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      push_cast at v_le_bound_expr
      linear_combination (-a 1) * v_le_bound_expr
    · simp [congruence_matrix_family, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · apply UpperHalfPlane.ext
    have continuous_dom_restrict_2 : 0 < (((τ : ℂ) + (b : ℕ)) / l).im := by
      have h : (((τ : ℂ) + (b : ℕ)) / l).im = τ.im / l := by simp [Complex.div_natCast_im]
      rw [h]
      exact div_pos τ.im_pos h_last_bound_2
    have h_height_div : (p : ℂ) * (j : ℕ) = l * m + (b : ℕ) := by exact_mod_cast log_height_division_bound
    have h_kernel_2 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
    rw [ModularGroup.coe_T_zpow_smul_eq, farey_transform]
    simp only [ofComplex_apply_of_im_pos hasFDeriv_im_of_hasDerivAt, ofComplex_apply_of_im_pos continuous_dom_restrict_2, UpperHalfPlane.coe_mk]
    push_cast
    field_simp
    linear_combination -h_height_div

end valuation_height_bounds_4
