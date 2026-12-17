module

public import Proofs.galois_chebotarev_dirichlet
public import Proofs.splitting_density_formula

@[expose] public section

namespace additive_combinatorics_sieve.dirichlet_l_function_rh

open NumberField

namespace frobenius_cyclotomic_equiv

theorem arith_frob_gal_equiv_zmod (N : ℕ) [NeZero N] {p : ℕ} (h_prime_contains : ¬ p ∣ N)
    (c : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) {P : Ideal (𝓞 (CyclotomicField N ℚ))}
    (hP : P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField N ℚ)))
    (hc : IsArithFrobAt ℤ c P) :
    ((IsCyclotomicExtension.Rat.galEquivZMod N (CyclotomicField N ℚ) c : (ZMod N)ˣ) : ZMod N) =
      p := by
  obtain ⟨hPp, h_proj_orth⟩ := hP
  have hζ := (IsCyclotomicExtension.zeta_spec N ℚ (CyclotomicField N ℚ)).toInteger_isPrimitiveRoot
  have under_eq_p'' : P.under ℤ = Ideal.span {(p : ℤ)} := h_proj_orth.over.symm
  have hN : ((N : ℕ) : 𝓞 (CyclotomicField N ℚ)) ∉ P := by
    intro h
    have h' : ((N : ℕ) : ℤ) ∈ P.under ℤ := by
      show _ ∈ Ideal.comap _ P
      rw [Ideal.mem_comap]
      simpa using h
    rw [under_eq_p'', Ideal.mem_span_singleton] at h'
    exact h_prime_contains (Int.natCast_dvd_natCast.mp h')
  have h1 := hc.apply_of_pow_eq_one hζ.pow_eq_one hN
  rw [under_eq_p'', Int.card_ideal_quot, MulSemiringAction.toAlgHom_apply,
    IsCyclotomicExtension.Rat.galEquivZMod_smul_of_pow_eq N _ c hζ.pow_eq_one,
    (hζ.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← hζ.eq_orderOf,
    ← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val] at h1
  exact h1

end frobenius_cyclotomic_equiv

theorem dirichlet_character_frobenius_sum (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) {p : ℕ}
    (hp : p.Prime) (h_prime_contains : ¬ p ∣ N) (hd : ¬ (p : ℤ) ∣ discr (CyclotomicField N ℚ)) :
    ∑ c, rep_character_value N χ c * (arith_frob_density (CyclotomicField N ℚ) c p : ℂ) = χ p := by
  classical
  have key : ∀ c, rep_character_value N χ c * (arith_frob_density (CyclotomicField N ℚ) c p : ℂ) =
      χ p * (arith_frob_density (CyclotomicField N ℚ) c p : ℂ) := by
    intro c
    by_cases h : arith_frob_density (CyclotomicField N ℚ) c p = 0
    · simp [h]
    · have h0 : Nat.card {P : Ideal (𝓞 (CyclotomicField N ℚ)) //
          P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 (CyclotomicField N ℚ)) ∧
          IsArithFrobAt ℤ c P} ≠ 0 := by
        intro h0
        apply h
        simp only [arith_frob_density, hp, hd, not_false_eq_true, and_self, ↓reduceIte, h0,
          Nat.cast_zero, zero_div]
      obtain ⟨⟨P, hP, hc⟩⟩ := (Nat.card_ne_zero.mp h0).1
      rw [rep_character_value, frobenius_cyclotomic_equiv.arith_frob_gal_equiv_zmod N h_prime_contains c hP hc]
  rw [Finset.sum_congr rfl fun c _ => key c, ← Finset.mul_sum, ← Complex.ofReal_sum,
    sum_over_galois_eq_one (CyclotomicField N ℚ) hp hd, Complex.ofReal_one, mul_one]

end additive_combinatorics_sieve.dirichlet_l_function_rh
