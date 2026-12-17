import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.artin_l_function
import Proofs.arithmetic_frobenius_restriction
import Proofs.norm_positivity_involution

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem galois_maximal_ideal_lift_with_arithfrob {E L : Type} [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] [IsGalois E L] {p : Ideal (𝓞 E)} (hp : p.IsMaximal) :
    ∃ P : Ideal (𝓞 L), P.IsMaximal ∧ P.under (𝓞 E) = p ∧ IsArithFrobAt (𝓞 E) (main_conclusion_under_induction E L p) P := by
  classical
  have := hp
  obtain ⟨P, p_eq_maximal_ideal, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral p (S := 𝓞 L)
  have := p_eq_maximal_ideal
  have : Finite ((𝓞 L) ⧸ P) := inferInstance
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 E) Gal(L/E) P
  have hex : ∃ σ : Gal(L/E), ∃ Q : Ideal (𝓞 L), Q.IsMaximal ∧ Q.under (𝓞 E) = p ∧
      IsArithFrobAt (𝓞 E) σ Q := ⟨σ, P, p_eq_maximal_ideal, hPl.over.symm, hσ⟩
  obtain ⟨Q', h1, h2, h3⟩ := hex.choose_spec
  refine ⟨Q', h1, h2, ?_⟩
  rw [main_conclusion_under_induction, dif_pos hex]
  exact h3

theorem frobenius_action_on_root_of_unity {E L : Type} [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] [IsGalois E L] (ψ : Gal(L/E) →* ℂˣ) {Q : ℕ} (hQ : Q.Prime)
    {ζ : 𝓞 L} (hζ : ζ ^ Q = 1) {I : Ideal (𝓞 E)} (hI : I ≠ ⊥)
    (hIQ : IsCoprime I (Ideal.span {(Q : 𝓞 E)})) :
    ∃ g : Gal(L/E), L_function_partial_product E L ψ I = ψ g ∧ g • ζ = ζ ^ Ideal.absNorm I := by
  classical
  revert hI hIQ
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ I hu =>
    intro _ _
    rw [Ideal.isUnit_iff] at hu
    subst hu
    refine ⟨1, ?_, ?_⟩
    · rw [artin_l_trivial_ideal, map_one, Units.val_one]
    · rw [Ideal.absNorm_top, pow_one, one_smul]
  | h₃ J p left_kernel_of_one_minus_eps hp ih =>
    intro _ hIQ
    have hp0 : p ≠ ⊥ := hp.ne_zero
    have hpP : p.IsPrime := (Ideal.prime_iff_isPrime hp0).mp hp
    have pm_intertwining : p.IsMaximal := hpP.isMaximal hp0
    have hpQ : IsCoprime p (Ideal.span {(Q : 𝓞 E)}) := hIQ.of_mul_left_left
    have hbound_3 : IsCoprime J (Ideal.span {(Q : 𝓞 E)}) := hIQ.of_mul_left_right
    obtain ⟨g, hg1, hg2⟩ := ih left_kernel_of_one_minus_eps hbound_3
    obtain ⟨P, p_eq_maximal_ideal, hPp, hfr⟩ := galois_maximal_ideal_lift_with_arithfrob (L := L) pm_intertwining
    have := p_eq_maximal_ideal
    have hQP : ((Q : ℕ) : 𝓞 L) ∉ P := by
      intro hmem
      have h1 : ((Q : ℕ) : 𝓞 E) ∈ p := by
        rw [← hPp, Ideal.mem_comap, map_natCast]
        exact hmem
      have h2 : Ideal.span {((Q : ℕ) : 𝓞 E)} ≤ p := (Ideal.span_singleton_le_iff_mem p).mpr h1
      rw [Ideal.isCoprime_iff_sup_eq] at hpQ
      apply pm_intertwining.ne_top
      rw [eq_top_iff, ← hpQ]
      exact sup_le le_rfl h2
    have hs := arith_frob_root_of_unity (main_conclusion_under_induction E L p) P hfr hζ hQP
    rw [hPp] at hs
    refine ⟨main_conclusion_under_induction E L p * g, ?_, ?_⟩
    · rw [artin_l_multiplicative ψ hp0 left_kernel_of_one_minus_eps, frobenius_artin_reciprolog_compatibility ψ pm_intertwining hp0, hg1, map_mul, Units.val_mul]
    · rw [mul_smul, hg2, smul_pow', hs, map_mul, ← pow_mul]

theorem absNorm_congruent_one_mod_Q {E : Type} [Field E] [NumberField E] {Q : ℕ} {b : 𝓞 E}
    (hb : b ≠ 0) (hb1 : b - 1 ∈ Ideal.span {(Q : 𝓞 E)})
    (hpos : ∀ w : InfinitePlace E, ∀ hw : w.IsReal, 0 < embedding_of_isReal hw (b : E)) :
    ((Ideal.absNorm (Ideal.span {b}) : ℕ) : ZMod Q) = 1 := by
  classical
  have h1 : ((Algebra.norm ℤ b : ℤ) : ZMod Q) = 1 := by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hb1
    have hb' : b = 1 + Q • t := by
      rw [nsmul_eq_mul]
      linear_combination -ht
    rw [Algebra.norm_eq_matrix_det (RingOfIntegers.basis E), hb', map_add, map_one, map_nsmul]
    have h := RingHom.map_det (Int.castRingHom (ZMod Q))
      (1 + Q • Algebra.leftMulMatrix (RingOfIntegers.basis E) t)
    rw [Int.coe_castRingHom] at h
    refine h.trans ?_
    rw [map_add, map_one, map_nsmul]
    have h0 : Q • (Int.castRingHom (ZMod Q)).mapMatrix
        (Algebra.leftMulMatrix (RingOfIntegers.basis E) t) = 0 := by
      ext i j
      simp [nsmul_eq_mul]
    rw [h0, add_zero, Matrix.det_one]
  have h2 : 0 < Algebra.norm ℤ b := by
    have corollary_Q : (b : E) ≠ 0 := by
      intro h; exact hb (RingOfIntegers.coe_eq_zero_iff.mp h)
    have hq := norm_positive_at_real_place (K := ℚ) corollary_Q hpos Rat.infinitePlace Rat.isReal_infinitePlace
    rw [← Algebra.coe_norm_int, map_intCast] at hq
    exact_mod_cast hq
  rw [Ideal.absNorm_span_singleton, ← Int.cast_natCast, Int.natAbs_of_nonneg h2.le, h1]

theorem primitive_root_implies_complex_place_artin_l_frobenius {L : Type} [Field L] [NumberField L] {Q : ℕ} (hQ : 2 < Q)
    {ζ : 𝓞 L} (hζ : IsPrimitiveRoot ζ Q) (w : InfinitePlace L) : w.IsComplex := by
  by_contra hc
  rw [not_isComplex_iff_isReal] at hc
  have hf : Function.Injective ((embedding_of_isReal hc).comp (algebraMap (𝓞 L) L)) := by
    intro x y hxy
    exact RingOfIntegers.coe_injective ((embedding_of_isReal hc).injective hxy)
  have hx := hζ.map_of_injective hf
  set x := ((embedding_of_isReal hc).comp (algebraMap (𝓞 L) L)) ζ
  have hx1 : x ^ Q = 1 := hx.pow_eq_one
  have habs : |x| = 1 := by
    refine (pow_eq_one_iff_of_nonneg (abs_nonneg x) (show Q ≠ 0 by omega)).mp ?_
    rw [pow_abs, hx1, abs_one]
  have hx2 : x ^ 2 = 1 := by rw [← sq_abs, habs, one_pow]
  have hd := hx.dvd_of_pow_eq_one 2 hx2
  have := Nat.le_of_dvd (by norm_num) hd
  omega

end

end artin_l_frobenius

end invariant_function_structure
