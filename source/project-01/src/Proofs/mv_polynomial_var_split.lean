import Proofs.schneider_transcendence_height
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Proofs.poly_fraction_decomposition

noncomputable section

open Height

namespace bounded_height_framework_2.schneider_transcendence_height.height_bound_rational_poly

def mv_polynomial_var_split_equiv {r : ℕ} (j : Fin r) :
    MvPolynomial (Fin r) ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial {k // k ≠ j} ℚ) :=
  (MvPolynomial.renameEquiv ℚ (Equiv.optionSubtypeNe j).symm).trans
    (MvPolynomial.optionEquivLeft ℚ {k // k ≠ j})

theorem var_split_nat_degree_eq_degree_of {r : ℕ} (j : Fin r) (p : MvPolynomial (Fin r) ℚ) :
    (mv_polynomial_var_split_equiv j p).natDegree = p.degreeOf j := by
  rw [MvPolynomial.degreeOf_eq_natDegree j p]
  rfl

theorem var_split_eval_commutes {r : ℕ} (j : Fin r) (y : Fin r → ℚ) (p : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.eval y p =
      ((mv_polynomial_var_split_equiv j p).map (MvPolynomial.eval fun k : {k // k ≠ j} => y k)).eval (y j) := by
  rw [mv_polynomial_var_split_equiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
    ← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename]
  refine congrArg (fun z => MvPolynomial.eval z p) (funext fun k => ?_)
  by_cases hk : k = j
  · subst hk
    simp
  · simp [Equiv.optionSubtypeNe_symm_of_ne hk]

theorem nonzero_mv_poly_has_nonzero_eval_height_bound_rational_poly {σ : Type*} [Finite σ] (P : MvPolynomial σ ℚ) (hP : P ≠ 0) :
    ∃ t : σ → ℕ, MvPolynomial.eval (fun i => (t i : ℚ)) P ≠ 0 := by
  classical
  by_contra! h
  apply hP
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P
    (fun i => (Finset.range (P.degreeOf i + 1)).image (Nat.cast : ℕ → ℚ)) ?_ ?_
  · intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  · intro x hx
    choose t _ ht using fun i => Finset.mem_image.mp (hx i)
    have hx' : (fun i => (t i : ℚ)) = x := funext ht
    rw [← hx']
    exact h t

theorem relprime_rational_function_approximation {r : ℕ} (a b H : MvPolynomial (Fin r) ℚ) (hab : IsRelPrime a b)
    (hb : b ≠ 0) (hH : H ≠ 0) (j : Fin r) :
    ∃ (t' : Fin r → ℤ) (f g : Polynomial ℚ) (N₁ : ℕ), IsCoprime f g ∧
      MvPolynomial.degreeOf j a ≤ f.natDegree ∧ MvPolynomial.degreeOf j b ≤ g.natDegree ∧
      ∀ n : ℕ, N₁ ≤ n →
        MvPolynomial.eval (fun k => ((Function.update t' j (n : ℤ) k : ℤ) : ℚ)) H ≠ 0 ∧
        (MvPolynomial.eval (fun k => ((Function.update t' j (n : ℤ) k : ℤ) : ℚ)) b ≠ 0 →
          g.eval (n : ℚ) ≠ 0 ∧ f.eval (n : ℚ) / g.eval (n : ℚ) =
            MvPolynomial.eval (fun k => ((Function.update t' j (n : ℤ) k : ℤ) : ℚ)) a /
              MvPolynomial.eval (fun k => ((Function.update t' j (n : ℤ) k : ℤ) : ℚ)) b) := by
  classical
  set φ := mv_polynomial_var_split_equiv j
  have phi_injective_4 : ∀ p : MvPolynomial (Fin r) ℚ, p ≠ 0 → φ p ≠ 0 := fun p hp h0 =>
    hp (φ.injective (h0.trans (map_zero φ).symm))
  obtain ⟨f', g', u, v, ρ, hρ, hg', huv, hfg⟩ := polynomial_fraction_decomposition (φ a) (φ b) (phi_injective_4 b hb)
  have hfg' : φ.symm f' * b = φ.symm g' * a := by
    have := congrArg φ.symm hfg
    simpa only [map_mul, AlgEquiv.symm_apply_apply] using this
  have h_dvd_3 : φ a ∣ f' := by
    have h1 : a ∣ φ.symm f' * b := ⟨φ.symm g', by rw [hfg', mul_comm]⟩
    simpa using map_dvd φ (hab.dvd_of_dvd_mul_right h1)
  have phi_b_divides_g : φ b ∣ g' := by
    have h1 : b ∣ φ.symm g' * a := ⟨φ.symm f', by rw [← hfg', mul_comm]⟩
    simpa using map_dvd φ (hab.symm.dvd_of_dvd_mul_right h1)
  have f_prime_zero : f' = 0 → a = 0 := by
    intro rational_in_zmultiples_implies_zero
    rw [rational_in_zmultiples_implies_zero, zero_mul, eq_comm, mul_eq_zero] at hfg
    rcases hfg with hg0 | ha0
    · exact absurd hg0 hg'
    · exact φ.injective (ha0.trans (map_zero φ).symm)
  set D : MvPolynomial {k // k ≠ j} ℚ :=
    ρ * g'.leadingCoeff * (φ H).leadingCoeff * (if f' = 0 then 1 else f'.leadingCoeff) with hD
  have hD0 : D ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero hρ ?_) ?_) ?_
    · exact Polynomial.leadingCoeff_ne_zero.mpr hg'
    · exact Polynomial.leadingCoeff_ne_zero.mpr (phi_injective_4 H hH)
    · split_ifs with rational_in_zmultiples_implies_zero
      · exact one_ne_zero
      · exact Polynomial.leadingCoeff_ne_zero.mpr rational_in_zmultiples_implies_zero
  obtain ⟨t'', ht''⟩ := nonzero_mv_poly_has_nonzero_eval_height_bound_rational_poly D hD0
  set s : {k // k ≠ j} → ℚ := fun i => (t'' i : ℚ) with hs
  set ev := MvPolynomial.eval s
  have hDs : ev D ≠ 0 := ht''
  simp only [hD, map_mul, mul_ne_zero_iff] at hDs
  obtain ⟨⟨⟨term_uphutc, hgs⟩, hHs⟩, bilinear_form_sub_left⟩ := hDs
  set t' : Fin r → ℤ := fun k => if hk : k = j then 0 else (t'' ⟨k, hk⟩ : ℤ) with ht'
  set f := f'.map ev with hf
  set g := g'.map ev with hg
  set h := (φ H).map ev with hh
  have h_bezout : u.map ev * f + v.map ev * g = Polynomial.C (ev ρ) := by
    have := congrArg (Polynomial.map ev) huv
    simpa only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C] using this
  have hcop : IsCoprime f g := by
    refine ⟨Polynomial.C (ev ρ)⁻¹ * u.map ev, Polynomial.C (ev ρ)⁻¹ * v.map ev, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h_bezout, ← Polynomial.C_mul, inv_mul_cancel₀ term_uphutc,
      Polynomial.C_1]
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := by
    intro h0
    apply hHs
    rw [← Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ev hHs, ← hh, h0,
      Polynomial.leadingCoeff_zero]
  obtain ⟨M, hM⟩ := ((Polynomial.finite_setOfPred_isRoot height_bound_with_discriminant_height_and_lattice_definitions).preimage
    (Nat.cast_injective (R := ℚ)).injOn).bddAbove
  refine ⟨t', f, g, M + 1, hcop, ?_, ?_, ?_⟩
  · by_cases rational_in_zmultiples_implies_zero : f' = 0
    · rw [f_prime_zero rational_in_zmultiples_implies_zero, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le _
    · simp only [rational_in_zmultiples_implies_zero, ↓reduceIte] at bilinear_form_sub_left
      rw [hf, Polynomial.natDegree_map_of_leadingCoeff_ne_zero ev bilinear_form_sub_left,
        ← var_split_nat_degree_eq_degree_of]
      exact Polynomial.natDegree_le_of_dvd h_dvd_3 rational_in_zmultiples_implies_zero
  · rw [hg, Polynomial.natDegree_map_of_leadingCoeff_ne_zero ev hgs,
      ← var_split_nat_degree_eq_degree_of]
    exact Polynomial.natDegree_le_of_dvd phi_b_divides_g hg'
  · intro n hn
    set y : Fin r → ℚ := fun k => ((Function.update t' j (n : ℤ) k : ℤ) : ℚ) with hy
    have unique_derivation_implies_homogeneous_irreducibility : (fun k : {k // k ≠ j} => y k) = s := by
      funext k
      simp [hy, hs, ht', k.2]
    have h_rxj_in_o : y j = n := by simp [hy]
    have key : ∀ p : MvPolynomial (Fin r) ℚ, MvPolynomial.eval y p = ((φ p).map ev).eval (n : ℚ) := by
      intro p
      rw [var_split_eval_commutes j y p, unique_derivation_implies_homogeneous_irreducibility, h_rxj_in_o]
    refine ⟨?_, ?_⟩
    · rw [key H]
      intro h0
      have hm_root := hM (show n ∈ Nat.cast ⁻¹' {x : ℚ | h.IsRoot x} from h0)
      omega
    · intro number_field_height_bound_main
      have hrel : f.eval (n : ℚ) * MvPolynomial.eval y b = g.eval (n : ℚ) * MvPolynomial.eval y a := by
        have := congrArg (fun p => (p.map ev).eval (n : ℚ)) hfg
        simp only [Polynomial.map_mul, Polynomial.eval_mul] at this
        rw [key a, key b]
        exact this
      have hbz : (u.map ev).eval (n : ℚ) * f.eval (n : ℚ) + (v.map ev).eval (n : ℚ) * g.eval (n : ℚ) =
          ev ρ := by
        have := congrArg (Polynomial.eval (n : ℚ)) h_bezout
        simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using this
      have hgn : g.eval (n : ℚ) ≠ 0 := by
        intro hg0
        rw [hg0, zero_mul, mul_eq_zero] at hrel
        rcases hrel with rational_in_zmultiples_implies_zero | corollary_Q
        · apply term_uphutc
          rw [← hbz, rational_in_zmultiples_implies_zero, hg0]
          ring
        · exact number_field_height_bound_main corollary_Q
      refine ⟨hgn, ?_⟩
      rw [div_eq_div_iff hgn number_field_height_bound_main]
      linear_combination hrel

end bounded_height_framework_2.schneider_transcendence_height.height_bound_rational_poly
