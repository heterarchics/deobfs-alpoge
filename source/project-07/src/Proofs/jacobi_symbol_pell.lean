module
public import Proofs.bivariate_poly_density

@[expose] public section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

namespace jacobi_symbol_dirichlet_character

open NumberTheorySymbols

theorem pelley_parity_at_nonsquare_prime {Δ : ℤ} {l : ℕ} (hl : l.Prime) (hΔ : ¬IsSquare (Δ : ZMod l)) (n : ℕ) :
    ∀ x y : ℤ, (x ^ 2 - Δ * y ^ 2).natAbs = n → n ≠ 0 → Even (n.factorization l) := by
  have := Fact.mk hl
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y hn h0
  by_cases hd : l ∣ n
  · have hz : ((x ^ 2 - Δ * y ^ 2 : ℤ) : ZMod l) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd, hn]
      exact hd
    push_cast at hz
    have hy : (y : ZMod l) = 0 := by
      by_contra hy
      have hinv : (y : ZMod l) * (y : ZMod l)⁻¹ = 1 := mul_inv_cancel₀ hy
      refine hΔ ⟨x * (y : ZMod l)⁻¹, ?_⟩
      linear_combination (-((y : ZMod l)⁻¹) ^ 2) * hz -
        (Δ : ZMod l) * (1 + y * (y : ZMod l)⁻¹) * hinv
    have hx : (x : ZMod l) = 0 := by
      rw [hy] at hz
      simpa using hz
    obtain ⟨a, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x l).mp hx
    obtain ⟨b, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y l).mp hy
    have hm : ((l : ℤ) * a) ^ 2 - Δ * ((l : ℤ) * b) ^ 2 = (l : ℤ) ^ 2 * (a ^ 2 - Δ * b ^ 2) := by
      ring
    have hnm : n = l ^ 2 * (a ^ 2 - Δ * b ^ 2).natAbs := by
      rw [← hn, hm, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    have hm0 : (a ^ 2 - Δ * b ^ 2).natAbs ≠ 0 := by
      intro h
      rw [h, mul_zero] at hnm
      exact h0 hnm
    have hlt : (a ^ 2 - Δ * b ^ 2).natAbs < n := by
      have h2 := hl.two_le
      have hpos := Nat.pos_of_ne_zero hm0
      have h4 : 1 < l ^ 2 := Nat.one_lt_pow two_ne_zero hl.one_lt
      rw [hnm]
      nlinarith [h4, hpos]
    rw [hnm, Nat.factorization_mul (pow_ne_zero 2 hl.ne_zero) hm0, Finsupp.add_apply,
      hl.factorization_pow, Finsupp.single_eq_same]
    exact even_two.add (ih _ hlt a b rfl hm0)
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]
    exact ⟨0, rfl⟩

theorem odd_mod_4delta_iff_odd (Δ : ℤ) (n : ℕ) : Odd (n % (4 * Δ.natAbs)) ↔ Odd n := by
  rw [Nat.odd_iff, Nat.odd_iff, Nat.mod_mod_of_dvd n ⟨2 * Δ.natAbs, by ring⟩]

theorem odd_coprime_to_4delta {Δ : ℤ} {n : ℕ} (ho : Odd n) (hg : Δ.gcd n = 1) :
    n.Coprime (4 * Δ.natAbs) := by
  refine Nat.Coprime.mul_right ?_ ?_
  · have h2 : n.Coprime 2 := Nat.Coprime.symm
      (Nat.prime_two.coprime_iff_not_dvd.mpr
        (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr ho))
    exact h2.pow_right 2
  · exact Nat.Coprime.symm hg

def jacobi_dirichlet_character (Δ : ℤ) (hΔ : Δ ≠ 0) : DirichletCharacter ℤ (4 * Δ.natAbs) where
  toFun a := if Odd a.val then J(Δ | a.val) else 0
  map_one' := by
    rw [ZMod.val_one'' (by omega)]
    simp [jacobiSym.one_right]
  map_mul' a b := by
    simp only [ZMod.val_mul, odd_mod_4delta_iff_odd, Nat.odd_mul]
    by_cases ha : Odd a.val <;> by_cases hb : Odd b.val
    · rw [ite_eq_left ⟨ha, hb⟩, ite_eq_left ha, ite_eq_left hb, ← jacobiSym.mod_right Δ (ha.mul hb),
        jacobiSym.mul_right' Δ ha.pos.ne' hb.pos.ne']
    all_goals simp [ha, hb]
  map_nonunit' a ha := by
    have : NeZero (4 * Δ.natAbs) := ⟨by have := Int.natAbs_ne_zero.mpr hΔ; omega⟩
    split_ifs with ho
    · rw [jacobiSym.eq_zero_iff]
      refine ⟨ho.pos.ne', fun hg => ha ?_⟩
      rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime]
      exact odd_coprime_to_4delta ho hg
    · rfl

theorem jacobi_character_evaluation (Δ : ℤ) (hΔ : Δ ≠ 0) (n : ℕ) :
    jacobi_dirichlet_character Δ hΔ (n : ZMod (4 * Δ.natAbs)) = if Odd n then J(Δ | n) else 0 := by
  change (if Odd (n : ZMod (4 * Δ.natAbs)).val then J(Δ | (n : ZMod (4 * Δ.natAbs)).val) else 0) = _
  simp only [ZMod.val_natCast, odd_mod_4delta_iff_odd]
  split_ifs with h
  · rw [← jacobiSym.mod_right Δ h]
  · rfl

theorem jacobi_symbol_minus_one_existence {p r : ℕ} (hp : p.Prime) (hr : 0 < r) (hpr : ¬p ∣ r) :
    ∃ b : ℕ, b % (4 * r) = 1 ∧ J(p | b) = -1 := by
  rcases hp.eq_two_or_odd with rfl | hpo
  · have radius_bound_3 : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr hpr
    obtain ⟨b, h_scaled_degree_bound, commutator_in_r⟩ := Nat.chineseRemainder (radius_bound_3.pow_left 3) 5 1
    have z_sub_x_ne_zero : b % 8 = 5 := h_scaled_degree_bound
    have h4 : b ≡ 1 [MOD 2 ^ 2] := by
      change b % 4 = 1 % 4
      omega
    have hb := (Nat.modEq_and_modEq_iff_modEq_mul (radius_bound_3.pow_left 2)).mp ⟨h4, commutator_in_r⟩
    refine ⟨b, ?_, ?_⟩
    · change b % (2 ^ 2 * r) = 1 % (2 ^ 2 * r) at hb
      rw [show 4 * r = 2 ^ 2 * r by norm_num, hb]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.cast_ofNat, jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
        ZMod.χ₈_nat_eq_if_mod_eight]
      simp [z_sub_x_ne_zero, show b % 2 = 1 by omega]
  · have := Fact.mk hp
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod p)
      (by rw [ZMod.ringChar_zmod_n]; omega)
    have hp2 : p.Coprime 2 := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
    have hc : p.Coprime (4 * r) :=
      Nat.Coprime.mul_right (hp2.pow_right 2) (hp.coprime_iff_not_dvd.mpr hpr)
    obtain ⟨b, uniform_height_bound_for_large_k, commutator_in_r⟩ := Nat.chineseRemainder hc a.val 1
    have hb1 : b % (4 * r) = 1 := by
      have h : b % (4 * r) = 1 % (4 * r) := commutator_in_r
      rw [h]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨b, hb1, ?_⟩
    have h_vanishing_lift : b % 4 = 1 := by
      have := Nat.mod_mod_of_dvd b (dvd_mul_right 4 r)
      omega
    rw [← jacobiSym.quadratic_reciprocity_one_mod_four h_vanishing_lift (Nat.odd_iff.mpr hpo),
      ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    have hba : ((b : ℤ) : ZMod p) = a := by
      rw [Int.cast_natCast, ← ZMod.natCast_mod, show b % p = a.val % p from uniform_height_bound_for_large_k, ZMod.natCast_mod,
        ZMod.natCast_zmod_val]
    rw [hba]
    exact ha

theorem nonsquare_jacobi_minus_one {Δ : ℤ} (hΔ : ¬IsSquare Δ) :
    ∃ b : ℕ, Odd b ∧ J(Δ | b) = -1 := by
  have h0 : Δ ≠ 0 := by
    rintro rfl
    exact hΔ ⟨0, by simp⟩
  have quadratic_form_real_part_nonnegativity : Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
  by_cases hsq : ∀ p : ℕ, p.Prime → Even (Δ.natAbs.factorization p)
  · obtain ⟨s, hs⟩ := Nat.isSquare_iff_even_factorization.mpr hsq
    have hneg : Δ < 0 := by
      by_contra h
      have h' := Int.natAbs_of_nonneg (not_lt.mp h)
      rw [hs] at h'
      push_cast at h'
      exact hΔ ⟨s, h'.symm⟩
    have h_deg_le_s : Δ = -1 * (s : ℤ) ^ 2 := by
      have h' := Int.ofNat_natAbs_of_nonpos hneg.le
      rw [hs] at h'
      push_cast at h'
      linarith
    have ht : 1 ≤ s ^ 2 := by
      apply Nat.one_le_pow
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h, mul_zero] at hs
        exact absurd hs quadratic_form_real_part_nonnegativity
      · exact h
    have hodd : Odd (4 * s ^ 2 - 1) := by
      rw [Nat.odd_iff]
      omega
    have hcast : ((4 * s ^ 2 - 1 : ℕ) : ℤ) = 4 * (s : ℤ) ^ 2 - 1 := by
      push_cast [show 1 ≤ 4 * s ^ 2 by omega]
      ring
    have hcop : Int.gcd (s : ℤ) ((4 * s ^ 2 - 1 : ℕ) : ℤ) = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp ⟨4 * s, -1, by rw [hcast]; ring⟩
    refine ⟨4 * s ^ 2 - 1, hodd, ?_⟩
    rw [h_deg_le_s, jacobiSym.mul_left, jacobiSym.at_neg_one hodd,
        jacobiSym.pow_left, jacobiSym.sq_one hcop,
      ZMod.χ₄_nat_three_mod_four (by omega)]
    norm_num
  · simp only [not_forall] at hsq
    obtain ⟨p, hp, hodd⟩ := hsq
    have factorization_odd : Odd (Δ.natAbs.factorization p) := Nat.not_even_iff_odd.mp hodd
    have h_delta_bound : Δ = (p : ℤ) ^ Δ.natAbs.factorization p * (Δ.sign * (ordCompl[p] Δ.natAbs : ℕ)) := by
      calc Δ = Δ.sign * ((ordProj[p] Δ.natAbs * ordCompl[p] Δ.natAbs : ℕ) : ℤ) := by
            rw [Nat.ordProj_mul_ordCompl_eq_self, Int.sign_mul_natAbs]
        _ = _ := by push_cast; ring
    have hr0 := Nat.ordCompl_pos p quadratic_form_real_part_nonnegativity
    have hpr := Nat.not_dvd_ordCompl hp quadratic_form_real_part_nonnegativity
    generalize ordCompl[p] Δ.natAbs = r at h_delta_bound hr0 hpr
    generalize Δ.natAbs.factorization p = e at h_delta_bound factorization_odd
    obtain ⟨b, hb, left_kernel_of_one_minus_eps⟩ := jacobi_symbol_minus_one_existence hp hr0 hpr
    have hbo : Odd b := by
      rw [Nat.odd_iff]
      have := Nat.mod_mod_of_dvd b (show 2 ∣ 4 * r from ⟨2 * r, by ring⟩)
      omega
    have hc : (Δ.sign * (r : ℤ)).natAbs = r := by
      rw [Int.natAbs_mul, Int.natAbs_sign_of_ne_zero h0, one_mul, Int.natAbs_natCast]
    refine ⟨b, hbo, ?_⟩
    rw [h_delta_bound, jacobiSym.mul_left, jacobiSym.pow_left, left_kernel_of_one_minus_eps,
        factorization_odd.neg_one_pow, jacobiSym.mod_right _ hbo, hc, hb,
      jacobiSym.one_right, mul_one]

end jacobi_symbol_dirichlet_character

open jacobi_symbol_dirichlet_character NumberTheorySymbols in
theorem valuation_approximately_fixed_main : valuation_approximately_fixed := by
  intro Δ hΔ
  have h0 : Δ ≠ 0 := by
    rintro rfl
    exact hΔ ⟨0, by simp⟩
  obtain ⟨b, hb, left_kernel_of_one_minus_eps⟩ := nonsquare_jacobi_minus_one hΔ
  refine ⟨4 * Δ.natAbs, jacobi_dirichlet_character Δ h0, by have := Int.natAbs_ne_zero.mpr h0; omega, ?_, ?_⟩
  · intro h1
    have hg : Δ.gcd b = 1 := by
      by_contra hg
      rw [(jacobiSym.eq_zero_iff).mpr ⟨hb.pos.ne', hg⟩] at left_kernel_of_one_minus_eps
      norm_num at left_kernel_of_one_minus_eps
    have hu : IsUnit (b : ZMod (4 * Δ.natAbs)) :=
      (ZMod.isUnit_iff_coprime _ _).mpr (odd_coprime_to_4delta hb hg)
    have h := congrArg
      (fun χ : DirichletCharacter ℤ (4 * Δ.natAbs) => χ (b : ZMod (4 * Δ.natAbs))) h1
    rw [jacobi_character_evaluation, ite_eq_left hb, left_kernel_of_one_minus_eps, MulChar.one_apply hu] at h
    norm_num at h
  · intro x y hxy
    refine ⟨Int.natAbs_pos.mpr hxy, fun l hl hχ => ?_⟩
    rw [jacobi_character_evaluation] at hχ
    split_ifs at hχ with ho
    · exact pelley_parity_at_nonsquare_prime hl (ZMod.nonsquare_of_jacobiSym_eq_neg_one hχ) _ x y rfl
        (Int.natAbs_ne_zero.mpr hxy)

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
