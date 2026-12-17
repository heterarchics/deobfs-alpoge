module
public import Proofs.faltings_height_weierstrass

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds WeierstrassCurve

private def weierstrass_curve_ab_valuation_height_bounds_5_3 (a b : ℤ) : WeierstrassCurve ℤ := ⟨0, b - a, 0, -(a * b), 0⟩

private lemma c4_formula_ab (a b : ℤ) :
    (weierstrass_curve_ab_valuation_height_bounds_5_3 a b).c₄ = 16 * (a ^ 2 + a * b + b ^ 2) := by
  simp only [weierstrass_curve_ab_valuation_height_bounds_5_3, c₄, b₂, b₄]
  ring

private lemma discriminant_formula_ab (a b : ℤ) :
    (weierstrass_curve_ab_valuation_height_bounds_5_3 a b).Δ = 16 * (a * b * (a + b)) ^ 2 := by
  simp only [weierstrass_curve_ab_valuation_height_bounds_5_3, Δ, b₂, b₄, b₆, b₈]
  ring

private lemma coprime_c4_discriminant (a b : ℤ) (h : IsCoprime a b) :
    IsCoprime (a ^ 2 + a * b + b ^ 2) (a * b * (a + b)) := by
  refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
  · have h1 : IsCoprime (b ^ 2 + a * (a + b)) a := (h.symm.pow_left).add_mul_left_left (a + b)
    convert h1 using 1
    ring
  · have h1 : IsCoprime (a ^ 2 + b * (a + b)) b := (h.pow_left).add_mul_left_left (a + b)
    convert h1 using 1
    ring
  · have h2 : IsCoprime a (a + b) := by
      convert h.add_mul_left_right 1 using 1
      ring
    have h3 : IsCoprime b (a + b) := by
      convert h.symm.add_mul_left_right 1 using 1
      ring
    have h1 : IsCoprime (-(a * b) + (a + b) * (a + b)) (a + b) :=
      ((h2.mul_left h3).neg_left).add_mul_left_left (a + b)
    convert h1 using 1
    ring

private lemma divides_sixteen {m n g : ℤ} (h : IsCoprime m n) (h1 : g ∣ 16 * m)
    (h2 : g ∣ 16 * n ^ 2) : g ∣ 16 := by
  obtain ⟨u, w, huw⟩ := h.pow_right (n := 2)
  have e : (16 : ℤ) = u * (16 * m) + w * (16 * n ^ 2) := by linear_combination -16 * huw
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 w)

private lemma scaling_divisibility_bound (four_element_fin_vector Δ delta_prime Δ' : ℤ) (v : ℚ) (boolean_component_weight : v ≠ 0)
    (hc : (delta_prime : ℚ) = v ^ 4 * four_element_fin_vector) (hd : (Δ' : ℚ) = v ^ 12 * Δ) (hΔ : Δ ≠ 0)
    (hle : |Δ'| ≤ |Δ|) (hg : ∀ g : ℤ, g ∣ four_element_fin_vector → g ∣ Δ → g ∣ 16) :
    ∃ t : ℤ, (t = 1 ∨ t = 16) ∧ four_element_fin_vector = t * delta_prime ∧ Δ = t ^ 3 * Δ' := by
  have hvs : v * v.den = v.num := Rat.mul_den_eq_num v
  have hr0 : v.num ≠ 0 := Rat.num_ne_zero.mpr boolean_component_weight
  have h_main_bound_2 : v.num.natAbs.Coprime v.den := v.reduced
  have hcop : IsCoprime v.num (v.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using h_main_bound_2
  have h1 : delta_prime * (v.den : ℤ) ^ 4 = v.num ^ 4 * four_element_fin_vector := by
    have : (delta_prime : ℚ) * (v.den : ℚ) ^ 4 = (v.num : ℚ) ^ 4 * four_element_fin_vector := by
      rw [hc, ← hvs]
      ring
    exact_mod_cast this
  have h2 : Δ' * (v.den : ℤ) ^ 12 = v.num ^ 12 * Δ := by
    have : (Δ' : ℚ) * (v.den : ℚ) ^ 12 = (v.num : ℚ) ^ 12 * Δ := by
      rw [hd, ← hvs]
      ring
    exact_mod_cast this
  have eval2_homogeneous_scaling_compatible_embedding_lifting : (v.den : ℤ) ^ 4 ∣ four_element_fin_vector :=
    (hcop.symm.pow (m := 4) (n := 4)).dvd_of_dvd_mul_left ⟨delta_prime, by linear_combination -h1⟩
  have h_den_dvd_delta : (v.den : ℤ) ^ 12 ∣ Δ :=
    (hcop.symm.pow (m := 12) (n := 12)).dvd_of_dvd_mul_left ⟨Δ', by linear_combination -h2⟩
  have theorem_aux : (v.den : ℤ) ^ 4 ∣ Δ := (pow_dvd_pow _ (by norm_num)).trans h_den_dvd_delta
  have pow_k_eq_16 : v.den ^ 4 ∣ 16 := by exact_mod_cast hg _ eval2_homogeneous_scaling_compatible_embedding_lifting theorem_aux
  have pfaffian_as_determinant_of_submatrix : v.den ≤ 2 := by
    have h := Nat.le_of_dvd (by norm_num) pow_k_eq_16
    by_contra hlt
    push Not at hlt
    have : 3 ^ 4 ≤ v.den ^ 4 := Nat.pow_le_pow_left hlt 4
    omega
  have h_delta_abs_pos : 0 < |Δ| := abs_pos.mpr hΔ
  have habs : |Δ'| * (v.den : ℤ) ^ 12 = |v.num| ^ 12 * |Δ| := by
    have := congrArg abs h2
    simpa [abs_mul, abs_pow] using this
  have hrs : |v.num| ≤ v.den := by
    by_contra hlt
    push Not at hlt
    have hp : ((v.den : ℤ)) ^ 12 < |v.num| ^ 12 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    nlinarith [mul_lt_mul_of_pos_right hp h_delta_abs_pos,
      mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℤ) ≤ (v.den : ℤ) ^ 12)]
  have hrn : v.num.natAbs ≤ v.den := by
    rw [Int.abs_eq_natAbs] at hrs
    exact_mod_cast hrs
  have hden := v.den_pos
  have hr1 : v.num.natAbs = 1 := by
    have quadratic_form_real_part_nonnegativity : v.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr0
    generalize v.num.natAbs = n at quadratic_form_real_part_nonnegativity hrn h_main_bound_2
    generalize v.den = s at pfaffian_as_determinant_of_submatrix hrn h_main_bound_2 hden
    interval_cases s <;> interval_cases n <;> simp_all
  have h_r_le_r_pow4 : v.num ^ 4 = 1 := by
    rcases Int.natAbs_eq_iff.mp hr1 with h | h <;> rw [h] <;> norm_num
  have h_num_pow_eq_one : v.num ^ 12 = 1 := by
    rcases Int.natAbs_eq_iff.mp hr1 with h | h <;> rw [h] <;> norm_num
  refine ⟨(v.den : ℤ) ^ 4, ?_, by linear_combination -h1 - four_element_fin_vector * h_r_le_r_pow4, ?_⟩
  · generalize v.den = s at pfaffian_as_determinant_of_submatrix hden
    interval_cases s <;> norm_num
  · linear_combination -h2 - Δ * h_num_pow_eq_one

private lemma prime_factor_bound_valuation_height_bounds_5 (x k : ℤ) (n : ℕ) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k → p ≠ 2 → p ∣ n ∧ ¬ (p : ℤ) ∣ x) :
    discriminant_radical_bound_valuation_height_bounds_5 x k ≤ 4 * radical_diophantine_approximation_height_bounds n := by
  have delta_bound_hypothesis : 0 < radical_diophantine_approximation_height_bounds n := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  refine Nat.le_of_dvd (by positivity) ?_
  unfold discriminant_radical_bound_valuation_height_bounds_5
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun p => p = 2)]
  refine mul_dvd_mul ?_ ?_
  · rw [Finset.filter_eq']
    split_ifs
    · rw [Finset.prod_singleton]
      split_ifs <;> norm_num
    · simp
  · have e : ∀ p ∈ k.natAbs.primeFactors.filter (fun p => ¬ p = 2),
        (if (p : ℤ) ∣ x then p ^ 2 else p) = p := by
      intro p hp
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
      simp [(h p hp.1.1 (Int.natCast_dvd.mpr hp.1.2.1) hp.2).2]
    rw [Finset.prod_congr rfl e]
    refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact Nat.mem_primeFactors.mpr
      ⟨hp.1.1, (h p hp.1.1 (Int.natCast_dvd.mpr hp.1.2.1) hp.2).1, hn⟩

theorem main_theorem_10 : conjecture_coprime_weierstrass_existence := by
  intro a b c ha hb hab hc
  subst hc
  have hcop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  set E := weierstrass_curve_ab_valuation_height_bounds_5_3 (a : ℤ) (b : ℤ)
  have h_special_derivation : E.c₄ = 16 * ((a : ℤ) ^ 2 + a * b + b ^ 2) := c4_formula_ab _ _
  have disc_formula : E.Δ = 16 * ((a : ℤ) * b * (a + b)) ^ 2 := discriminant_formula_ab _ _
  have hm := coprime_c4_discriminant (a : ℤ) b hcop
  have h_disc_ne_zero : E.Δ ≠ 0 := by rw [disc_formula]; positivity
  classical
  have hS : ∃ k : ℕ, ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
      W.baseChange ℚ = C • E.baseChange ℚ ∧ W.Δ.natAbs = k :=
    ⟨_, 1, E, (one_smul _ _).symm, rfl⟩
  obtain ⟨C₀, W₀, h_min_model, hk⟩ := Nat.find_spec hS
  have exists_orthogonal_nilpotent_element : ∀ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
      W.baseChange ℚ = C • E.baseChange ℚ → W₀.Δ.natAbs ≤ W.Δ.natAbs := fun C W hW =>
    hk ▸ Nat.find_min' hS ⟨C, W, hW, rfl⟩
  have h_delta_bound_13 : |W₀.Δ| ≤ |E.Δ| := by
    have := exists_orthogonal_nilpotent_element 1 E (one_smul _ _).symm
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast this
  have hc₄ : (W₀.c₄ : ℚ) = ((C₀.u⁻¹ : ℚˣ) : ℚ) ^ 4 * (E.c₄ : ℚ) := by
    have := congrArg WeierstrassCurve.c₄ h_min_model
    rw [variableChange_c₄] at this
    simpa [baseChange, map_c₄] using this
  have hΔ : (W₀.Δ : ℚ) = ((C₀.u⁻¹ : ℚˣ) : ℚ) ^ 12 * (E.Δ : ℚ) := by
    have := congrArg WeierstrassCurve.Δ h_min_model
    rw [variableChange_Δ] at this
    simpa [baseChange, map_Δ] using this
  obtain ⟨t, ht, htc, htd⟩ := scaling_divisibility_bound E.c₄ E.Δ W₀.c₄ W₀.Δ _ (Units.ne_zero _) hc₄ hΔ
    h_disc_ne_zero h_delta_bound_13 fun g h1 h2 => by
      rw [h_special_derivation] at h1
      rw [disc_formula] at h2
      exact divides_sixteen hm h1 h2
  have w_delta_ne_zero : W₀.Δ ≠ 0 := by
    rintro h
    rw [h, mul_zero] at htd
    exact h_disc_ne_zero htd
  refine ⟨W₀, w_delta_ne_zero, ?_, ?_, ?_⟩
  · intro C W hW
    have h' : W.baseChange ℚ = (C * C₀) • E.baseChange ℚ := by rw [hW, h_min_model, mul_smul]
    have := exists_orthogonal_nilpotent_element _ _ h'
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast this
  · have hq : 0 < (a : ℤ) ^ 2 + a * b + b ^ 2 := by positivity
    have h_c_sq_bound : (a : ℤ) ^ 2 + a * b + b ^ 2 ≤ |W₀.c₄| := by
      rcases ht with rfl | rfl
      · rw [h_special_derivation, one_mul] at htc
        rw [← htc, abs_of_pos (by positivity)]
        linarith
      · rw [h_special_derivation] at htc
        have : W₀.c₄ = (a : ℤ) ^ 2 + a * b + b ^ 2 := by linarith
        rw [this, abs_of_pos hq]
    push_cast
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  · refine prime_factor_bound_valuation_height_bounds_5 _ _ _ (by positivity) fun p hp hpd hp2 => ?_
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h_not_dvd_sixteen : ¬ (p : ℤ) ∣ 16 := by
      intro pow_k_eq_16
      have h2 : (p : ℤ) ∣ 2 := hpz.dvd_of_dvd_pow (n := 4) (by norm_num at pow_k_eq_16 ⊢; exact pow_k_eq_16)
      have : p ∣ 2 := by exact_mod_cast h2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    have h_mul_ne_zero : (p : ℤ) ∣ 16 * ((a : ℤ) * b * (a + b)) ^ 2 := by
      rw [← disc_formula, htd]
      exact dvd_mul_of_dvd_right hpd _
    have hpn : (p : ℤ) ∣ (a : ℤ) * b * (a + b) :=
      hpz.dvd_of_dvd_pow ((hpz.dvd_or_dvd h_mul_ne_zero).resolve_left h_not_dvd_sixteen)
    refine ⟨by exact_mod_cast hpn, fun hpx => ?_⟩
    have hpc : (p : ℤ) ∣ 16 * ((a : ℤ) ^ 2 + a * b + b ^ 2) := by
      rw [← h_special_derivation, htc]
      exact dvd_mul_of_dvd_right hpx _
    have pm_intertwining_2 := (hpz.dvd_or_dvd hpc).resolve_left h_not_dvd_sixteen
    exact hpz.not_isUnit (hm.isUnit_of_dvd' pm_intertwining_2 hpn)

end valuation_height_bounds_4
