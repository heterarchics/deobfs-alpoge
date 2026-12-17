module
public import Proofs.factor_coefficient_bound
public import Proofs.bounded_poly_coefficients
public import Proofs.poly_composition_multiplicity

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

private lemma exists_integer_poly_lift_valuation_height_bounds_5 {P : ℚ[X]} {e H : ℕ} (h : poly_bounded_coeffs P e H) :
    ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = P ∧ q.natDegree ≤ e ∧ ∀ i, |q.coeff i| ≤ (H : ℤ) := by
  have hl : P ∈ lifts (Int.castRingHom ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩
  obtain ⟨q, hq⟩ := (mem_lifts P).mp hl
  refine ⟨q, hq, ?_, fun i => ?_⟩
  · rw [← natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int q, hq]
    exact h.1
  · obtain ⟨z, hz, h_witness_38⟩ := h.2 i
    have h_inv_ge_one : (q.coeff i : ℚ) = P.coeff i := by
      rw [← hq, coeff_map]
      rfl
    have : q.coeff i = z := by exact_mod_cast h_inv_ge_one.trans h_witness_38.symm
    rw [this]
    exact hz

def height_bound_formula_valuation_height_bounds_5 (e H : ℕ) : ℕ :=
  e * H * H + 2 ^ (e * e) * (e * e + 1) * ((e + 1) * H * ((e + 1) * H + 1) ^ e)

theorem height_bound_monotone_valuation_height_bounds_5_5 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    height_bound_formula_valuation_height_bounds_5 e H ≤ height_bound_formula_valuation_height_bounds_5 e' H' := by
  unfold height_bound_formula_valuation_height_bounds_5
  have h1 : 1 ≤ (e' + 1) * H' + 1 := Nat.le_add_left _ _
  gcongr

theorem height_bound_primitive_recursive : Primrec₂ height_bound_formula_valuation_height_bounds_5 := by
  have house_pow_le_pow_house : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hmul := Primrec.nat_mul
  have bound_add_diophantine_approximation_bounds_7 := Primrec.nat_add
  have he : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have hH : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have hee : Primrec fun p : ℕ × ℕ => p.1 * p.1 := hmul.comp he he
  have h_primrec : Primrec fun p : ℕ × ℕ => (p.1 + 1) * p.2 :=
    hmul.comp (bound_add_diophantine_approximation_bounds_7.comp he (Primrec.const 1)) hH
  have hc : Primrec fun p : ℕ × ℕ => (p.1 + 1) * p.2 * ((p.1 + 1) * p.2 + 1) ^ p.1 :=
    hmul.comp h_primrec (house_pow_le_pow_house.comp (bound_add_diophantine_approximation_bounds_7.comp h_primrec (Primrec.const 1)) he)
  have hm : Primrec fun p : ℕ × ℕ => 2 ^ (p.1 * p.1) * (p.1 * p.1 + 1) :=
    hmul.comp (house_pow_le_pow_house.comp (Primrec.const 2) hee) (bound_add_diophantine_approximation_bounds_7.comp hee (Primrec.const 1))
  exact bound_add_diophantine_approximation_bounds_7.comp (hmul.comp (hmul.comp he hH) hH) (hmul.comp hm hc)

theorem polynomial_composition_factorization {p g : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree) (hg : g.Separable)
    (asymptotic_coefficient_limit : ∀ z : ℂ, aeval z (derivative p) = 0 → aeval (aeval z p) g = 0) (hps : poly_bounded_coeffs p e H)
    (hgs : poly_bounded_coeffs g e H) :
    ∃ (κ : ℕ) (G : ℚ[X]), 0 < κ ∧ (Polynomial.C (κ : ℚ) * g).comp p = derivative p * G ∧ G.Separable ∧
      (∃ N : ℕ, (Polynomial.C (κ : ℚ) * g).comp p ∣ G ^ N) ∧
      poly_bounded_coeffs (Polynomial.C (κ : ℚ) * g) e (height_bound_formula_valuation_height_bounds_5 e H) ∧
      poly_bounded_coeffs G (e * e) (height_bound_formula_valuation_height_bounds_5 e H) := by
  obtain ⟨G₀, hG₀, hsep, N, hdvd⟩ := composition_factorization_instance p g hp1 hg asymptotic_coefficient_limit
  have hp' : derivative p ≠ 0 := by
    intro h
    have := congrArg natDegree (eq_C_of_derivative_eq_zero h)
    rw [natDegree_C] at this
    omega
  have hF0 : g.comp p ≠ 0 := by
    rw [hG₀]
    exact mul_ne_zero hp' hsep.ne_zero
  obtain ⟨f, hf, hfd, hfH⟩ := exists_integer_poly_lift_valuation_height_bounds_5 (hgs.comp hps)
  obtain ⟨d, hd, -, d_le_h⟩ := exists_integer_poly_lift_valuation_height_bounds_5 hps.predicate_closed_under_derivative
  have moller_character_formula : d ≠ 0 := by
    rintro rfl
    exact hp' (by rw [← hd, Polynomial.map_zero])
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    exact hF0 (by rw [← hf, Polynomial.map_zero])
  set κ := d.content.natAbs with hκ
  have h_obtained_6 : (κ : ℤ) = d.content := Int.natAbs_of_nonneg (Int.nonneg_of_normalize_eq_self normalize_content)
  have h_nonneg_expression : 0 < κ := Int.natAbs_pos.mpr (content_eq_zero_iff.not.mpr moller_character_formula)
  have h_kappa_exists : (κ : ℚ) ≠ 0 := by exact_mod_cast h_nonneg_expression.ne'
  have hdm : d.map (Int.castRingHom ℚ) = C (κ : ℚ) * d.primPart.map (Int.castRingHom ℚ) := by
    conv_lhs => rw [eq_C_content_mul_primPart d, ← h_obtained_6]
    simp [Polynomial.map_mul]
  obtain ⟨A, hA⟩ : d.primPart ∣ f := by
    rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (isPrimitive_primPart d), hf]
    refine ⟨C (κ : ℚ) * G₀, ?_⟩
    rw [hG₀, ← hd, hdm]
    ring
  set G := A.map (Int.castRingHom ℚ) with hG
  have h_deriv_eq : derivative p * G = C (κ : ℚ) * g.comp p := by
    rw [← hd, hdm, ← hf, hA, Polynomial.map_mul]
    ring
  have h_g_eq : G = C (κ : ℚ) * G₀ := by
    apply mul_left_cancel₀ hp'
    rw [h_deriv_eq, hG₀]
    ring
  have h_kappa_prop_2 : κ ≤ e * H := by
    have kernel_nonzero_3 : d.coeff d.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr moller_character_formula
    have h1 := Int.natAbs_le_of_dvd_ne_zero (content_dvd_coeff d.natDegree) kernel_nonzero_3
    have h2 : ((d.coeff d.natDegree).natAbs : ℤ) ≤ ((e * H : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      exact d_le_h _
    have h3 : (d.coeff d.natDegree).natAbs ≤ e * H := by exact_mod_cast h2
    exact h1.trans h3
  refine ⟨κ, G, h_nonneg_expression, ?_, ?_, ⟨N + 1, ?_⟩, ?_, ?_⟩
  · rw [mul_comp, C_comp, h_deriv_eq]
  · rw [h_g_eq]
    exact Separable.unit_mul (isUnit_C.mpr (Ne.isUnit h_kappa_exists)) hsep
  · rw [mul_comp, C_comp, pow_succ']
    refine mul_dvd_mul (by rw [h_g_eq]; exact dvd_mul_right _ _) (hdvd.trans (pow_dvd_pow_of_dvd ?_ N))
    rw [h_g_eq]
    exact dvd_mul_left _ _
  · have hC := hgs.bounded_int_scalar_mul (κ : ℤ)
    simp only [Int.cast_natCast, Int.natAbs_natCast] at hC
    refine hC.mono le_rfl ?_
    unfold height_bound_formula_valuation_height_bounds_5
    exact (Nat.mul_le_mul_right H h_kappa_prop_2).trans (Nat.le_add_right _ _)
  · refine ⟨natDegree_map_le.trans ((natDegree_le_of_dvd (Dvd.intro_left _ hA.symm) rational_in_zmultiples_implies_zero).trans hfd),
      fun i => ⟨A.coeff i, ?_, by rw [hG, coeff_map]; rfl⟩⟩
    refine (factor_coefficient_bound rational_in_zmultiples_implies_zero (by rw [hA, mul_comm]) hfd hfH i).trans ?_
    unfold height_bound_formula_valuation_height_bounds_5
    exact_mod_cast Nat.le_add_left _ _

end valuation_height_bounds_4
