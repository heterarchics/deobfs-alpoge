module

public import Proofs.formal_group_inverse
public import Proofs.eisenstein_gaussian_units
public import Proofs.valuation_coefficient_bounds
public import Proofs.j_invariant_special_curves
public import Proofs.elliptic_curve_torsion

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField PowerSeries WeierstrassCurve
open scoped Classical

private lemma valuation_of_natural_le_one_valuation_height_bounds_5 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (n : ℕ) : w.valuation K (n : K) ≤ 1 := by
  convert w.valuation_le_one (n : 𝓞 K) using 2
  simp

private lemma valuation_of_int_le_one {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (n : ℤ) : w.valuation K (n : K) ≤ 1 := by
  convert w.valuation_le_one (n : 𝓞 K) using 2
  simp

private lemma valuation_ge_one_of_product_eq_one_and_factor_le_one {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {x y : K} (hy : w.valuation K y ≤ 1)
    (h : w.valuation K (x * y) = 1) : 1 ≤ w.valuation K x := by
  rw [map_mul] at h
  calc (1 : _) = w.valuation K x * w.valuation K y := h.symm
    _ ≤ w.valuation K x * 1 := mul_le_mul' le_rfl hy
    _ = _ := mul_one _

private lemma valuation_le_one_of_quadratic_relation {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {x c d : K} (hc : w.valuation K c ≤ 1)
    (hd : w.valuation K d ≤ 1) (h : x ^ 2 = c + d * x) : w.valuation K x ≤ 1 := by
  by_contra hlt
  push Not at hlt
  have h3 : w.valuation K (d * x) ≤ w.valuation K x := by
    rw [map_mul]
    calc w.valuation K d * w.valuation K x ≤ 1 * w.valuation K x := mul_le_mul' hd le_rfl
      _ = _ := one_mul _
  have hsq : w.valuation K x * w.valuation K x ≤ w.valuation K x * 1 := by
    rw [← map_mul, ← pow_two, h, mul_one]
    exact (Valuation.map_add _ _ _).trans (max_le (hc.trans hlt.le) h3)
  have hx0 : (0 : _) < w.valuation K x := lt_trans zero_lt_one hlt
  exact absurd (le_of_mul_le_mul_left hsq hx0) (not_le.mpr hlt)

private lemma valuation_le_one_descends_via_power_map {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L))
    (w' : HeightOneSpectrum (𝓞 L')) {e : ℕ} (he : 0 < e)
    (complex_sign_to_zmod2 : ∀ x : L, w'.valuation L' (algebraMap L L' x) = w.valuation L x ^ e) {x : L}
    (h : w'.valuation L' (algebraMap L L' x) ≤ 1) : w.valuation L x ≤ 1 := by
  rw [complex_sign_to_zmod2] at h
  by_contra hlt
  push Not at hlt
  exact absurd h (not_le.mpr (one_lt_pow₀ hlt he.ne'))

private lemma valuation_le_one_of_integer_linear_combination {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {θ : K} (hθ : w.valuation K θ ≤ 1) (c d : ℤ) :
    w.valuation K ((c : K) + d * θ) ≤ 1 := by
  refine (Valuation.map_add _ _ _).trans (max_le (valuation_of_int_le_one w c) ?_)
  rw [map_mul]
  exact mul_le_one' (valuation_of_int_le_one w d) hθ

private lemma aeval_commutes_with_ofPowerSeries {K : Type} [Field K] (S : K⟦X⟧) (P : Polynomial K) :
    Polynomial.aeval (HahnSeries.ofPowerSeries ℤ K S) P =
      HahnSeries.ofPowerSeries ℤ K (Polynomial.aeval S P) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow]
    congr 1

private lemma preserved_under_ring_hom_valuation_height_bounds_5_2 {L L' : Type} [Field L] [Field L'] (f : L →+* L') {j₀ : ℤ} {u : L}
    {φ : L⟦X⟧} (h : modular_equation_condition (j₀ : L) u φ) : modular_equation_condition (j₀ : L') (f u) (PowerSeries.map f φ) := by
  obtain ⟨h0, h1, h2⟩ := h
  have hd : ∀ χ : L⟦X⟧, PowerSeries.map f (PowerSeries.derivative (R := L) χ) =
      PowerSeries.derivative (R := L') (PowerSeries.map f χ) := by
    intro χ
    ext n
    simp [PowerSeries.coeff_derivative, PowerSeries.coeff_map]
  refine ⟨?_, by rw [coeff_map, h1], ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h0,
      map_zero]
  rintro x y rfl rfl
  have := congrArg (PowerSeries.map f) (h2 _ _ rfl rfl)
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, hd, PowerSeries.map_X,
    map_intCast] at this
  rw [show (C (j₀ : L') : L'⟦X⟧) = (j₀ : L'⟦X⟧) from map_intCast C j₀]
  exact this

private lemma preserved_under_ring_hom_valuation_height_bounds_5_3 {L L' : Type} [Field L] [Field L'] (f : L →+* L') {p : ℕ}
    {j₀ : ℤ} {u : L} (h : cm_point_condition p j₀ u) : cm_point_condition p j₀ (f u) := by
  obtain ⟨a, b, θ, h | h⟩ := h
  · refine ⟨a, b, f θ, Or.inl ⟨h.1, ?_, h.2.2.1, ?_⟩⟩
    · simpa using congrArg f h.2.1
    · simpa using congrArg f h.2.2.2
  · refine ⟨a, b, f θ, Or.inr ⟨h.1, ?_, h.2.2.1, ?_⟩⟩
    · simpa using congrArg f h.2.1
    · simpa using congrArg f h.2.2.2

theorem main_result_hypothesis_chain_holds : hypothesis_chain_valuation_height_bounds_5_3 := by
  intro h_sigma_4 h_intro_30 h_intro_param h_intro_14 h_obtain_2 hb_applied h_intro_65 hAI L _ _ w p j₀ u φ hp h5 h_not_in_ideal_2 h_nonzero_conductor h_intro_b
  obtain ⟨a, b, θ, p_j_eq_two_false⟩ := id h_nonzero_conductor
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases p_j_eq_two_false with h | h
    · exact Or.inr h.1
    · exact Or.inl h.1
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have valuation_bound_7 : w.valuation L 6 ≤ 1 := by exact_mod_cast valuation_of_natural_le_one_valuation_height_bounds_5 w 6
  have le_self_pow_six : w.valuation L 6 = 1 :=
    le_antisymm valuation_bound_7 (valuation_ge_one_of_product_eq_one_and_factor_le_one w (valuation_of_natural_le_one_valuation_height_bounds_5 w p) h_not_in_ideal_2)
  have hvp : w.valuation L (p : L) = 1 :=
    le_antisymm (valuation_of_natural_le_one_valuation_height_bounds_5 w p)
      (valuation_ge_one_of_product_eq_one_and_factor_le_one w valuation_bound_7 (by rwa [mul_comm] at h_not_in_ideal_2))
  have hm1 : w.valuation L (-1) ≤ 1 := by simp
  have aeval_eq_theta : w.valuation L θ ≤ 1 := by
    rcases p_j_eq_two_false with ⟨-, hθ, -⟩ | ⟨-, hθ, -⟩
    · exact valuation_le_one_of_quadratic_relation w (d := 0) hm1 (by simp) (by linear_combination hθ)
    · exact valuation_le_one_of_quadratic_relation w hm1 hm1 (by linear_combination hθ)
  have hu1 : w.valuation L u = 1 := by
    rcases p_j_eq_two_false with ⟨-, hθ, hab, hu⟩ | ⟨-, hθ, hab, hu⟩
    · have z_decomposition : ((a : L) + b * θ) * ((a : L) - b * θ) = p := by
        have : ((a ^ 2 + b ^ 2 : ℤ) : L) = ((p : ℤ) : L) := by rw [hab]
        push_cast at this
        linear_combination this - (b : L) ^ 2 * hθ
      have v_le_bound_expr : (p : L) ^ 2 * (u * ((a : L) - b * θ) ^ 4 - p ^ 2) = 0 := by
        linear_combination ((a : L) - b * θ) ^ 4 * hu + ((((a : L) + b * θ) ^ 3 *
          ((a : L) - b * θ) ^ 3) + (((a : L) + b * θ) ^ 2 * ((a : L) - b * θ) ^ 2) * p +
          (((a : L) + b * θ) * ((a : L) - b * θ)) * p ^ 2 + (p : L) ^ 3) * z_decomposition
      have h_integral_bound : u * (((a : L) - b * θ) ^ 4 / p ^ 2) = 1 := by
        rcases mul_eq_zero.mp v_le_bound_expr with h | h
        · exact absurd h (pow_ne_zero 2 hp0)
        · field_simp
          linear_combination h
      have hzb : w.valuation L ((a : L) - b * θ) ≤ 1 := by
        have := valuation_le_one_of_integer_linear_combination w aeval_eq_theta a (-b)
        push_cast at this
        simpa [sub_eq_add_neg] using this
      have bound_monotone_exponent : w.valuation L (u * p ^ 2) ≤ 1 := by
        rw [hu, map_pow]
        exact pow_le_one' (valuation_le_one_of_integer_linear_combination w aeval_eq_theta a b) 4
      refine le_antisymm ?_ (valuation_ge_one_of_product_eq_one_and_factor_le_one w ?_ (by rw [h_integral_bound, map_one]))
      · rwa [map_mul, map_pow, hvp, one_pow, mul_one] at bound_monotone_exponent
      · rw [map_div₀, map_pow, map_pow, hvp, one_pow, div_one]
        exact pow_le_one' hzb 4
    · have z_decomposition : ((a : L) + b * θ) * ((a : L) - b - b * θ) = p := by
        have : ((a ^ 2 - a * b + b ^ 2 : ℤ) : L) = ((p : ℤ) : L) := by rw [hab]
        push_cast at this
        linear_combination this - (b : L) ^ 2 * hθ
      have v_le_bound_expr : (p : L) ^ 3 * (u * ((a : L) - b - b * θ) ^ 6 - p ^ 3) = 0 := by
        linear_combination ((a : L) - b - b * θ) ^ 6 * hu + ((((a : L) + b * θ) *
          ((a : L) - b - b * θ)) ^ 5 + (((a : L) + b * θ) * ((a : L) - b - b * θ)) ^ 4 * p +
          (((a : L) + b * θ) * ((a : L) - b - b * θ)) ^ 3 * p ^ 2 +
          (((a : L) + b * θ) * ((a : L) - b - b * θ)) ^ 2 * p ^ 3 +
          (((a : L) + b * θ) * ((a : L) - b - b * θ)) * p ^ 4 + (p : L) ^ 5) * z_decomposition
      have h_integral_bound : u * (((a : L) - b - b * θ) ^ 6 / p ^ 3) = 1 := by
        rcases mul_eq_zero.mp v_le_bound_expr with h | h
        · exact absurd h (pow_ne_zero 3 hp0)
        · field_simp
          linear_combination h
      have hzb : w.valuation L ((a : L) - b - b * θ) ≤ 1 := by
        have := valuation_le_one_of_integer_linear_combination w aeval_eq_theta (a - b) (-b)
        push_cast at this
        simpa [sub_eq_add_neg] using this
      have bound_monotone_exponent : w.valuation L (u * p ^ 3) ≤ 1 := by
        rw [hu, map_pow]
        exact pow_le_one' (valuation_le_one_of_integer_linear_combination w aeval_eq_theta a b) 6
      refine le_antisymm ?_ (valuation_ge_one_of_product_eq_one_and_factor_le_one w ?_ (by rw [h_integral_bound, map_one]))
      · rwa [map_mul, map_pow, hvp, one_pow, mul_one] at bound_monotone_exponent
      · rw [map_div₀, map_pow, map_pow, hvp, one_pow, div_one]
        exact pow_le_one' hzb 6
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu1
  have h_siegel_exists : θ ≠ 0 := by
    rintro rfl
    rcases p_j_eq_two_false with ⟨-, hθ, -⟩ | ⟨-, hθ, -⟩ <;> norm_num at hθ
  obtain ⟨L', _, _, _, w', e, -, -, s, he0, complex_sign_to_zmod2, -, -, hs, homogeneous_submodule_as_span⟩ :=
    h_intro_param L (weierstrass_curve_j0_t j₀ (0 : L)) w j₀ p (discriminant_nonzero_special_j hj) hp hj
      (fun h => c4_nonzero_when_j_1728 h) (fun h => c6_nonzero_when_j_0 h) le_self_pow_six
      (by rw [j_invariant_roundtrip hj]; exact valuation_of_int_le_one w j₀)
      (by rw [j_invariant_roundtrip hj, sub_self, map_zero]; exact zero_lt_one)
  set f := algebraMap L L' with hf
  have valuation_eq : w'.valuation L' (6 * p : L') = 1 := by
    have h := complex_sign_to_zmod2 (6 * p)
    rwa [h_not_in_ideal_2, one_pow, map_mul, map_ofNat, map_natCast] at h
  have h_valuation_eq_one_2 : w'.valuation L' 6 = 1 := by
    have h := complex_sign_to_zmod2 6
    rwa [le_self_pow_six, one_pow, map_ofNat] at h
  have h_theta_sq_eq_neg_one : (j₀ = 1728 ∧ f θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
      (j₀ = 0 ∧ f θ ^ 2 + f θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p) := by
    rcases p_j_eq_two_false with ⟨h1, hθ, hab, -⟩ | ⟨h1, hθ, hab, -⟩
    · exact Or.inl ⟨h1, by simpa using congrArg f hθ, hab⟩
    · exact Or.inr ⟨h1, by simpa using congrArg f hθ, hab⟩
  have h_f_theta_ne_zero : f θ ≠ 0 := (map_ne_zero f).mpr h_siegel_exists
  have zeta_nonneg : (if j₀ = 1728 then f θ else f θ ^ 2) ≠ 0 := by
    split_ifs
    · exact h_f_theta_ne_zero
    · exact pow_ne_zero 2 h_f_theta_ne_zero
  obtain ⟨e₀, he₀⟩ := h_intro_30 L' (weierstrass_curve_j0_t j₀ (0 : L'))
    { u := Units.mk0 _ zeta_nonneg, r := 0, s := 0, t := 0 }
  have h_extend_w := variable_change_fixes_special_curve (K := L') hj (Units.mk0 _ zeta_nonneg)
    (fun h => by
      rcases h_theta_sq_eq_neg_one with ⟨-, hθ, -⟩ | ⟨h', -, -⟩
      · simp only [Units.val_mk0, h, ↓reduceIte]
        linear_combination (f θ ^ 2 - 1) * hθ
      · omega)
    (fun h => by
      rcases h_theta_sq_eq_neg_one with ⟨h', -, -⟩ | ⟨-, hθ, -⟩
      · omega
      · simp only [Units.val_mk0, show j₀ ≠ 1728 by omega, ↓reduceIte]
        linear_combination
          (f θ ^ 10 - f θ ^ 9 + f θ ^ 7 - f θ ^ 6 + f θ ^ 4 - f θ ^ 3 + f θ - 1) * hθ)
  generalize hW' : ({ u := Units.mk0 _ zeta_nonneg, r := 0, s := 0, t := 0 } : VariableChange L') •
    weierstrass_curve_j0_t j₀ (0 : L') = W' at e₀ he₀
  obtain rfl : W' = weierstrass_curve_j0_t j₀ (0 : L') := hW'.symm.trans h_extend_w
  have fiber_stalk_iso : ∀ P, P ≠ 0 → (e₀ P).xRep 0 = j0_scaled_x j₀ (f θ) (P.xRep 0) := by
    intro P hP
    rw [he₀ P hP]
    simp only [Units.val_mk0, j0_scaled_x, add_zero]
    rcases h_theta_sq_eq_neg_one with ⟨h', hθ, -⟩ | ⟨h', hθ, -⟩
    · simp only [h', ↓reduceIte]
      linear_combination (P.xRep 0) * hθ
    · simp only [show j₀ ≠ 1728 by omega, ↓reduceIte]
      linear_combination (f θ ^ 2 - f θ) * (P.xRep 0) * hθ
  obtain ⟨P, hPs, hP0⟩ := Finset.exists_mem_ne (s := s) (by rw [hs]; nlinarith [hp.two_le])
    (0 : (weierstrass_curve_j0_t j₀ (0 : L')).toAffine.Point)
  obtain ⟨a', b', l, Q, hprime, h_last_bound, ring_equiv_mul_div_identity, h_algebraic_closure_bound, hQx⟩ :=
    main_existence_of_torsion_point hp h5 h_theta_sq_eq_neg_one e₀ fiber_stalk_iso (torsion_point_order_special hj) P hP0 (homogeneous_submodule_as_span P hPs)
  have hpQ : p • Q = 0 := by rw [← h_algebraic_closure_bound]; exact addOrderOf_nsmul_eq_zero Q
  have h_val_le_one : ∀ i : ℕ, 0 < i → i < p → w'.valuation L' ((i • Q).xRep 0) ≤ 1 := by
    intro i hi hip
    have kernel_nonzero : i • Q ≠ 0 := by
      intro h
      have := addOrderOf_dvd_of_nsmul_eq_zero h
      rw [h_algebraic_closure_bound] at this
      exact absurd (Nat.le_of_dvd hi this) (by omega)
    have hpi : p • (i • Q) = 0 := by rw [smul_smul, mul_comm, ← smul_smul, hpQ, smul_zero]
    exact (h_intro_14 L' w' j₀ p s hj hp h5 valuation_eq hs homogeneous_submodule_as_span (i • Q) (i • Q) hpi hpi kernel_nonzero).1
  obtain ⟨T, x, h_bound_15, hx⟩ := h_obtain_2 L' j₀ p Q hj hp h5 h_algebraic_closure_bound
  have h_is_integral_4 : ∀ k : ℕ, 0 < k → k < p → ∀ n, w'.valuation L' (coeff n (x k)) ≤ 1 :=
    fun k hk hkp => (hx k hk hkp).2.2 inferInstance w' valuation_eq h_val_le_one
  have h_diag_neq_p : 1 < p := hp.one_lt
  obtain ⟨u', φ', h_mult_eq, hypothesis_h_2, hcong⟩ := hb_applied L' p j₀ a' b' l (f θ) T (x 1) (x l) hp h5 hprime
    h_bound_15 (by simpa using (hx 1 one_pos h_diag_neq_p).1) (hx l h_last_bound ring_equiv_mul_div_identity).1
    (by rw [(hx l h_last_bound ring_equiv_mul_div_identity).2.1, (hx 1 one_pos h_diag_neq_p).2.1, one_smul]; exact hQx)
  obtain ⟨G, hG, h_integrable_on_3⟩ := h_intro_65 L' w' j₀ p T hj hp h_valuation_eq_one_2
    (fun k hk hkp => ⟨x k, (hx k hk hkp).1, h_is_integral_4 k hk hkp⟩)
  obtain ⟨U, hU, h_bound_31, h_expansion⟩ := j_invariant_expansion_special (K := L') hj
  have h_val_two_eq_one : w'.valuation L' 2 = 1 := by
    refine le_antisymm (by exact_mod_cast valuation_of_natural_le_one_valuation_height_bounds_5 w' 2)
      (valuation_ge_one_of_product_eq_one_and_factor_le_one w' (y := 3) (by exact_mod_cast valuation_of_natural_le_one_valuation_height_bounds_5 w' 3) ?_)
    norm_num [h_valuation_eq_one_2]
  have h_valuation_eq_3 : w'.valuation L' 1728 = 1 := by
    rw [show (1728 : L') = 6 ^ 3 * 2 ^ 3 by norm_num, map_mul, map_pow, map_pow, h_valuation_eq_one_2, h_val_two_eq_one]
    norm_num
  have hu_prop : w'.valuation L' (constantCoeff U) = 1 := by
    rw [h_bound_31]
    split_ifs
    · exact h_valuation_eq_3
    · rw [Valuation.map_neg]; exact h_valuation_eq_3
  have h_valuation_coeff_bound : ∀ n, w'.valuation L' (coeff n φ') ≤ 1 := by
    refine valuation_bound_from_divisibility_valuation_height_bounds_5 w' (k := if j₀ = 1728 then 2 else 3)
      (by split_ifs <;> norm_num) rfl
      (fun n => ?_) hu_prop (G := G - (j₀ : L'⟦X⟧)) (fun n => ?_) (fun μ => ?_)
    · obtain ⟨z, hz⟩ := h_expansion n
      rw [hz]
      exact valuation_of_int_le_one w' z
    · rw [map_sub, ← map_intCast (C (R := L')) j₀, coeff_C]
      refine (Valuation.map_sub _ _ _).trans (max_le (h_integrable_on_3 n) ?_)
      split_ifs
      · exact valuation_of_int_le_one w' j₀
      · rw [map_zero]; exact zero_le
    · obtain ⟨g, hg⟩ := hcong μ
      rw [hG, hU] at hg
      have key : G - (j₀ : L'⟦X⟧) - Polynomial.aeval (X ^ (if j₀ = 1728 then 2 else 3) * U)
          (trunc μ φ') = (X ^ (if j₀ = 1728 then 2 else 3) * U) ^ μ * g := by
        apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
        rw [map_sub, map_sub, map_intCast, map_mul, map_pow, ← hg, aeval_commutes_with_ofPowerSeries]
      rw [key, mul_pow, ← pow_mul, mul_assoc]
      exact dvd_mul_right _ _
  have h_deriv_bound_2 : f u ≠ 0 := (map_ne_zero f).mpr hu0
  have interp_condition : modular_equation_condition (j₀ : L') (f u) (PowerSeries.map f φ) := preserved_under_ring_hom_valuation_height_bounds_5_2 f h_intro_b
  have huniq : ∀ (v : L') (χ₁ χ₂ : L'⟦X⟧), v ≠ 0 → modular_equation_condition (j₀ : L') v χ₁ →
      modular_equation_condition (j₀ : L') v χ₂ → χ₁ = χ₂ := by
    obtain ⟨P, -, hP⟩ := h_sigma_4 j₀ hj
    intro v χ₁ χ₂ boolean_component_weight h₁ h₂
    ext n
    rw [(hP L' v χ₁ boolean_component_weight).1 h₁ n, (hP L' v χ₂ boolean_component_weight).1 h₂ n]
  have hdesc : ∀ n, w'.valuation L' (coeff n (PowerSeries.map f φ)) ≤ 1 →
      w.valuation L (coeff n φ) ≤ 1 := by
    intro n h
    rw [coeff_map] at h
    exact valuation_le_one_descends_via_power_map w w' he0 complex_sign_to_zmod2 h
  rcases uniqueness_mod_p_result L' p j₀ (f u) u' hp (preserved_under_ring_hom_valuation_height_bounds_5_3 f h_nonzero_conductor) h_mult_eq with h | h
  · subst h
    intro n
    apply hdesc
    rw [huniq _ _ _ h_deriv_bound_2 interp_condition hypothesis_h_2]
    exact h_valuation_coeff_bound n
  · have h_u_prime_ne_zero : u' ≠ 0 := left_ne_zero_of_mul_eq_one h
    have hc0 : constantCoeff φ' = 0 := hypothesis_h_2.1
    have hunit : IsUnit (coeff 1 φ') := by rw [hypothesis_h_2.2.1]; exact h_u_prime_ne_zero.isUnit
    have hψ : PowerSeries.subst φ' (φ'.substInvOfIsUnit hunit) = X :=
      PowerSeries.subst_substInvOfIsUnit_left φ' hc0 hunit
    have h_11 := hAI L' j₀ u' φ' _ hj h_u_prime_ne_zero hypothesis_h_2 (constantCoeff_substInvOfIsUnit _ _) hψ
    rw [inv_eq_of_mul_eq_one_right h] at h_11
    intro n
    apply hdesc
    rw [huniq _ _ _ h_deriv_bound_2 interp_condition h_11]
    have valuation_increase : w'.valuation L' u' = 1 := by
      rw [← inv_eq_of_mul_eq_one_left h, map_inv₀, complex_sign_to_zmod2, hu1, one_pow, inv_one]
    refine valuation_bound_from_divisibility_valuation_height_bounds_5 w' one_pos (S := φ')
      (U := PowerSeries.mk fun n => coeff (n + 1) φ') ?_ (fun n => ?_) ?_ (G := X) (fun n => ?_)
      (fun μ => ?_) n
    · conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const φ']
      rw [hc0, map_zero, add_zero, pow_one]
    · rw [coeff_mk]
      exact h_valuation_coeff_bound (n + 1)
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, zero_add, hypothesis_h_2.2.1, valuation_increase]
    · rw [coeff_X]
      split_ifs
      · rw [map_one]
      · rw [map_zero]; exact zero_le
    · rw [one_mul]
      exact subst_trunc_divisibility hc0 hψ μ

end valuation_height_bounds_4
