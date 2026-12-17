import Proofs.kaehler_rank_formula

noncomputable section

namespace bounded_height_framework.valuation_derivation_framework

open Classical bounded_height_framework.derivation_valuation_complex Polynomial IntermediateField Module

namespace main_theorem_3

theorem gamma_decomposition_valuation_triviality_kernel (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, -valuation_int_part γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe,
    neg_neg]
  rfl

theorem lex_order_le_iff_lex_order_valuation_injectivity (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem second_component_multiplicative {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : valuation_int_part (γ * δ) = valuation_int_part γ + valuation_int_part δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  change -(ofLex (Multiplicative.toAdd a + Multiplicative.toAdd b)).2 = _
  simp only [ofLex_add, Prod.snd_add]
  ring

theorem one_valuation_int_part_algebraic_laws : valuation_int_part (1 : Γ) = 0 := by
  simp only [valuation_int_part, one_ne_zero, ↓reduceDIte]
  rfl

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_formula_via_exponential {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {g : F} (hg : g ≠ 0) :
    u g = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -valuation_int_part (u g))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  have h := gamma_decomposition_valuation_triviality_kernel (u g) ((Valuation.ne_zero_iff u).mpr hg)
  rwa [hu.1 g] at h

theorem bounded_by_norm_times {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    u g ≤ u h ↔ valuation_int_part (u h) ≤ valuation_int_part (u g) := by
  have e1 := valuation_formula_via_exponential hu hg
  have e2 := valuation_formula_via_exponential hu hh
  constructor
  · intro h1
    rw [e1, e2, lex_order_le_iff_lex_order_valuation_injectivity] at h1
    omega
  · intro h1
    rw [e1, e2, lex_order_le_iff_lex_order_valuation_injectivity]
    omega

theorem valuation_trivial_on_K_nonzero {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {c : K} (hc : c ≠ 0) :
    u (algebraMap K F c) = 1 := by
  have h0 : algebraMap K F c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [valuation_formula_via_exponential hu h0, hu.2 c]
  rfl

theorem valuation_trivial_on_K_le_one {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [valuation_trivial_on_K_nonzero hu hc]

theorem valuation_lt_one_iff_positive_measure {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {g : F} (hg : g ≠ 0) :
    u g < 1 ↔ 0 < valuation_int_part (u g) := by
  have h2 : u 1 ≤ u g ↔ valuation_int_part (u g) ≤ valuation_int_part (u 1) := bounded_by_norm_times hu one_ne_zero hg
  rw [map_one, one_valuation_int_part_algebraic_laws] at h2
  rw [← not_le, h2]
  omega

theorem valuation_measure_additive {u : Valuation F Γ} {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    valuation_int_part (u (g * h)) = valuation_int_part (u g) + valuation_int_part (u h) := by
  rw [map_mul, second_component_multiplicative ((Valuation.ne_zero_iff u).mpr hg) ((Valuation.ne_zero_iff u).mpr hh)]

end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

def lam {x : F} (hx : Transcendental K x) : RatFunc K →ₐ[K] F :=
  RatFunc.liftAlgHom (aeval x) (fun P hP => mem_nonZeroDivisors_of_ne_zero (by
    intro h0
    exact nonZeroDivisors.ne_zero hP
      ((transcendental_iff_injective.mp hx) (by rw [h0, map_zero]))))

theorem transcendental_evaluation_hom_injective {x : F} (hx : Transcendental K x) : Function.Injective (lam hx) :=
  RatFunc.liftAlgHom_injective _ (transcendental_iff_injective.mp hx)

theorem transcendental_evaluation_hom_on_polynomials {x : F} (hx : Transcendental K x) (P : K[X]) :
    lam hx (algebraMap K[X] (RatFunc K) P) = aeval x P := by
  have h := RatFunc.liftAlgHom_apply_div (K := K) (aeval x)
    (fun P hP => mem_nonZeroDivisors_of_ne_zero (by
      intro h0
      exact nonZeroDivisors.ne_zero hP
        ((transcendental_iff_injective.mp hx) (by rw [h0, map_zero])))) P 1
  simp only [map_one, div_one] at h
  exact h

theorem transcendental_evaluation_hom_sends_X_to_x {x : F} (hx : Transcendental K x) : lam hx RatFunc.X = x := by
  rw [← RatFunc.algebraMap_X, transcendental_evaluation_hom_on_polynomials, aeval_X]

theorem transcendental_evaluation_hom_on_constants {x : F} (hx : Transcendental K x) (c : K) :
    lam hx (RatFunc.C c) = algebraMap K F c := by
  rw [← RatFunc.algebraMap_eq_C]
  exact AlgHom.commutes _ _

theorem transcendental_evaluation_hom_formula {x : F} (hx : Transcendental K x) (r : RatFunc K) :
    lam hx r = aeval x r.num / aeval x r.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [map_div₀, transcendental_evaluation_hom_on_polynomials, transcendental_evaluation_hom_on_polynomials]

theorem aeval_nonzero_at_transcendental {x : F} (hx : Transcendental K x) {P : K[X]} (hP : P ≠ 0) : aeval x P ≠ 0 := by
  intro h0
  exact hP ((transcendental_iff_injective.mp hx) (by rw [h0, map_zero]))

theorem quadratic_in_P_nonvanishing (P Q W : K[X]) (hQ : Q ≠ 0) (hW : W.natDegree ≤ 1) :
    P ^ 2 + W * P * Q - X ^ 3 * Q ^ 2 ≠ 0 := by
  intro h
  have hR : (X ^ 3 * Q ^ 2 : K[X]).natDegree = 3 + 2 * Q.natDegree := by
    rw [natDegree_mul (by simp) (pow_ne_zero _ hQ), natDegree_X_pow, natDegree_pow]
  have hL : P ^ 2 + W * P * Q = X ^ 3 * Q ^ 2 := by linear_combination h
  have h2 : (P ^ 2).natDegree = 2 * P.natDegree := by rw [natDegree_pow]
  have h3 : (W * P * Q).natDegree ≤ 1 + P.natDegree + Q.natDegree := by
    calc (W * P * Q).natDegree ≤ (W * P).natDegree + Q.natDegree := natDegree_mul_le
      _ ≤ W.natDegree + P.natDegree + Q.natDegree := by
          have := natDegree_mul_le (p := W) (q := P); omega
      _ ≤ _ := by omega
  rcases lt_or_ge (W * P * Q).natDegree (P ^ 2).natDegree with hlt | independent_on_Z
  · have := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [hL, hR, h2] at this
    omega
  · have := natDegree_add_le (P ^ 2) (W * P * Q)
    rw [hL, hR, max_eq_right independent_on_Z] at this
    omega

variable {D : Derivation K F F} {α : K} {x y : F}

theorem evaluation_hom_avoids_y (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (r : RatFunc K) : lam hd.free r ≠ y := by
  intro hr
  have h1 : r ^ 2 + (algebraMap K (RatFunc K) α * RatFunc.X + 1) * r - RatFunc.X ^ 3 = 0 := by
    apply transcendental_evaluation_hom_injective hd.free
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_zero, AlgHom.commutes, transcendental_evaluation_hom_sends_X_to_x, hr]
    linear_combination hd.eq
  have hQ : r.denom ≠ 0 := r.denom_ne_zero
  have hQ' : algebraMap K[X] (RatFunc K) r.denom ≠ 0 := by
    simpa using hQ
  apply quadratic_in_P_nonvanishing r.num r.denom (C α * X + 1) hQ (by compute_degree)
  apply (IsFractionRing.injective K[X] (RatFunc K))
  rw [← RatFunc.num_div_denom r] at h1
  field_simp at h1
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_zero, RatFunc.algebraMap_C,
    RatFunc.algebraMap_X]
  simp only [RatFunc.algebraMap_eq_C] at h1 ⊢
  linear_combination h1

theorem indep_pair_indep (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (a b : RatFunc K)
    (h : lam hd.free a + lam hd.free b * y = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simp only [map_zero, zero_mul, add_zero] at h
    exact ⟨(map_eq_zero_iff _ (transcendental_evaluation_hom_injective hd.free)).mp h, rfl⟩
  · exfalso
    apply evaluation_hom_avoids_y hd (-a / b)
    have hb' : lam hd.free b ≠ 0 := (map_ne_zero_iff _ (transcendental_evaluation_hom_injective hd.free)).mpr hb
    rw [map_div₀, map_neg]
    field_simp
    linear_combination -h

theorem e_ne_zero_x [CharZero K] (hd : elliptic_curve_data_valuation_derivation_framework D α x y) : 2 * y + algebraMap K F α * x + 1 ≠ 0 := by
  intro h
  have := (indep_pair_indep hd (algebraMap K (RatFunc K) α * RatFunc.X + 1) 2
    (by simp only [map_add, map_mul, AlgHom.commutes, transcendental_evaluation_hom_sends_X_to_x, map_one, map_ofNat]
        linear_combination h)).2
  exact two_ne_zero this

theorem derivative_y_cubic_relation [CharZero K] (hd : elliptic_curve_data_valuation_derivation_framework D α x y) : D y = 3 * x ^ 2 - algebraMap K F α * y := by
  have h := congrArg D hd.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, hd.field] at h
  apply mul_left_cancel₀ (e_ne_zero_x hd)
  push_cast at h
  linear_combination h
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem matrix_image (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (g : F) :
    ∃ a b : RatFunc K, g = lam hd.free a + lam hd.free b * y := by
  have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
      algebraMap K F α * x + 1 := by simp [transcendental_evaluation_hom_sends_X_to_x, transcendental_evaluation_hom_on_constants]
  let S : Subalgebra K F :=
    { carrier := {g | ∃ a b : RatFunc K, g = lam hd.free a + lam hd.free b * y}
      mul_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        refine ⟨a * c + b * d * RatFunc.X ^ 3,
          a * d + b * c - b * d * (algebraMap K (RatFunc K) α * RatFunc.X + 1), ?_⟩
        simp only [map_add, map_mul, map_sub, map_pow, transcendental_evaluation_hom_sends_X_to_x, hW]
        linear_combination (lam hd.free b * lam hd.free d) * hd.eq
      add_mem' := by
        rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
        exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
      algebraMap_mem' := fun c => ⟨algebraMap K (RatFunc K) c, 0, by simp [transcendental_evaluation_hom_on_constants]⟩ }
  have hinv : ∀ g ∈ S, g⁻¹ ∈ S := by
    rintro _ ⟨a, b, rfl⟩
    by_cases h0 : lam hd.free a + lam hd.free b * y = 0
    · rw [h0, inv_zero]
      exact ⟨0, 0, by simp⟩
    have hc : lam hd.free (a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
        lam hd.free (-b) * y ≠ 0 := by
      intro h1
      obtain ⟨h2, h3⟩ := indep_pair_indep hd _ _ h1
      have hb : b = 0 := neg_eq_zero.mp h3
      rw [hb, zero_mul, sub_zero] at h2
      apply h0
      rw [h2, hb]
      simp
    have hN : lam hd.free (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) -
        b ^ 2 * RatFunc.X ^ 3) = (lam hd.free a + lam hd.free b * y) *
        (lam hd.free (a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
          lam hd.free (-b) * y) := by
      simp only [map_sub, map_mul, map_pow, map_neg, transcendental_evaluation_hom_sends_X_to_x, hW]
      linear_combination (lam hd.free b) ^ 2 * hd.eq
    refine ⟨(a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) /
        (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) - b ^ 2 * RatFunc.X ^ 3),
      -b / (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) - b ^ 2 * RatFunc.X ^ 3),
      ?_⟩
    rw [map_div₀, map_div₀, hN, div_mul_eq_mul_div, ← add_div]
    field_simp
    rw [eq_comm, div_self]
    rwa [mul_comm y]
  have hle : K⟮x, y⟯ ≤ S.toIntermediateField hinv := by
    rw [adjoin_le_iff]
    intro z hz
    rcases hz with rfl | rfl
    · exact ⟨RatFunc.X, 0, by simp [transcendental_evaluation_hom_sends_X_to_x]⟩
    · exact ⟨0, 1, by simp⟩
  have hg : g ∈ K⟮x, y⟯ := by rw [hd.gen]; trivial
  obtain ⟨a, b, h⟩ := hle hg
  exact ⟨a, b, h⟩

def reindex_multiset_element (r : RatFunc K) : RatFunc K :=
  (algebraMap K[X] (RatFunc K) (derivative r.num) * algebraMap K[X] (RatFunc K) r.denom -
    algebraMap K[X] (RatFunc K) r.num * algebraMap K[X] (RatFunc K) (derivative r.denom)) /
    algebraMap K[X] (RatFunc K) r.denom ^ 2

theorem derivation_of_lam_via_rational_derivative {x : F} (hx : Transcendental K x) (D : Derivation K F F) (r : RatFunc K) :
    D (lam hx r) = lam hx (reindex_multiset_element r) * D x := by
  have hQ : aeval x r.denom ≠ 0 := aeval_nonzero_at_transcendental hx r.denom_ne_zero
  rw [transcendental_evaluation_hom_formula, Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval]
  simp only [reindex_multiset_element, map_div₀, map_sub, map_mul, map_pow, transcendental_evaluation_hom_on_polynomials, smul_eq_mul]
  field_simp

theorem rational_derivative_zero_implies_constant [CharZero K] (r : RatFunc K) (h : reindex_multiset_element r = 0) :
    ∃ c : K, r = algebraMap K (RatFunc K) c := by
  have hQ : algebraMap K[X] (RatFunc K) r.denom ≠ 0 := by simpa using r.denom_ne_zero
  have h1 : derivative r.num * r.denom - r.num * derivative r.denom = 0 := by
    apply RatFunc.algebraMap_injective K
    rw [reindex_multiset_element, div_eq_zero_iff] at h
    rcases h with h | h
    · simpa [map_sub, map_mul] using h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h) hQ
  have h2 : r.denom ∣ derivative r.denom * r.num :=
    ⟨derivative r.num, by linear_combination -h1⟩
  have h3 : r.denom ∣ derivative r.denom :=
    (RatFunc.isCoprime_num_denom r).symm.dvd_of_dvd_mul_right h2
  have h4 : derivative r.denom = 0 := Polynomial.dvd_derivative_iff.mp h3
  have h5 : derivative r.num = 0 := by
    rw [h4, mul_zero, sub_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_right r.denom_ne_zero
  have reduction_coordinate_height_dichotomy := Polynomial.derivative_eq_zero.mp h5
  have h7 := Polynomial.derivative_eq_zero.mp h4
  have z_sub_x_ne_zero : r.denom = 1 := (Polynomial.Monic.natDegree_eq_zero (RatFunc.monic_denom r)).mp h7
  refine ⟨r.num.coeff 0, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [z_sub_x_ne_zero, eq_C_of_natDegree_eq_zero reduction_coordinate_height_dichotomy, map_one, div_one, RatFunc.algebraMap_C,
    RatFunc.algebraMap_eq_C, coeff_C_zero]
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem cubic_polynomial_square_divides_zero (P Q f : K[X]) (c : K) (hQ : Q ≠ 0) (hf : f.natDegree = 3)
    (h : P ^ 2 * f = C c * Q ^ 2) : P = 0 := by
  by_contra hP
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hf
    omega
  have hL : (P ^ 2 * f).natDegree = 2 * P.natDegree + 3 := by
    rw [natDegree_mul (pow_ne_zero _ hP) rational_in_zmultiples_implies_zero, natDegree_pow, hf]
  by_cases hc : c = 0
  · rw [hc, C_0, zero_mul] at h
    exact mul_ne_zero (pow_ne_zero _ hP) rational_in_zmultiples_implies_zero h
  · have hR : (C c * Q ^ 2).natDegree = 2 * Q.natDegree := by
      rw [natDegree_C_mul hc, natDegree_pow]
    rw [h, hR] at hL
    omega

theorem rational_derivative_zero_is_zero : reindex_multiset_element (0 : RatFunc K) = 0 := by simp [reindex_multiset_element]

theorem kernel_of_derivation_is_base_field [CharZero K] (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (g : F) (hg : D g = 0) :
    ∃ c : K, g = algebraMap K F c := by
  obtain ⟨a, b, rfl⟩ := matrix_image hd g
  have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
      algebraMap K F α * x + 1 := by simp [transcendental_evaluation_hom_sends_X_to_x, transcendental_evaluation_hom_on_constants]
  have he := e_ne_zero_x hd
  have key : lam hd.free (reindex_multiset_element a * (algebraMap K (RatFunc K) α * RatFunc.X + 1) +
      2 * RatFunc.X ^ 3 * reindex_multiset_element b + 3 * RatFunc.X ^ 2 * b) +
      lam hd.free (2 * reindex_multiset_element a - (algebraMap K (RatFunc K) α * RatFunc.X + 1) * reindex_multiset_element b -
        algebraMap K (RatFunc K) α * b) * y = 0 := by
    rw [← hg]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, derivation_of_lam_via_rational_derivative hd.free D, hd.field, derivative_y_cubic_relation hd,
      map_mul, map_sub, map_pow, map_ofNat, transcendental_evaluation_hom_sends_X_to_x, hW, AlgHom.commutes]
    linear_combination (-2 * lam hd.free (reindex_multiset_element b)) * hd.eq
  obtain ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm⟩ := indep_pair_indep hd _ _ key
  have K1 := congrArg (lam hd.free) product_le_c_m_sq_both_le_m
  have K2 := congrArg (lam hd.free) product_le_c_m_sq_one_le_cm
  simp only [map_add, map_mul, map_sub, map_pow, map_ofNat, transcendental_evaluation_hom_sends_X_to_x, hW, AlgHom.commutes,
    map_zero] at K1 K2
  have h4 : D (4 : F) = 0 := by
    have := D.map_algebraMap (4 : K)
    rwa [map_ofNat] at this
  have hD0 : D (lam hd.free (b ^ 2 * ((algebraMap K (RatFunc K) α * RatFunc.X + 1) ^ 2 +
      4 * RatFunc.X ^ 3))) = 0 := by
    simp only [map_mul, map_pow, map_add, map_ofNat, hW, transcendental_evaluation_hom_sends_X_to_x]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_add, map_mul, smul_eq_mul,
      nsmul_eq_mul, derivation_of_lam_via_rational_derivative hd.free D, hd.field, Derivation.map_algebraMap, map_ofNat,
      Derivation.map_one_eq_zero, h4]
    push_cast
    linear_combination (4 * (2 * y + algebraMap K F α * x + 1) * lam hd.free b) * K1 -
      (2 * (2 * y + algebraMap K F α * x + 1) * lam hd.free b * (algebraMap K F α * x + 1)) * K2
  rw [derivation_of_lam_via_rational_derivative hd.free D, hd.field] at hD0
  have hr := (map_eq_zero_iff _ (transcendental_evaluation_hom_injective hd.free)).mp ((mul_eq_zero.mp hD0).resolve_right he)
  obtain ⟨c, hc⟩ := rational_derivative_zero_implies_constant _ hr
  have hb : b = 0 := by
    have hQ' : algebraMap K[X] (RatFunc K) b.denom ≠ 0 := by simpa using b.denom_ne_zero
    have coefficients_realizable_as_mvpolynomials : b.num ^ 2 * ((C α * X + 1) ^ 2 + 4 * X ^ 3) = C c * b.denom ^ 2 := by
      apply RatFunc.algebraMap_injective K
      rw [← RatFunc.num_div_denom b] at hc
      field_simp at hc
      simp only [map_add, map_mul, map_pow, map_one, map_ofNat, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X]
      simp only [RatFunc.algebraMap_eq_C] at hc
      linear_combination hc
    have := cubic_polynomial_square_divides_zero _ _ _ c b.denom_ne_zero (by compute_degree!) coefficients_realizable_as_mvpolynomials
    exact RatFunc.num_eq_zero_iff.mp this
  subst hb
  have ha : reindex_multiset_element a = 0 := by
    have : (2 : RatFunc K) * reindex_multiset_element a = 0 := by
      simp only [rational_derivative_zero_is_zero, mul_zero, sub_zero] at product_le_c_m_sq_one_le_cm
      linear_combination product_le_c_m_sq_one_le_cm
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  obtain ⟨c, rfl⟩ := rational_derivative_zero_implies_constant a ha
  exact ⟨c, by simp [transcendental_evaluation_hom_on_constants]⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_bounded_on_adjoin_valuation_triviality_kernel {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {p q : F} (hp : u p ≤ 1) (hq : u q ≤ 1) :
    ∀ a ∈ Algebra.adjoin K {p, q}, u a ≤ 1 := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem z hz => rcases hz with rfl | rfl <;> assumption
  | algebraMap c => exact valuation_trivial_on_K_le_one hu c
  | add a b _ _ ha hb => exact (u.map_add a b).trans (max_le ha hb)
  | mul a b _ _ ha hb => rw [map_mul]; exact mul_le_one' ha hb

theorem derivation_preserves_adjoin_valuation_triviality_kernel (D : Derivation K F F) {p q : F} (hp : D p ∈ Algebra.adjoin K {p, q})
    (hq : D q ∈ Algebra.adjoin K {p, q}) :
    ∀ a ∈ Algebra.adjoin K {p, q}, D a ∈ Algebra.adjoin K {p, q} := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem z hz => rcases hz with rfl | rfl <;> assumption
  | algebraMap c => rw [D.map_algebraMap]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem adjoin_element_decomposition {p q : F} (p0 q0 : K) :
    ∀ a ∈ Algebra.adjoin K {p, q}, ∃ c : K, ∃ A ∈ Algebra.adjoin K {p, q},
      ∃ B ∈ Algebra.adjoin K {p, q},
      a = algebraMap K F c + (p - algebraMap K F p0) * A + (q - algebraMap K F q0) * B := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with rfl | rfl
    · exact ⟨p0, 1, one_mem _, 0, zero_mem _, by ring⟩
    · exact ⟨q0, 0, zero_mem _, 1, one_mem _, by ring⟩
  | algebraMap c => exact ⟨c, 0, zero_mem _, 0, zero_mem _, by ring⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, A, hA, B, hB, rfl⟩ := ha
    obtain ⟨c', A', hA', B', hB', rfl⟩ := hb
    exact ⟨c + c', A + A', add_mem hA hA', B + B', add_mem hB hB', by rw [map_add]; ring⟩
  | mul a b _ hb' ha hb =>
    obtain ⟨c, A, hA, B, hB, rfl⟩ := ha
    obtain ⟨c', A', hA', B', hB', rfl⟩ := hb
    refine ⟨c * c', A * (algebraMap K F c' + (p - algebraMap K F p0) * A' +
        (q - algebraMap K F q0) * B') + algebraMap K F c * A',
      add_mem (mul_mem hA hb') (mul_mem (Subalgebra.algebraMap_mem _ c) hA'),
      B * (algebraMap K F c' + (p - algebraMap K F p0) * A' + (q - algebraMap K F q0) * B') +
        algebraMap K F c * B',
      add_mem (mul_mem hB hb') (mul_mem (Subalgebra.algebraMap_mem _ c) hB'), ?_⟩
    rw [map_mul]
    ring

theorem product_lt_one {a b : Γ} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_right' hb) ha

theorem valuation_bound_via_shift {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {p : F} {p0 : K}
    (h : u (p - algebraMap K F p0) ≤ 1) : u p ≤ 1 := by
  have e : p = (p - algebraMap K F p0) + algebraMap K F p0 := by ring
  rw [e]
  exact (u.map_add _ _).trans (max_le h (valuation_trivial_on_K_le_one hu p0))
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem adjoin_subalgebra {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) (D : Derivation K F F) {p q π : F}
    {p0 q0 : K} (intertwining_structured_decomposition_partition_3 : u (p - algebraMap K F p0) < 1) (q_ne_zero_2 : u (q - algebraMap K F q0) < 1)
    (pi_ne_zero_2 : π ≠ 0) (hπ : u π < 1) {S1 T1 kth_power_subalgebra_galois_action iterated_tower_bounds : F}
    (hS1 : S1 ∈ Algebra.adjoin K {p, q}) (analytic_approx : T1 ∈ Algebra.adjoin K {p, q})
    (hS2 : kth_power_subalgebra_galois_action ∈ Algebra.adjoin K {p, q}) (iterated_tower_bounds_2 : iterated_tower_bounds ∈ Algebra.adjoin K {p, q})
    (hu1 : u S1 = 1) (hu2 : u kth_power_subalgebra_galois_action = 1)
    (h1 : (p - algebraMap K F p0) * S1 = π * T1) (h2 : (q - algebraMap K F q0) * kth_power_subalgebra_galois_action = π * iterated_tower_bounds)
    (fraction_surj : ∀ g, ∃ a ∈ Algebra.adjoin K {p, q}, ∃ b ∈ Algebra.adjoin K {p, q}, g = a / b)
    (h_prime_2 : D p ∈ Algebra.adjoin K {p, q}) (h_bound_20 : D q ∈ Algebra.adjoin K {p, q}) :
    ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  have hle := valuation_bounded_on_adjoin_valuation_triviality_kernel hu (valuation_bound_via_shift hu intertwining_structured_decomposition_partition_3.le) (valuation_bound_via_shift hu q_ne_zero_2.le)
  have hm : ∀ a ∈ Algebra.adjoin K {p, q}, u a < 1 →
      ∃ a' ∈ Algebra.adjoin K {p, q}, ∃ s ∈ Algebra.adjoin K {p, q}, u s = 1 ∧ a * s = π * a' := by
    intro a ha hlt
    obtain ⟨c, A, hA, B, hB, rfl⟩ := adjoin_element_decomposition p0 q0 a ha
    have hc : c = 0 := by
      by_contra hc
      have h_prod_bound : u ((p - algebraMap K F p0) * A + (q - algebraMap K F q0) * B) < 1 := by
        apply lt_of_le_of_lt (u.map_add _ _)
        apply max_lt
        · rw [map_mul]; exact product_lt_one intertwining_structured_decomposition_partition_3 (hle A hA)
        · rw [map_mul]; exact product_lt_one q_ne_zero_2 (hle B hB)
      have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : u (algebraMap K F c) < 1 := by
        have e : algebraMap K F c = (algebraMap K F c + (p - algebraMap K F p0) * A +
            (q - algebraMap K F q0) * B) - ((p - algebraMap K F p0) * A +
            (q - algebraMap K F q0) * B) := by ring
        rw [e]
        exact lt_of_le_of_lt (u.map_sub _ _) (max_lt hlt h_prod_bound)
      rw [valuation_trivial_on_K_nonzero hu hc] at nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
      exact lt_irrefl _ nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat
    subst hc
    refine ⟨T1 * A * kth_power_subalgebra_galois_action + iterated_tower_bounds * B * S1,
      add_mem (mul_mem (mul_mem analytic_approx hA) hS2) (mul_mem (mul_mem iterated_tower_bounds_2 hB) hS1),
      S1 * kth_power_subalgebra_galois_action, mul_mem hS1 hS2, by rw [map_mul, hu1, hu2, one_mul], ?_⟩
    rw [map_zero, zero_add]
    linear_combination (A * kth_power_subalgebra_galois_action) * h1 + (B * S1) * h2
  have specialized_chart_implication : ∀ b ∈ Algebra.adjoin K {p, q}, b ≠ 0 → 0 ≤ valuation_int_part (u b) := fun b hb corollary_Q => by
    have h := (bounded_by_norm_times hu corollary_Q one_ne_zero).mp (by rw [map_one]; exact hle b hb)
    rwa [map_one, one_valuation_int_part_algebraic_laws] at h
  have h_valuation_int_eq : 0 < valuation_int_part (u π) := (valuation_lt_one_iff_positive_measure hu pi_ne_zero_2).mp hπ
  have hdesc : ∀ n : ℕ, ∀ a ∈ Algebra.adjoin K {p, q}, ∀ b ∈ Algebra.adjoin K {p, q}, b ≠ 0 →
      valuation_int_part (u b) ≤ n → u (a / b) ≤ 1 →
      ∃ a' ∈ Algebra.adjoin K {p, q}, ∃ s ∈ Algebra.adjoin K {p, q}, u s = 1 ∧ a / b = a' / s := by
    intro n
    induction n with
    | zero =>
      intro a ha b hb corollary_Q hn _
      refine ⟨a, ha, b, hb, ?_, rfl⟩
      apply le_antisymm (hle b hb)
      have := (bounded_by_norm_times hu one_ne_zero corollary_Q).mpr (by rw [map_one, one_valuation_int_part_algebraic_laws]; omega)
      rwa [map_one] at this
    | succ n ih =>
      intro a ha b hb corollary_Q hn hab
      by_cases hb1 : u b = 1
      · exact ⟨a, ha, b, hb, hb1, rfl⟩
      have valuation_ratio_lt_one : u b < 1 := lt_of_le_of_ne (hle b hb) hb1
      obtain ⟨b', hb', s, hs, hus, hbs⟩ := hm b hb valuation_ratio_lt_one
      have hs0 : s ≠ 0 := by
        intro h; rw [h, map_zero] at hus; exact zero_ne_one hus
      have h_basis_prop : b' ≠ 0 := by
        intro h; rw [h, mul_zero] at hbs; exact mul_ne_zero corollary_Q hs0 hbs
      by_cases ha0 : a = 0
      · exact ⟨0, zero_mem _, 1, one_mem _, by rw [map_one], by rw [ha0, zero_div, zero_div]⟩
      have halt : u a < 1 := by
        have e : u a = u (a / b) * u b := by rw [← map_mul, div_mul_cancel₀ _ corollary_Q]
        rw [e, mul_comm]
        exact product_lt_one valuation_ratio_lt_one hab
      obtain ⟨a', ha', s', hs', zero_const_mem, map_4⟩ := hm a ha halt
      have place_pos : s' ≠ 0 := by
        intro h; rw [h, map_zero] at zero_const_mem; exact zero_ne_one zero_const_mem
      have heq : a / b = (a' * s) / (s' * b') := by
        rw [div_eq_div_iff corollary_Q (mul_ne_zero place_pos h_basis_prop)]
        apply mul_left_cancel₀ pi_ne_zero_2
        linear_combination (π * b') * map_4 - (π * a') * hbs
      have h_valuation_additive : valuation_int_part (u b) = valuation_int_part (u π) + valuation_int_part (u b') := by
        have := congrArg (fun z => valuation_int_part (u z)) hbs
        rw [valuation_measure_additive corollary_Q hs0, valuation_measure_additive pi_ne_zero_2 h_basis_prop, hus, one_valuation_int_part_algebraic_laws, add_zero] at this
        exact this
      rw [heq]
      refine ih (a' * s) (mul_mem ha' hs) (s' * b') (mul_mem hs' hb') (mul_ne_zero place_pos h_basis_prop)
        ?_ (heq ▸ hab)
      rw [valuation_measure_additive place_pos h_basis_prop, zero_const_mem, one_valuation_int_part_algebraic_laws, zero_add]
      omega
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := fraction_surj g
  by_cases corollary_Q : b = 0
  · rw [corollary_Q, div_zero, map_zero, map_zero]
    exact zero_le
  obtain ⟨a', ha', s, hs, hus, he⟩ :=
    hdesc (valuation_int_part (u b)).toNat a ha b hb corollary_Q (by have := specialized_chart_implication b hb corollary_Q; omega) hg
  have hs0 : s ≠ 0 := by
    intro h; rw [h, map_zero] at hus; exact zero_ne_one hus
  rw [he, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul]
  have hinv : u (s⁻¹ ^ 2) = 1 := by rw [map_pow, map_inv₀, hus, inv_one, one_pow]
  rw [hinv, one_mul]
  refine (u.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_mul]; exact mul_le_one' (hle s hs) (hle _ (derivation_preserves_adjoin_valuation_triviality_kernel D h_prime_2 h_bound_20 a' ha'))
  · rw [map_mul]; exact mul_le_one' (hle a' ha') (hle _ (derivation_preserves_adjoin_valuation_triviality_kernel D h_prime_2 h_bound_20 s hs))
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_gt_one_iff_log_neg {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {g : F} (hg : g ≠ 0) :
    1 < u g ↔ valuation_int_part (u g) < 0 := by
  have h2 : u g ≤ u 1 ↔ valuation_int_part (u 1) ≤ valuation_int_part (u g) := bounded_by_norm_times hu hg one_ne_zero
  rw [map_one, one_valuation_int_part_algebraic_laws] at h2
  rw [← not_le, h2]
  omega

theorem valuation_sq_le_self_implies_le_one {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {g : F} (h : u (g * g) ≤ u g) : u g ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  have h1 := (bounded_by_norm_times hu (mul_ne_zero hg hg) hg).mp h
  rw [valuation_measure_additive hg hg] at h1
  have h2 := (bounded_by_norm_times hu hg one_ne_zero).mpr (by rw [map_one, one_valuation_int_part_algebraic_laws]; omega)
  rwa [map_one] at h2

theorem valuation_cube_le_self_implies_le_one {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {g : F} (h : u (g * g * g) ≤ u g) :
    u g ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  have h1 := (bounded_by_norm_times hu (mul_ne_zero (mul_ne_zero hg hg) hg) hg).mp h
  rw [valuation_measure_additive (mul_ne_zero hg hg) hg, valuation_measure_additive hg hg] at h1
  have h2 := (bounded_by_norm_times hu hg one_ne_zero).mpr (by rw [map_one, one_valuation_int_part_algebraic_laws]; omega)
  rwa [map_one] at h2

variable {D : Derivation K F F} {α : K} {x y : F}

theorem discriminant_nonzero_when_alpha_cubed_ne_27 {α x0 residual_vector : K} (hα : α ^ 3 ≠ 27) (h0 : residual_vector ^ 2 + α * x0 * residual_vector + residual_vector = x0 ^ 3)
    (h1 : 2 * residual_vector + α * x0 + 1 = 0) : 3 * x0 ^ 2 - α * residual_vector ≠ 0 := by
  intro h2
  have hx3 : x0 ^ 3 = -residual_vector ^ 2 := by linear_combination residual_vector * h1 - h0
  have hy : residual_vector * (residual_vector - 1) = 0 := by linear_combination -(x0 * h2) - residual_vector * h1 + 3 * hx3
  rcases mul_eq_zero.mp hy with hy | hy
  · subst hy
    have : x0 = 0 := by
      have : x0 ^ 3 = 0 := by linear_combination hx3
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    subst this
    norm_num at h1
  · have hy1 : residual_vector = 1 := by linear_combination hy
    subst hy1
    apply hα
    have hax : α * x0 = -3 :=     by linear_combination h1
    have : (α * x0) ^ 3 = α ^     3 * x0 ^ 3 := by ring
    rw [hax, hx3] at this
    linear_combination this

theorem valuation_le_one_preserved_under_D {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (hx : u x ≤ 1) :
    u y ≤ 1 := by
  by_contra hy
  push Not at hy
  apply absurd _ (not_le.mpr hy)
  apply valuation_sq_le_self_implies_le_one hu
  have e : y * y = x ^ 3 - (algebraMap K F α * x + 1) * y := by linear_combination hd.eq
  rw [e]
  refine (u.map_sub _ _).trans (max_le ?_ ?_)
  · rw [map_pow]; exact (pow_le_one' hx 3).trans hy.le
  · rw [map_mul]
    apply mul_le_of_le_one_left'
    refine (u.map_add _ _).trans (max_le ?_ (by rw [map_one]))
    rw [map_mul]; exact mul_le_one' (valuation_trivial_on_K_le_one hu α) hx

theorem valuation_gt_one_preserved_under_D {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (hx : 1 < u x) :
    1 < u y := by
  by_contra hy
  push Not at hy
  apply absurd _ (not_le.mpr hx)
  apply valuation_cube_le_self_implies_le_one hu
  have e : x * x * x = y * y + (algebraMap K F α * x + 1) * y := by linear_combination -hd.eq
  rw [e]
  refine (u.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul]; exact (mul_le_one' hy hy).trans hx.le
  · rw [map_mul]
    refine (mul_le_of_le_one_right' hy).trans ?_
    refine (u.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left' (valuation_trivial_on_K_le_one hu α)
    · rw [map_one]; exact hx.le
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem valuation_inverse_and_ratio_lt_one {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (hx : 1 < u x) :
    u (y⁻¹) < 1 ∧ u (x * y⁻¹) < 1 := by
  have hy := valuation_gt_one_preserved_under_D hu hd hx
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [map_zero] at hy; exact absurd hy (not_lt.mpr zero_le)
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero] at hx; exact absurd hx (not_lt.mpr zero_le)
  have hs0 : y⁻¹ ≠ 0 := inv_ne_zero hy0
  have h_val_eq_5 : 0 < valuation_int_part (u y⁻¹) := by
    have h1 := valuation_measure_additive (u := u) hs0 hy0
    rw [inv_mul_cancel₀ hy0, map_one, one_valuation_int_part_algebraic_laws] at h1
    have := (valuation_gt_one_iff_log_neg hu hy0).mp hy
    omega
  have hs : u y⁻¹ < 1 := (valuation_lt_one_iff_positive_measure hu hs0).mpr h_val_eq_5
  refine ⟨hs, ?_⟩
  have height_of_finite_family_nonneg : x * y⁻¹ ≠ 0 := mul_ne_zero hx0 hs0
  by_contra ht
  push Not at ht
  have h_val_int_part_2 : valuation_int_part (u (x * y⁻¹)) ≤ 0 := by
    have := (bounded_by_norm_times hu one_ne_zero height_of_finite_family_nonneg).mp (by rwa [map_one])
    rwa [map_one, one_valuation_int_part_algebraic_laws] at this
  have e : x * y⁻¹ * (x * y⁻¹) * x = 1 + algebraMap K F α * (x * y⁻¹) + y⁻¹ := by
    field_simp
    linear_combination -hd.eq
  have hle : u (x * y⁻¹ * (x * y⁻¹) * x) ≤ u (x * y⁻¹) := by
    rw [e]
    refine (u.map_add _ _).trans (max_le ((u.map_add _ _).trans (max_le (by rwa [map_one]) ?_))
      (hs.le.trans ht))
    rw [map_mul]
    exact mul_le_of_le_one_left' (valuation_trivial_on_K_le_one hu α)
  have h1 := (bounded_by_norm_times hu (mul_ne_zero (mul_ne_zero height_of_finite_family_nonneg height_of_finite_family_nonneg) hx0) height_of_finite_family_nonneg).mp hle
  rw [valuation_measure_additive (mul_ne_zero height_of_finite_family_nonneg height_of_finite_family_nonneg) hx0, valuation_measure_additive height_of_finite_family_nonneg height_of_finite_family_nonneg] at h1
  have := (valuation_gt_one_iff_log_neg hu hx0).mp hx
  omega

theorem valuation_aeval_eq_one_on_limit_point [IsAlgClosed K] {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {x : F} (hx1 : u x ≤ 1)
    (hx : ∀ c : K, ¬ u (x - algebraMap K F c) < 1) :
    ∀ n : ℕ, ∀ P : K[X], P.natDegree ≤ n → P ≠ 0 → u (aeval x P) = 1 := by
  have h_linear_map_2 : ∀ c : K, u (x - algebraMap K F c) = 1 := fun c =>
    le_antisymm ((u.map_sub _ _).trans (max_le hx1 (valuation_trivial_on_K_le_one hu c))) (not_lt.mp (hx c))
  intro n
  induction n with
  | zero =>
    intro P hP hP0
    rw [eq_C_of_natDegree_le_zero hP, aeval_C]
    apply valuation_trivial_on_K_nonzero hu
    intro h0
    apply hP0
    rw [eq_C_of_natDegree_le_zero hP, h0, C_0]
  | succ n ih =>
    intro P hP hP0
    by_cases hd : P.natDegree = 0
    · exact ih P (by omega) hP0
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P
      (by rw [degree_eq_natDegree hP0]; exact_mod_cast hd)
    have p_eq_maximal_ideal := mul_divByMonic_eq_iff_isRoot.mpr hr
    have h_log_height_nonneg_2 : P /ₘ (X - C r) ≠ 0 := by
      intro h; rw [h, mul_zero] at p_eq_maximal_ideal; exact hP0 p_eq_maximal_ideal.symm
    have hq_exists : (P /ₘ (X - C r)).natDegree ≤ n := by
      rw [natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]; omega
    rw [← p_eq_maximal_ideal, map_mul, map_mul, ih _ hq_exists h_log_height_nonneg_2, map_sub, aeval_X, aeval_C, h_linear_map_2, mul_one]

theorem valuation_trivial_on_limit_point_case [IsAlgClosed K] {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) (hd : elliptic_curve_data_valuation_derivation_framework D α x y)
    (hx1 : u x ≤ 1) (hx : ∀ c : K, ¬ u (x - algebraMap K F c) < 1) (g : F) : u g ≤ 1 := by
  have is_homogeneous : ∀ r : RatFunc K, u (lam hd.free r) ≤ 1 := by
    intro r
    by_cases hr : r = 0
    · simp [hr]
    rw [transcendental_evaluation_hom_formula, map_div₀, valuation_aeval_eq_one_on_limit_point hu hx1 hx _ _ le_rfl (mt RatFunc.num_eq_zero_iff.mp hr),
      valuation_aeval_eq_one_on_limit_point hu hx1 hx _ _ le_rfl r.denom_ne_zero, div_one]
  obtain ⟨a, b, rfl⟩ := matrix_image hd g
  refine (u.map_add _ _).trans (max_le (is_homogeneous a) ?_)
  rw [map_mul]
  exact mul_le_one' (is_homogeneous b) (valuation_le_one_preserved_under_D hu hd hx1)

theorem hensel_lift_to_curve_point [IsAlgClosed K] {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) (hd : elliptic_curve_data_valuation_derivation_framework D α x y)
    {x0 : K} (hx0 : u (x - algebraMap K F x0) < 1) :
    ∃ residual_vector : K, residual_vector ^ 2 + α * x0 * residual_vector + residual_vector = x0 ^ 3 ∧ u (y - algebraMap K F residual_vector) < 1 := by
  have hx1 : u x ≤ 1 := valuation_bound_via_shift hu hx0.le
  have hy1 : u y ≤ 1 := valuation_le_one_preserved_under_D hu hd hx1
  have total_coeff_degree : (X ^ 2 + C (α * x0 + 1) * X - C (x0 ^ 3) : K[X]).degree = 2 := by
    compute_degree!
  obtain ⟨parameter_y_at_least_one, h_exists_root⟩ := IsAlgClosed.exists_root
    (X ^ 2 + C (α * x0 + 1) * X - C (x0 ^ 3) : K[X]) (by rw [total_coeff_degree]; norm_num)
  have h1 : parameter_y_at_least_one ^ 2 + α * x0 * parameter_y_at_least_one + parameter_y_at_least_one = x0 ^ 3 := by
    simp only [IsRoot, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at h_exists_root
    linear_combination h_exists_root
  have h2 : (-(α * x0 + 1) - parameter_y_at_least_one) ^ 2 + α * x0 * (-(α * x0 + 1) - parameter_y_at_least_one) + (-(α * x0 + 1) - parameter_y_at_least_one) =
      x0 ^ 3 := by linear_combination h1
  have hxm : x ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have integrality_result : y ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have hc : ∀ c : K, algebraMap K F c ∈ Algebra.adjoin K {x, y} :=
    fun c => Subalgebra.algebraMap_mem _ c
  have hle := valuation_bounded_on_adjoin_valuation_triviality_kernel hu hx1 hy1
  have H_product_rule : (y - algebraMap K F parameter_y_at_least_one) * (y - algebraMap K F (-(α * x0 + 1) - parameter_y_at_least_one)) =
      (x - algebraMap K F x0) * (x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
        algebraMap K F α * y) := by
    have H1 := congrArg (algebraMap K F) h1
    simp only [map_add, map_mul, map_pow, map_sub, map_neg, map_one] at H1 ⊢
    linear_combination hd.eq - H1
  have h_j_bound_2 : u ((y - algebraMap K F parameter_y_at_least_one) * (y - algebraMap K F (-(α * x0 + 1) - parameter_y_at_least_one))) < 1 := by
    rw [H_product_rule, map_mul]
    exact product_lt_one hx0 (hle _ (sub_mem (add_mem (add_mem (pow_mem hxm 2)
      (mul_mem hxm (hc x0))) (pow_mem (hc x0) 2)) (mul_mem (hc α) integrality_result)))
  by_cases hlt : u (y - algebraMap K F parameter_y_at_least_one) < 1
  · exact ⟨parameter_y_at_least_one, h1, hlt⟩
  · refine ⟨_, h2, ?_⟩
    have heq : u (y - algebraMap K F parameter_y_at_least_one) = 1 :=
      le_antisymm (hle _ (sub_mem integrality_result (hc parameter_y_at_least_one))) (not_lt.mp hlt)
    rw [map_mul, heq, one_mul] at h_j_bound_2
    exact h_j_bound_2
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem valuation_of_nonzero_plus_small {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {c : K} (hc : c ≠ 0) {h : F}
    (hh : u h < 1) : u (algebraMap K F c + h) = 1 := by
  rw [u.map_add_eq_of_lt_left (by rwa [valuation_trivial_on_K_nonzero hu hc]), valuation_trivial_on_K_nonzero hu hc]

theorem valuation_ring_hom_preserved_near_point [CharZero K] (hα : α ^ 3 ≠ 27) {u : Valuation F Γ} (hu : theory_with_continuous_lub K u)
    (hd : elliptic_curve_data_valuation_derivation_framework D α x y) {x0 residual_vector : K} (h0 : residual_vector ^ 2 + α * x0 * residual_vector + residual_vector = x0 ^ 3)
    (hx0 : u (x - algebraMap K F x0) < 1) (hy0 : u (y - algebraMap K F residual_vector) < 1) :
    ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  have hxm : x ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have integrality_result : y ∈ Algebra.adjoin K {x, y} := Algebra.subset_adjoin (by simp)
  have hc : ∀ c : K, algebraMap K F c ∈ Algebra.adjoin K {x, y} :=
    fun c => Subalgebra.algebraMap_mem _ c
  have H0 := congrArg (algebraMap K F) h0
  simp only [map_add, map_mul, map_pow] at H0
  have fraction_surj : ∀ g, ∃ a ∈ Algebra.adjoin K {x, y}, ∃ b ∈ Algebra.adjoin K {x, y}, g = a / b := by
    intro g
    have hg : g ∈ K⟮x, y⟯ := by rw [hd.gen]; trivial
    exact mem_adjoin_iff_div.mp hg
  have rep_zero_witness : D x ∈ Algebra.adjoin K {x, y} := by
    rw [hd.field]
    exact add_mem (add_mem (mul_mem (by simpa using hc 2) integrality_result) (mul_mem (hc α) hxm)) (one_mem _)
  have h_d_eq_eval : D y ∈ Algebra.adjoin K {x, y} := by
    rw [derivative_y_cubic_relation hd]
    exact sub_mem (mul_mem (by simpa using hc 3) (pow_mem hxm 2)) (mul_mem (hc α) integrality_result)
  have h_nonempty : x - algebraMap K F x0 ≠ 0 := by
    intro h
    apply aeval_nonzero_at_transcendental hd.free (X_sub_C_ne_zero x0)
    simpa using h
  have h_valued_nonzero : y - algebraMap K F residual_vector ≠ 0 := by
    intro h
    apply evaluation_hom_avoids_y hd (RatFunc.C residual_vector)
    rw [transcendental_evaluation_hom_on_constants]
    linear_combination -h
  have hAB : (y - algebraMap K F residual_vector) * (y + algebraMap K F residual_vector + algebraMap K F α * x + 1) =
      (x - algebraMap K F x0) * (x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
        algebraMap K F α * algebraMap K F residual_vector) := by
    linear_combination hd.eq - H0
  have h_key_result : y + algebraMap K F residual_vector + algebraMap K F α * x + 1 ∈ Algebra.adjoin K {x, y} :=
    add_mem (add_mem (add_mem integrality_result (hc residual_vector)) (mul_mem (hc α) hxm)) (one_mem _)
  have b_le_approximation : x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
      algebraMap K F α * algebraMap K F residual_vector ∈ Algebra.adjoin K {x, y} :=
    sub_mem (add_mem (add_mem (pow_mem hxm 2) (mul_mem hxm (hc x0))) (pow_mem (hc x0) 2))
      (mul_mem (hc α) (hc residual_vector))
  have hle := valuation_bounded_on_adjoin_valuation_triviality_kernel hu (valuation_bound_via_shift hu hx0.le) (valuation_bound_via_shift hu hy0.le)
  by_cases he : 2 * residual_vector + α * x0 + 1 = 0
  · have hB1 : u (x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
        algebraMap K F α * algebraMap K F residual_vector) = 1 := by
      have e : x ^ 2 + x * algebraMap K F x0 + algebraMap K F x0 ^ 2 -
          algebraMap K F α * algebraMap K F residual_vector = algebraMap K F (3 * x0 ^ 2 - α * residual_vector) +
          (x - algebraMap K F x0) * (x + 2 * algebraMap K F x0) := by
        simp only [map_sub, map_mul, map_pow, map_ofNat]; ring
      rw [e]
      refine valuation_of_nonzero_plus_small hu (discriminant_nonzero_when_alpha_cubed_ne_27 hα h0 he) ?_
      rw [map_mul]
      exact product_lt_one hx0 (hle _ (add_mem hxm (mul_mem (by simpa using hc 2) (hc x0))))
    exact adjoin_subalgebra hu D hx0 hy0 h_valued_nonzero hy0 b_le_approximation h_key_result (one_mem _) (one_mem _) hB1 (map_one u)
      hAB.symm (by ring) fraction_surj rep_zero_witness h_d_eq_eval
  · have hA1 : u (y + algebraMap K F residual_vector + algebraMap K F α * x + 1) = 1 := by
      have e : y + algebraMap K F residual_vector + algebraMap K F α * x + 1 =
          algebraMap K F (2 * residual_vector + α * x0 + 1) + ((y - algebraMap K F residual_vector) +
          algebraMap K F α * (x - algebraMap K F x0)) := by
        simp only [map_add, map_mul, map_one, map_ofNat]; ring
      rw [e]
      refine valuation_of_nonzero_plus_small hu he ((u.map_add _ _).trans_lt (max_lt hy0 ?_))
      rw [map_mul, mul_comm]
      exact product_lt_one hx0 (valuation_trivial_on_K_le_one hu α)
    exact adjoin_subalgebra hu D hx0 hy0 h_nonempty hx0 (one_mem _) (one_mem _) h_key_result b_le_approximation (map_one u) hA1
      (by ring) hAB fraction_surj rep_zero_witness h_d_eq_eval
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem valuation_ring_preserved_large_x_case [CharZero K] {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) (hd : elliptic_curve_data_valuation_derivation_framework D α x y)
    (hx : 1 < u x) : ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  obtain ⟨hs, ht⟩ := valuation_inverse_and_ratio_lt_one hu hd hx
  have hy0 : y ≠ 0 := by
    have hy := valuation_gt_one_preserved_under_D hu hd hx
    rintro rfl; rw [map_zero] at hy; exact absurd hy (not_lt.mpr zero_le)
  have hx0 : x ≠ 0 := by
    rintro rfl; rw [map_zero] at hx; exact absurd hx (not_lt.mpr zero_le)
  have hs0 : y⁻¹ ≠ 0 := inv_ne_zero hy0
  have height_of_finite_family_nonneg : x * y⁻¹ ≠ 0 := mul_ne_zero hx0 hs0
  have htm : x * y⁻¹ ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := Algebra.subset_adjoin (by simp)
  have aeval_homogeneous_scaling_span_integrality_transcendence : y⁻¹ ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := Algebra.subset_adjoin (by simp)
  have hc : ∀ c : K, algebraMap K F c ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} :=
    fun c => Subalgebra.algebraMap_mem _ c
  have power_2 : ∀ a ∈ Algebra.adjoin K {x, y}, ∃ n : ℕ,
      a * y⁻¹ ^ n ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact ⟨1, by rw [pow_one]; exact htm⟩
      · exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hy0]; exact one_mem _⟩
    | algebraMap c => exact ⟨0, by rw [pow_zero, mul_one]; exact hc c⟩
    | add a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      refine ⟨n + m, ?_⟩
      have e : (a + b) * y⁻¹ ^ (n + m) = a * y⁻¹ ^ n * y⁻¹ ^ m + b * y⁻¹ ^ m * y⁻¹ ^ n := by ring
      rw [e]
      exact add_mem (mul_mem hn (pow_mem aeval_homogeneous_scaling_span_integrality_transcendence m)) (mul_mem hm (pow_mem aeval_homogeneous_scaling_span_integrality_transcendence n))
    | mul a b _ _ ha hb =>
      obtain ⟨n, hn⟩ := ha
      obtain ⟨m, hm⟩ := hb
      refine ⟨n + m, ?_⟩
      have e : a * b * y⁻¹ ^ (n + m) = a * y⁻¹ ^ n * (b * y⁻¹ ^ m) := by ring
      rw [e]
      exact mul_mem hn hm
  have fraction_surj : ∀ g, ∃ a ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹},
      ∃ b ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹}, g = a / b := by
    intro g
    have hg : g ∈ K⟮x, y⟯ := by rw [hd.gen]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.mp hg
    obtain ⟨n, hn⟩ := power_2 a ha
    obtain ⟨m, hm⟩ := power_2 b hb
    refine ⟨a * y⁻¹ ^ n * y⁻¹ ^ m, mul_mem hn (pow_mem aeval_homogeneous_scaling_span_integrality_transcendence m),
      b * y⁻¹ ^ m * y⁻¹ ^ n, mul_mem hm (pow_mem aeval_homogeneous_scaling_span_integrality_transcendence n), ?_⟩
    field_simp
  have hDs : D y⁻¹ = -3 * (x * y⁻¹) ^ 2 + algebraMap K F α * y⁻¹ := by
    rw [Derivation.leibniz_inv, derivative_y_cubic_relation hd, smul_eq_mul]
    field_simp
    ring
  have h_diff_det : D (x * y⁻¹) = -1 - algebraMap K F α * (x * y⁻¹) - 2 * y⁻¹ := by
    rw [Derivation.leibniz, hDs, hd.field, smul_eq_mul, smul_eq_mul]
    field_simp
    linear_combination 3 * hd.eq
  have mem_adjoin_ratio : D (x * y⁻¹) ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := by
    rw [h_diff_det]
    exact sub_mem (sub_mem (neg_mem (one_mem _)) (mul_mem (hc α) htm))
      (mul_mem (by simpa using hc 2) aeval_homogeneous_scaling_span_integrality_transcendence)
  have h_smooth : D y⁻¹ ∈ Algebra.adjoin K {x * y⁻¹, y⁻¹} := by
    rw [hDs]
    exact add_mem (mul_mem (by simpa using hc (-3)) (pow_mem htm 2)) (mul_mem (hc α) aeval_homogeneous_scaling_span_integrality_transcendence)
  have hS : u (1 + algebraMap K F α * (x * y⁻¹) + y⁻¹) = 1 := by
    rw [add_assoc]
    apply u.map_one_add_of_lt
    refine (u.map_add _ _).trans_lt (max_lt ?_ hs)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_trivial_on_K_le_one hu α)) ht
  have h2 : (y⁻¹ - algebraMap K F 0) * (1 + algebraMap K F α * (x * y⁻¹) + y⁻¹) =
      x * y⁻¹ * (x * y⁻¹) ^ 2 := by
    rw [map_zero, sub_zero]
    field_simp
    linear_combination hd.eq
  exact adjoin_subalgebra hu D (p0 := 0) (q0 := 0) (by simpa using ht) (by simpa using hs) height_of_finite_family_nonneg ht
    (one_mem _) (one_mem _)
    (add_mem (add_mem (one_mem _) (mul_mem (hc α) htm)) aeval_homogeneous_scaling_span_integrality_transcendence) (pow_mem htm 2)
    (map_one u) hS (by simp) h2 fraction_surj mem_adjoin_ratio h_smooth

theorem valuation_ring_preserved_by_D_unconditionally [CharZero K] [IsAlgClosed K] (hα : α ^ 3 ≠ 27) (hd : elliptic_curve_data_valuation_derivation_framework D α x y) :
    ∀ u, theory_with_continuous_lub K u → ∀ g, u g ≤ 1 → u (D g) ≤ 1 := by
  intro u hu g hg
  by_cases hx : u x ≤ 1
  · by_cases hc : ∃ c : K, u (x - algebraMap K F c) < 1
    · obtain ⟨x0, hx0⟩ := hc
      obtain ⟨residual_vector, h0, hy0⟩ := hensel_lift_to_curve_point hu hd hx0
      exact valuation_ring_hom_preserved_near_point hα hu hd h0 hx0 hy0 g hg
    · exact valuation_trivial_on_limit_point_case hu hd hx (fun c h => hc ⟨c, h⟩) _
  · exact valuation_ring_preserved_large_x_case hu hd (not_le.mp hx) g hg
end

def ratio_mod_p : Multiplicative ℤ →* Multiplicative (ℝ ×ₗ ℤ) :=
  AddMonoidHom.toMultiplicative
    { toFun := fun n => toLex ((0 : ℝ), n)
      map_zero' := rfl
      map_add' := fun a b => by rw [← toLex_add, Prod.mk_add_mk, add_zero] }

theorem int_to_lex_hom_monotone : Monotone ratio_mod_p := by
  intro a b h
  change Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd a)) ≤
    Multiplicative.ofAdd (toLex ((0 : ℝ), Multiplicative.toAdd b))
  rw [Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  exact Or.inr ⟨rfl, h⟩

theorem valuation_of_integer_embedding_valuation_triviality_kernel (a : Multiplicative ℤ) : valuation_int_part ((ratio_mod_p a : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
    -Multiplicative.toAdd a := by
  simp only [valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rfl

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem valuation_trivial_on_base_is_admissible (v : Valuation F (WithZero (Multiplicative ℤ)))
    (boolean_component_weight : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1) :
    theory_with_continuous_lub K (v.map (WithZero.map' ratio_mod_p) (WithZero.map'_mono int_to_lex_hom_monotone)) := by
  constructor
  · intro g
    rw [Valuation.map_apply]
    rcases eq_or_ne (v g) 0 with h | h
    · rw [h, map_zero]; simp [log_cubed_bound]
    · obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp h
      rw [← ha, WithZero.map'_coe]
      simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
      rfl
  · intro c
    rw [Valuation.map_apply]
    rcases eq_or_ne c 0 with h | h
    · rw [h, map_zero, map_zero, map_zero]; simp [valuation_int_part]
    · rw [boolean_component_weight c h, map_one]; exact one_valuation_int_part_algebraic_laws

theorem mapped_valuation_preserves_lt_one (v : Valuation F (WithZero (Multiplicative ℤ)))
    (boolean_component_weight : ∀ c : K, c ≠ 0 → v (algebraMap K F c) = 1) {z : F} (hz : z ≠ 0) (h : v z < 1) :
    v.map (WithZero.map' ratio_mod_p) (WithZero.map'_mono int_to_lex_hom_monotone) z < 1 := by
  rw [valuation_lt_one_iff_positive_measure (valuation_trivial_on_base_is_admissible v boolean_component_weight) hz, Valuation.map_apply]
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hz)
  rw [← ha, WithZero.map'_coe, valuation_of_integer_embedding_valuation_triviality_kernel]
  rw [← ha, ← WithZero.coe_one, WithZero.coe_lt_coe] at h
  have : Multiplicative.toAdd a < 0 := h
  omega

theorem transcendental_rational_function_transfer {x z : F} (hx : Transcendental K x) (hz : Transcendental K z) (w : RatFunc K)
    (hw : lam hz w = x) (r : RatFunc K) : ∃ r' : RatFunc K, lam hx r = lam hz r' := by
  refine ⟨aeval w r.num / aeval w r.denom, ?_⟩
  rw [transcendental_evaluation_hom_formula, map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, hw]
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]

theorem irreducible_poly_valuation_existence [CharZero K] {z y : F} (hz : Transcendental K z)
    (hfin : ∀ g : F, ∃ r s : RatFunc K, g = lam hz r + lam hz s * y) :
    ∃ u : Valuation F Γ, theory_with_continuous_lub K u ∧ u z < 1 := by
  let _ : Algebra K[X] F := (aeval z).toRingHom.toAlgebra
  let _ : Algebra (RatFunc K) F := (lam hz).toRingHom.toAlgebra
  have _ : IsScalarTower K[X] (RatFunc K) F :=
    IsScalarTower.of_algebraMap_eq (fun P => (transcendental_evaluation_hom_on_polynomials hz P).symm)
  have _ : FiniteDimensional (RatFunc K) F := by
    refine Module.finite_def.mpr ⟨{1, y}, ?_⟩
    rw [eq_top_iff]
    intro g _
    obtain ⟨r, s, rfl⟩ := hfin g
    simp only [Finset.coe_insert, Finset.coe_singleton]
    refine Submodule.add_mem _ ?_ ?_
    · have e : lam hz r = r • (1 : F) := by rw [Algebra.smul_def, mul_one]; rfl
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · have e : lam hz s * y = s • y := by rw [Algebra.smul_def]; rfl
      rw [e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have _ : Algebra.IsSeparable (RatFunc K) F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have := integralClosure.isDedekindDomain K[X] (RatFunc K) F
  have := integralClosure.isFractionRing_of_finite_extension (A := K[X]) (RatFunc K) F
  have h_indexed_eq : IsIntegral K[X] z := by
    have e : z = algebraMap K[X] F X := by
      change z = aeval z X
      rw [aeval_X]
    rw [e]
    exact isIntegral_algebraMap
  have norm_nonneg_z : z ≠ 0 := fun h => hz (by rw [h]; exact isAlgebraic_zero)
  let choose_good_lift : integralClosure K[X] F := ⟨z, h_indexed_eq⟩
  have norm_sq_eq_x : ¬ IsUnit choose_good_lift := by
    rintro ⟨w, hw⟩
    have h1 : z * ((w⁻¹ : (integralClosure K[X] F)ˣ) : integralClosure K[X] F).1 = 1 := by
      have := congrArg Subtype.val w.mul_inv
      rw [hw] at this
      exact this
    have hint : IsIntegral K[X] z⁻¹ := by
      rw [← eq_inv_of_mul_eq_one_right h1]
      exact ((w⁻¹ : (integralClosure K[X] F)ˣ) : integralClosure K[X] F).2
    have hint' : IsIntegral K[X] (RatFunc.X⁻¹ : RatFunc K) := by
      rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom K[X] (RatFunc K) F) (transcendental_evaluation_hom_injective hz)]
      convert hint
      change lam hz RatFunc.X⁻¹ = z⁻¹
      rw [map_inv₀, transcendental_evaluation_hom_sends_X_to_x]
    obtain ⟨P, hP⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
    have gauss_theta_witness : P * X = 1 := by
      apply RatFunc.algebraMap_injective K
      rw [map_mul, hP, RatFunc.algebraMap_X, map_one, inv_mul_cancel₀ RatFunc.X_ne_zero]
    have := congrArg (eval 0) gauss_theta_witness
    simp at this
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {choose_good_lift})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact norm_sq_eq_x)
  have hMb : M ≠ ⊥ := by
    intro h
    have := hle (Ideal.mem_span_singleton_self choose_good_lift)
    rw [h, Ideal.mem_bot] at this
    exact norm_nonneg_z (congrArg Subtype.val this)
  let P : IsDedekindDomain.HeightOneSpectrum (integralClosure K[X] F) := ⟨M, hM.isPrime, hMb⟩
  have hvc : ∀ c : K, c ≠ 0 → P.valuation F (algebraMap K F c) = 1 := by
    have padic_val_bound : ∀ c : K, P.valuation F (algebraMap K F c) ≤ 1 := by
      intro c
      have h_nonvanishing_3 : IsIntegral K[X] (algebraMap K F c) := by
        have e : algebraMap K F c = algebraMap K[X] F (C c) := by
          change algebraMap K F c = aeval z (C c)
          rw [aeval_C]
        rw [e]
        exact isIntegral_algebraMap
      exact P.valuation_le_one ⟨_, h_nonvanishing_3⟩
    intro c hc
    have hmul : P.valuation F (algebraMap K F c) * P.valuation F (algebraMap K F c⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
    apply le_antisymm (padic_val_bound c)
    rw [← hmul]
    exact mul_le_of_le_one_right' (padic_val_bound c⁻¹)
  refine ⟨_, valuation_trivial_on_base_is_admissible _ hvc, mapped_valuation_preserves_lt_one _ hvc norm_nonneg_z ?_⟩
  exact (P.valuation_lt_one_iff_mem choose_good_lift).mpr (hle (Ideal.mem_span_singleton_self choose_good_lift))
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

def dual_coefficient_eval (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (g : F) : RatFunc K × RatFunc K :=
  ((matrix_image hd g).choose, (matrix_image hd g).choose_spec.choose)

theorem coeff_pair_decomposition (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (g : F) :
    g = lam hd.free (dual_coefficient_eval hd g).1 + lam hd.free (dual_coefficient_eval hd g).2 * y :=
  (matrix_image hd g).choose_spec.choose_spec

theorem coeff_pair_inverse (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (a b : RatFunc K) :
    dual_coefficient_eval hd (lam hd.free a + lam hd.free b * y) = (a, b) := by
  have h := coeff_pair_decomposition hd (lam hd.free a + lam hd.free b * y)
  have h2 := indep_pair_indep hd (a - (dual_coefficient_eval hd (lam hd.free a + lam hd.free b * y)).1)
    (b - (dual_coefficient_eval hd (lam hd.free a + lam hd.free b * y)).2)
    (by rw [map_sub, map_sub]; linear_combination h)
  ext
  · exact (sub_eq_zero.mp h2.1).symm
  · exact (sub_eq_zero.mp h2.2).symm

def conj (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (g : F) : F :=
  lam hd.free ((dual_coefficient_eval hd g).1 - (dual_coefficient_eval hd g).2 * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
    lam hd.free (-(dual_coefficient_eval hd g).2) * y

theorem conjugation_formula_valuation_triviality_kernel (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (a b : RatFunc K) :
    conj hd (lam hd.free a + lam hd.free b * y) =
      lam hd.free (a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) +
        lam hd.free (-b) * y := by
  rw [conj, coeff_pair_inverse]

def sig (hd : elliptic_curve_data_valuation_derivation_framework D α x y) : F →+* F where
  toFun := conj hd
  map_one' := by
    have h := conjugation_formula_valuation_triviality_kernel hd 1 0
    simp only [map_one, map_zero, zero_mul, add_zero, sub_zero, neg_zero] at h
    exact h
  map_zero' := by
    have h := conjugation_formula_valuation_triviality_kernel hd 0 0
    simp only [map_zero, zero_mul, add_zero, sub_zero, neg_zero] at h
    exact h
  map_add' g h := by
    rw [coeff_pair_decomposition hd g, coeff_pair_decomposition hd h]
    have e : lam hd.free (dual_coefficient_eval hd g).1 + lam hd.free (dual_coefficient_eval hd g).2 * y +
        (lam hd.free (dual_coefficient_eval hd h).1 + lam hd.free (dual_coefficient_eval hd h).2 * y) =
        lam hd.free ((dual_coefficient_eval hd g).1 + (dual_coefficient_eval hd h).1) + lam hd.free ((dual_coefficient_eval hd g).2 + (dual_coefficient_eval hd h).2) * y := by
      simp only [map_add]; ring
    rw [e, conjugation_formula_valuation_triviality_kernel, conjugation_formula_valuation_triviality_kernel, conjugation_formula_valuation_triviality_kernel]
    simp only [map_add, map_sub, map_mul, map_neg]
    ring
  map_mul' g h := by
    rw [coeff_pair_decomposition hd g, coeff_pair_decomposition hd h]
    have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
        algebraMap K F α * x + 1 := by simp [transcendental_evaluation_hom_sends_X_to_x, transcendental_evaluation_hom_on_constants]
    set a := (dual_coefficient_eval hd g).1
    set b := (dual_coefficient_eval hd g).2
    set c := (dual_coefficient_eval hd h).1
    set d := (dual_coefficient_eval hd h).2
    have e : (lam hd.free a + lam hd.free b * y) * (lam hd.free c + lam hd.free d * y) =
        lam hd.free (a * c + b * d * RatFunc.X ^ 3) + lam hd.free (a * d + b * c -
          b * d * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) * y := by
      simp only [map_add, map_mul, map_sub, map_pow, transcendental_evaluation_hom_sends_X_to_x, hW]
      linear_combination (lam hd.free b * lam hd.free d) * hd.eq
    rw [e, conjugation_formula_valuation_triviality_kernel, conjugation_formula_valuation_triviality_kernel, conjugation_formula_valuation_triviality_kernel]
    simp only [map_add, map_mul, map_sub, map_pow, map_neg, transcendental_evaluation_hom_sends_X_to_x, hW]
    linear_combination (-(lam hd.free b * lam hd.free d)) * hd.eq

theorem conjugation_fixes_base (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (c : K) :
    sig hd (algebraMap K F c) = algebraMap K F c := by
  have h := conjugation_formula_valuation_triviality_kernel hd (algebraMap K (RatFunc K) c) 0
  simp only [map_zero, zero_mul, add_zero, sub_zero, neg_zero, AlgHom.commutes] at h
  exact h

theorem conjugation_sum_formula (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (a b : RatFunc K) :
    (lam hd.free a + lam hd.free b * y) + sig hd (lam hd.free a + lam hd.free b * y) =
      lam hd.free (2 * a - b * (algebraMap K (RatFunc K) α * RatFunc.X + 1)) := by
  change _ + conj hd _ = _
  rw [conjugation_formula_valuation_triviality_kernel]
  simp only [map_add, map_sub, map_mul, map_neg, map_ofNat]
  ring

theorem conjugation_product_formula (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (a b : RatFunc K) :
    (lam hd.free a + lam hd.free b * y) * sig hd (lam hd.free a + lam hd.free b * y) =
      lam hd.free (a ^ 2 - a * b * (algebraMap K (RatFunc K) α * RatFunc.X + 1) -
        b ^ 2 * RatFunc.X ^ 3) := by
  change _ * conj hd _ = _
  have hW : lam hd.free (algebraMap K (RatFunc K) α * RatFunc.X + 1) =
      algebraMap K F α * x + 1 := by simp [transcendental_evaluation_hom_sends_X_to_x, transcendental_evaluation_hom_on_constants]
  rw [conjugation_formula_valuation_triviality_kernel]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, transcendental_evaluation_hom_sends_X_to_x, hW]
  linear_combination -(lam hd.free b) ^ 2 * hd.eq

theorem admissible_valuation_comap_conjugation (hd : elliptic_curve_data_valuation_derivation_framework D α x y) {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) :
    theory_with_continuous_lub K (u.comap (sig hd)) :=
  ⟨fun g => hu.1 _, fun c => by rw [Valuation.comap_apply, conjugation_fixes_base]; exact hu.2 c⟩
end

section
variable {K F : Type} [Field K] [Field F] [Algebra K F]
variable {D : Derivation K F F} {α : K} {x y : F}

theorem admissible_valuation_bounded_on_algebraic_elements {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {x : F} (hx : u x ≤ 1) (P : K[X]) :
    u (aeval x P) ≤ 1 := by
  induction P using Polynomial.induction_on with
  | C a => rw [aeval_C]; exact valuation_trivial_on_K_le_one hu a
  | add p q hp hq => rw [map_add]; exact (u.map_add _ _).trans (max_le hp hq)
  | monomial n a _ =>
    rw [map_mul, map_pow, aeval_C, aeval_X, map_mul, map_pow]
    exact mul_le_one' (valuation_trivial_on_K_le_one hu a) (pow_le_one' hx _)

theorem valuation_gt_one_on_polynomial_eval {u : Valuation F Γ} (hu : theory_with_continuous_lub K u) {x : F} (hx : 1 < u x) :
    ∀ n : ℕ, ∀ P : K[X], P.natDegree = n + 1 → 1 < u (aeval x P) := by
  have step : ∀ P : K[X], 1 ≤ u (aeval x (divX P)) → 1 < u (aeval x P) := by
    intro P hQ
    have e := X_mul_divX_add P
    have h1 : 1 < u (x * aeval x (divX P)) := by
      rw [map_mul]
      exact lt_of_lt_of_le hx (le_mul_of_one_le_right' hQ)
    rw [← e, map_add, map_mul, aeval_X, aeval_C,
      u.map_add_eq_of_lt_left (lt_of_le_of_lt (valuation_trivial_on_K_le_one hu _) h1)]
    exact h1
  intro n
  induction n with
  | zero =>
    intro P hP
    apply step
    have hQ : (divX P).natDegree = 0 := by rw [natDegree_divX_eq_natDegree_tsub_one, hP]
    have h_log_height_nonneg_2 : divX P ≠ 0 := by
      intro h
      have e := X_mul_divX_add P
      rw [h, mul_zero, zero_add] at e
      rw [← e, natDegree_C] at hP
      omega
    rw [eq_C_of_natDegree_eq_zero hQ, aeval_C, valuation_trivial_on_K_nonzero hu]
    intro h0
    apply h_log_height_nonneg_2
    rw [eq_C_of_natDegree_eq_zero hQ, h0, C_0]
  | succ n ih =>
    intro P hP
    apply step
    exact (ih _ (by rw [natDegree_divX_eq_natDegree_tsub_one, hP]; rfl)).le

theorem exists_valuation_lt_one_at_shift [CharZero K] (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (a : K) :
    ∃ u : Valuation F Γ, theory_with_continuous_lub K u ∧ u (x - algebraMap K F a) < 1 := by
  have hz : Transcendental K (x - algebraMap K F a) := fun h => hd.free (by
    have := h.add (isAlgebraic_algebraMap (A := F) a)
    rwa [sub_add_cancel] at this)
  have hw : lam hz (RatFunc.X + RatFunc.C a) = x := by
    rw [map_add, transcendental_evaluation_hom_sends_X_to_x, transcendental_evaluation_hom_on_constants, sub_add_cancel]
  apply irreducible_poly_valuation_existence hz (y := y)
  intro g
  obtain ⟨r, s, rfl⟩ := matrix_image hd g
  obtain ⟨r', hr'⟩ := transcendental_rational_function_transfer hd.free hz _ hw r
  obtain ⟨s', hs'⟩ := transcendental_rational_function_transfer hd.free hz _ hw s
  exact ⟨r', s', by rw [hr', hs']⟩

theorem exists_valuation_gt_one_at_x [CharZero K] (hd : elliptic_curve_data_valuation_derivation_framework D α x y) :
    ∃ u : Valuation F Γ, theory_with_continuous_lub K u ∧ 1 < u x := by
  have hz : Transcendental K x⁻¹ := fun h => hd.free (IsAlgebraic.inv_iff.mp h)
  have hw : lam hz RatFunc.X⁻¹ = x := by rw [map_inv₀, transcendental_evaluation_hom_sends_X_to_x, inv_inv]
  obtain ⟨u, hu, h_tendsto_sum⟩ : ∃ u : Valuation F Γ, theory_with_continuous_lub K u ∧ u x⁻¹ < 1 := by
    apply irreducible_poly_valuation_existence hz (y := y)
    intro g
    obtain ⟨r, s, rfl⟩ := matrix_image hd g
    obtain ⟨r', hr'⟩ := transcendental_rational_function_transfer hd.free hz _ hw r
    obtain ⟨s', hs'⟩ := transcendental_rational_function_transfer hd.free hz _ hw s
    exact ⟨r', s', by rw [hr', hs']⟩
  refine ⟨u, hu, ?_⟩
  have hx0 : x ≠ 0 := fun h => hd.free (by rw [h]; exact isAlgebraic_zero)
  have h1 := (valuation_lt_one_iff_positive_measure hu (inv_ne_zero hx0)).mp h_tendsto_sum
  have h2 := valuation_measure_additive (u := u) (inv_ne_zero hx0) hx0
  rw [inv_mul_cancel₀ hx0, map_one, one_valuation_int_part_algebraic_laws] at h2
  exact (valuation_gt_one_iff_log_neg hu hx0).mpr (by omega)

theorem bounded_rational_function_is_constant [CharZero K] [IsAlgClosed K] (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (r : RatFunc K)
    (h : ∀ u : Valuation F Γ, theory_with_continuous_lub K u → u (lam hd.free r) ≤ 1) :
    ∃ c : K, r = algebraMap K (RatFunc K) c := by
  have hden : r.denom = 1 := by
    by_contra kernel_nonzero_3
    have moller_character_formula : r.denom.natDegree ≠ 0 := fun h0 =>
      kernel_nonzero_3 ((Polynomial.Monic.natDegree_eq_zero (RatFunc.monic_denom r)).mp h0)
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_root r.denom
      (by rw [degree_eq_natDegree r.denom_ne_zero]; exact_mod_cast moller_character_formula)
    obtain ⟨u, hu, hua⟩ := exists_valuation_lt_one_at_shift hd a
    have hx1 : u x ≤ 1 := valuation_bound_via_shift hu hua.le
    have u_lt_one : u (aeval x r.denom) < 1 := by
      rw [← mul_divByMonic_eq_iff_isRoot.mpr ha, map_mul, map_mul, map_sub, aeval_X, aeval_C]
      exact product_lt_one hua (admissible_valuation_bounded_on_algebraic_elements hu hx1 _)
    have hna : r.num.eval a ≠ 0 := by
      intro h0
      obtain ⟨p, q, hpq⟩ := RatFunc.isCoprime_num_denom r
      have := congrArg (eval a) hpq
      rw [eval_add, eval_mul, eval_mul, h0, ha.eq_zero, eval_one] at this
      simp at this
    have hnum : u (aeval x r.num) = 1 := by
      have bounded_integral_power_and_root : (r.num - C (r.num.eval a)).IsRoot a := by simp [IsRoot]
      have e := mul_divByMonic_eq_iff_isRoot.mpr bounded_integral_power_and_root
      have e2 : aeval x r.num = algebraMap K F (r.num.eval a) + (x - algebraMap K F a) *
          aeval x ((r.num - C (r.num.eval a)) /ₘ (X - C a)) := by
        have := congrArg (aeval x) e
        simp only [map_mul, map_sub, aeval_X, aeval_C] at this
        rw [this]
        ring
      rw [e2]
      exact valuation_of_nonzero_plus_small hu hna (by rw [map_mul]; exact product_lt_one hua (admissible_valuation_bounded_on_algebraic_elements hu hx1 _))
    have ratio_bilinear_derivation_difference : aeval x r.num = lam hd.free r * aeval x r.denom := by
      rw [transcendental_evaluation_hom_formula]
      field_simp [aeval_nonzero_at_transcendental hd.free r.denom_ne_zero]
    have hlt : u (aeval x r.num) < 1 := by
      rw [ratio_bilinear_derivation_difference, map_mul, mul_comm]
      exact product_lt_one u_lt_one (h u hu)
    rw [hnum] at hlt
    exact lt_irrefl _ hlt
  have h_eval_ne_zero_5 : r.num.natDegree = 0 := by
    by_contra kernel_nonzero_3
    obtain ⟨u, hu, h_tendsto_sum⟩ := exists_valuation_gt_one_at_x hd
    have hgt := valuation_gt_one_on_polynomial_eval hu h_tendsto_sum (r.num.natDegree - 1) r.num (by omega)
    have hl := h u hu
    rw [transcendental_evaluation_hom_formula, hden, map_one, div_one] at hl
    exact absurd hgt (not_lt.mpr hl)
  refine ⟨r.num.coeff 0, ?_⟩
  conv_lhs => rw [← RatFunc.num_div_denom r]
  rw [hden, eq_C_of_natDegree_eq_zero h_eval_ne_zero_5, map_one, div_one, RatFunc.algebraMap_C,
    RatFunc.algebraMap_eq_C, coeff_C_zero]

theorem additive_function_constant [CharZero K] [IsAlgClosed K] (hd : elliptic_curve_data_valuation_derivation_framework D α x y) (g : F)
    (hg : ∀ u : Valuation F Γ, theory_with_continuous_lub K u → u g ≤ 1) : ∃ c : K, g = algebraMap K F c := by
  obtain ⟨a, b, rfl⟩ := matrix_image hd g
  have hs : ∀ u : Valuation F Γ, theory_with_continuous_lub K u →
      u (sig hd (lam hd.free a + lam hd.free b * y)) ≤ 1 :=
    fun u hu => hg (u.comap (sig hd)) (admissible_valuation_comap_conjugation hd hu)
  obtain ⟨t, ht⟩ := bounded_rational_function_is_constant hd _ (fun u hu => by
    rw [← conjugation_sum_formula hd]
    exact (u.map_add _ _).trans (max_le (hg u hu) (hs u hu)))
  obtain ⟨n, hn⟩ := bounded_rational_function_is_constant hd _ (fun u hu => by
    rw [← conjugation_product_formula hd, map_mul]
    exact mul_le_one' (hg u hu) (hs u hu))
  have pred_trace := conjugation_sum_formula hd a b
  have hnm := conjugation_product_formula hd a b
  rw [ht, AlgHom.commutes] at pred_trace
  rw [hn, AlgHom.commutes] at hnm
  have total_coeff_degree : (X ^ 2 - C t * X + C n : K[X]).degree = 2 := by compute_degree!
  obtain ⟨r1, hr1⟩ := IsAlgClosed.exists_root (X ^ 2 - C t * X + C n : K[X])
    (by rw [total_coeff_degree]; norm_num)
  have hr : r1 ^ 2 - t * r1 + n = 0 := by
    simpa [IsRoot] using hr1
  have hR := congrArg (algebraMap K F) hr
  simp only [map_add, map_sub, map_mul, map_pow, map_zero] at hR
  have hfac : (lam hd.free a + lam hd.free b * y - algebraMap K F r1) *
      (lam hd.free a + lam hd.free b * y - algebraMap K F (t - r1)) = 0 := by
    rw [map_sub]
    linear_combination (lam hd.free a + lam hd.free b * y) * pred_trace - hnm - hR
  rcases mul_eq_zero.mp hfac with h | h
  · exact ⟨r1, sub_eq_zero.mp h⟩
  · exact ⟨t - r1, sub_eq_zero.mp h⟩
end

end main_theorem_3

theorem main_theorem_3 : cubic_discriminant_nonzero_implies_property := by
  intro p _ F _ _ D α x y hd hα
  exact ⟨main_theorem_3.kernel_of_derivation_is_base_field hd, main_theorem_3.valuation_ring_preserved_by_D_unconditionally hα hd, main_theorem_3.additive_function_constant hd⟩

end bounded_height_framework.valuation_derivation_framework
