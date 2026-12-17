import Proofs.valuation_order_transfer

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace no_counterexample_odd_gcd

lemma finite_place_integer_bound_valuation_bounds_and_contradictions {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun x y => w.add_le x y)

lemma finite_place_product_one_valuation_bounds_and_contradictions {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (m n : ℤ)
    (h : w ((m * n : ℤ) : F) = 1) : w (m : F) = 1 ∧ w (n : F) = 1 := by
  have hm := finite_place_integer_bound_valuation_bounds_and_contradictions w m
  have hn := finite_place_integer_bound_valuation_bounds_and_contradictions w n
  have h0 : 0 ≤ w (m : F) := apply_nonneg w _
  have h1 : 0 ≤ w (n : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma valuation_map_compat {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (combined_field_map t).map f = combined_field_map (f t) := by
  simp [combined_field_map, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]

lemma rational_infinite_place_mult_one (v : InfinitePlace ℚ) : v.mult = 1 := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  exact Rat.isReal_infinitePlace.mult_eq_one

lemma valuation_integer_unit {L : Type} [Field L] [Algebra ℚ L] (O : ValuationSubring L) (t : ℕ) (ht : 13 ≤ t)
    (a : ℚ) (ha : a = (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)))
    (frame_derivative_formula : O.valuation (algebraMap ℚ L a) < 1) : O.valuation ((t : ℤ) : L) = 1 := by
  have helper_prop_in_P : ((t : ℚ) ^ 2 - 1) ≠ 0 := by
    have : (13 : ℚ) ≤ t := by exact_mod_cast ht
    nlinarith
  have key : a * (4 * ((t : ℚ) ^ 2 - 1)) = 3 * (t : ℚ) ^ 2 + 6 * t - 1 := by
    rw [ha]; field_simp
  have algebra_map_eq : algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1)) = (t : L) * (3 * t + 6) - 1 := by
    have := congrArg (algebraMap ℚ L) key
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_one] at this
    rw [this]; ring
  have hmem : ∀ n : ℤ, (n : L) ∈ O := fun n => intCast_mem O n
  have h_div_le_self_2 : O.valuation (t : L) ≤ 1 := (O.valuation_le_one_iff _).2 (by exact_mod_cast hmem t)
  rw [Int.cast_natCast]
  by_contra kernel_nonzero
  have t_lt_length : O.valuation (t : L) < 1 := lt_of_le_of_ne h_div_le_self_2 kernel_nonzero
  have hs : O.valuation (3 * (t : L) + 6) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : (3 * (t : L) + 6) = ((3 * (t : ℤ) + 6 : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have hq : O.valuation (4 * ((t : L) ^ 2 - 1)) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : 4 * ((t : L) ^ 2 - 1) = ((4 * ((t : ℤ) ^ 2 - 1) : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have h1 : O.valuation ((t : L) * (3 * t + 6)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) t_lt_length
  have h2 : O.valuation ((t : L) * (3 * t + 6) - 1) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have h3 : O.valuation (algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1))) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) frame_derivative_formula
  rw [algebra_map_eq, h2] at h3
  exact lt_irrefl _ h3

lemma log_product_bound_valuation_bounds_and_contradictions {t : ℝ} (ht : 13 ≤ t) : 0 < (t + 1) * (3 * t - 1) * (t - 3) ∧
    Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log 6 + 3 * Real.log t := by
  have h0 : 0 < (t + 1) * (3 * t - 1) * (t - 3) := by
    apply mul_pos (mul_pos _ _) _ <;> linarith
  refine ⟨h0, ?_⟩
  have e1 : (t + 1) * (3 * t - 1) ≤ 6 * t ^ 2 := by nlinarith
  have e2 : (t + 1) * (3 * t - 1) * (t - 3) ≤ 6 * t ^ 3 := by
    have := mul_le_mul e1 (by linarith : t - 3 ≤ t) (by linarith) (by positivity)
    linarith [show 6 * t ^ 2 * t = 6 * t ^ 3 by ring]
  calc Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log (6 * t ^ 3) := Real.log_le_log h0 e2
    _ = Real.log 6 + 3 * Real.log t := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring

lemma extremal_degree_bound {a ap K C0 B L substitution_hom : ℝ} (hap : ap = max a 0) (h_sub_hom_nonneg : 0 ≤ substitution_hom)
    (hps : substitution_hom ≤ K + 3 * L) (h_det_norm_lower_bound : C0 + ap * K + B < 3 * (1 - ap) * L)
    (ideal_restriction_norm_bound : 3 * L - C0 ≤ a * substitution_hom + B) : False := by
  have h_ap_nonneg : 0 ≤ ap := hap ▸ le_max_right _ _
  have eval_one_neg_three_sum_twelve : a * substitution_hom ≤ ap * (K + 3 * L) :=
    calc a * substitution_hom ≤ ap * substitution_hom := mul_le_mul_of_nonneg_right (hap ▸ le_max_left _ _) h_sub_hom_nonneg
      _ ≤ ap * (K + 3 * L) := mul_le_mul_of_nonneg_left hps h_ap_nonneg
  nlinarith


lemma hahn_series_algebra_map_rational (q : ℚ) : algebraMap ℚ ℚ⸨X⸩ q = HahnSeries.single 0 q := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.coe_C, HahnSeries.C_apply]

lemma derivative_of_constant_plus_X (q : ℚ) :
    LaurentSeries.derivative ℚ (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hahn_series_algebra_map_rational]
  simp only [HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_single, HahnSeries.coeff_one]
  rcases lt_trichotomy n 0 with h | h | h
  · have h2 : n + 1 ≠ 1 := by omega
    by_cases h0 : n + 1 = 0
    · simp [h0, h.ne]
    · simp [h0, h2, h.ne]
  · subst h; simp
  · have h1 : n + 1 ≠ 0 := by omega
    have h2 : n + 1 ≠ 1 := by omega
    simp [h1, h2, h.ne']

lemma hahn_series_order_zero_from_coeff {z : ℚ⸨X⸩} (h0 : z.coeff 0 ≠ 0) (hn : ∀ n < 0, z.coeff n = 0) :
    z ≠ 0 ∧ z.order = 0 := by
  have hz : z ≠ 0 := fun h => h0 (by rw [h]; rfl)
  refine ⟨hz, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_⟩
  by_contra hlt
  exact hz (HahnSeries.coeff_order_eq_zero.1 (hn _ (lt_of_not_ge hlt)))

lemma algebra_map_rational_order_zero {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ ℚ⸨X⸩ q ≠ 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q).order = 0 ∧ (algebraMap ℚ ℚ⸨X⸩ q).coeff 0 = q := by
  have hc : ∀ n, (algebraMap ℚ ℚ⸨X⸩ q).coeff n = if n = 0 then q else 0 := by
    intro n; rw [hahn_series_algebra_map_rational, HahnSeries.coeff_single]; convert rfl
  have h := hahn_series_order_zero_from_coeff (z := algebraMap ℚ ℚ⸨X⸩ q) (by rw [hc]; simpa using hq)
    (fun n hn => by rw [hc]; simp [hn.ne])
  exact ⟨h.1, h.2, by rw [hc]; simp⟩

lemma constant_plus_X_order_zero {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1 ≠ 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).order = 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).coeff 0 = q := by
  have hc : ∀ n, (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).coeff n =
      (if n = 0 then q else 0) + if n = 1 then 1 else 0 := by
    intro n
    rw [hahn_series_algebra_map_rational, HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_single,
      HahnSeries.coeff_single]
    convert rfl
  have h := hahn_series_order_zero_from_coeff (z := algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1)
    (by rw [hc]; simpa using hq)
    (fun n hn => by rw [hc]; simp [hn.ne, show n ≠ 1 by omega])
  exact ⟨h.1, h.2, by rw [hc]; simp⟩

lemma product_order_zero_hahn_series {u v : ℚ⸨X⸩} (hu : u ≠ 0) (frame_derivative_formula : v ≠ 0) (hu0 : u.order = 0)
    (cons_le_sum_pairs : v.order = 0) :
    u * v ≠ 0 ∧ (u * v).order = 0 ∧ (u * v).coeff 0 = u.coeff 0 * v.coeff 0 := by
  have h : u.leadingCoeff * v.leadingCoeff ≠ 0 :=
    mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hu) (HahnSeries.leadingCoeff_ne_zero.2 frame_derivative_formula)
  have hc := HahnSeries.coeff_mul_order_add_order u v
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hu0, cons_le_sum_pairs, add_zero] at hc
  exact ⟨mul_ne_zero hu frame_derivative_formula, by rw [HahnSeries.order_mul_of_ne_zero h, hu0, cons_le_sum_pairs, add_zero], hc⟩

lemma hahn_series_div_order_zero {u v : ℚ⸨X⸩} (hu : u ≠ 0) (frame_derivative_formula : v ≠ 0) (hu0 : u.order = 0)
    (cons_le_sum_pairs : v.order = 0) :
    u / v ≠ 0 ∧ (u / v).order = 0 ∧ (u / v).coeff 0 = u.coeff 0 / v.coeff 0 := by
  have hw : u / v ≠ 0 := div_ne_zero hu frame_derivative_formula
  have e : u / v * v = u := div_mul_cancel₀ u frame_derivative_formula
  have ho : (u / v).order = 0 := by
    have h : (u / v).leadingCoeff * v.leadingCoeff ≠ 0 :=
      mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hw) (HahnSeries.leadingCoeff_ne_zero.2 frame_derivative_formula)
    have := HahnSeries.order_mul_of_ne_zero h
    rw [e, hu0, cons_le_sum_pairs, add_zero] at this
    exact this.symm
  have hc := (product_order_zero_hahn_series hw frame_derivative_formula ho cons_le_sum_pairs).2.2
  rw [e] at hc
  have hv1 : v.coeff 0 ≠ 0 := fun h => frame_derivative_formula (HahnSeries.coeff_order_eq_zero.1 (by rw [cons_le_sum_pairs]; exact h))
  refine ⟨hw, ho, ?_⟩
  rw [hc, mul_div_cancel_right₀ _ hv1]

lemma separable_polynomial_is_well_behaved {G : ℚ[X]} (h : G.Separable) (r : ℚ) : kernel_vanishing_condition r G := by
  obtain ⟨u, v, huv⟩ := h
  unfold kernel_vanishing_condition
  rw [Ideal.mem_span_pair]
  exact ⟨C r * u, C r * v, by rw [mul_assoc, mul_assoc, ← mul_add, huv, mul_one]⟩

lemma hahn_series_valuation_bound (e : extended_structure_field_extension_valuation) (loc : main_wit_existence_statement) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ}
    (j : K →ₐ[ℚ] ℚ⸨X⸩) (hg : transcendental_growth_condition ℚ K g) (hs : ∃ s, (j s).order = 1) (G p : ℚ[X]) (x y : K)
    (a : ℚ) (j_eq_x : j x = algebraMap ℚ _ a + HahnSeries.single 1 1) (hy : y ≠ 0)
    (hyx : y ^ 2 = aeval x G) (hG : degree_preservation_with_transcendental 2 G) (hp : p.natDegree ≤ 1) :
    laurent_series_derivative_span_condition 1 (valuation_adjoin_subalgebra j) (j (aeval x p / y)) := by
  apply loc ℚ K g j hg hs
  intro O hO
  obtain ⟨norm_quotient_bound, hD0⟩ := e.leibniz ℚ
  let _ : Algebra K ℚ⸨X⸩ := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ K ℚ⸨X⸩ := ⟨fun r k m => by
    change j (r • k) * m = r • (j k * m)
    rw [integral_covering_and_lifting.smul_eq_algebraMap_mul, Algebra.smul_def, map_mul, j.commutes, mul_assoc]⟩
  have hj : ∀ z, algebraMap K ℚ⸨X⸩ z = j z := fun z => rfl
  let D : Derivation ℚ K ℚ⸨X⸩ := norm_quotient_bound.compAlgebraMap K
  have hD : ∀ f, D f = LaurentSeries.derivative ℚ (j f) := fun f => hD0 (j f)
  have hsep := (e.reverse ℚ ℚ 2 G hG).1
  obtain ⟨a1, imaginary_part_inequality, exponential_size_bound, hb1, u, hu, v, frame_derivative_formula, -, -, h⟩ := e.derivation_point_decomp ℚ K ℚ⸨X⸩ D O 2 G p 1 x y hO
    (by rw [hG.2.2.1]) (by omega) (separable_polynomial_is_well_behaved hG.2.1 1) (separable_polynomial_is_well_behaved hsep 1) hy hyx
  have h' : j (aeval x p / y) = j a1 * LaurentSeries.derivative ℚ (j u) +
      j exponential_size_bound * LaurentSeries.derivative ℚ (j v) := by
    rw [hD, hD, hD, j_eq_x, derivative_of_constant_plus_X, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def] at h
    simpa [hj] using h
  rw [h']
  exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨a1, imaginary_part_inequality, u, hu, rfl⟩)
    (AddSubgroup.subset_closure ⟨exponential_size_bound, hb1, v, frame_derivative_formula, rfl⟩)

def derivation_from_leibniz_rule {L : Type} [Field L] (d : L →+ L) (hd : ∀ a b, d (a * b) = a * d b + b * d a) :
    Derivation ℤ L L where
  toFun := d
  map_add' := d.map_add
  map_smul' n a := map_zsmul d n a
  map_one_eq_zero' := by
    have h := hd 1 1
    simp only [one_mul, mul_one] at h
    show d 1 = 0
    linear_combination -h
  leibniz' a b := by simp [hd, smul_eq_mul]

lemma derivation_valuation_bound_finite_place_valuation_bounds_4 {R : ℕ} (second_component_4 : ∀ (t : ℤ) (L : Type) [Field L] (D : Derivation ℤ L L)
      (O : ValuationSubring L) (x y : L), t % 12 = 1 → y ≠ 0 → y ^ 2 = aeval x (combined_field_map t) →
        has_bounded_lift O D x y (R * x / y * D x) ∧ (O.valuation t = 1 → has_bounded_lift O D x y (R / y * D x)))
    {L : Type} [Field L] (d : L →+ L) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    (O : ValuationSubring L)
    (t : ℤ) (x y : L) (ht : t % 12 = 1) (hy : y ≠ 0) (hyx : y ^ 2 = aeval x (combined_field_map t)) :
    (∃ u ∈ Subfield.closure {x, y}, O.valuation (R * x / y * d x) ≤ O.valuation (d u / u)) ∧
      (O.valuation t = 1 → ∃ u ∈ Subfield.closure {x, y},
        O.valuation (R / y * d x) ≤ O.valuation (d u / u)) :=
  second_component_4 t L (derivation_from_leibniz_rule d hd) O x y ht hy hyx

lemma alg_hom_commutes_with_aeval_finite_place_valuation_bounds_4 {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] (j : K →ₐ[ℚ] L) (x : K)
    (P : ℤ[X]) : j (aeval x P) = aeval (j x) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def]
  refine (Polynomial.hom_eval₂ P (algebraMap ℤ K) j.toRingHom x).trans ?_
  congr 1
  exact RingHom.ext_int _ _

lemma subfield_closure_le_image (e : extended_structure_field_extension_valuation) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ} (j : K →ₐ[ℚ] ℚ⸨X⸩)
    (hg : transcendental_growth_condition ℚ K g) (hs : ∃ s, (j s).order = 1) (x y : K) :
    Subfield.closure {j x, j y} ≤ Subfield.closure (valuation_adjoin_subalgebra j : Set ℚ⸨X⸩) := by
  have key : ∀ f : K, j f ∈ Subfield.closure (valuation_adjoin_subalgebra j : Set ℚ⸨X⸩) := by
    intro f
    obtain ⟨c, hc0, hc, hcf⟩ := (e.cardinality_delta_norm_bounds ℚ K g j hg hs).2.2 f
    have h1 : j c ∈ valuation_adjoin_subalgebra j := Algebra.subset_adjoin ⟨c, hc, rfl⟩
    have h2 : j (c * f) ∈ valuation_adjoin_subalgebra j := Algebra.subset_adjoin ⟨c * f, hcf, rfl⟩
    have e1 : j f = j (c * f) / j c := by
      rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero j).2 hc0)]
    rw [e1]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  rw [Subfield.closure_le]
  rintro z (rfl | rfl)
  · exact key x
  · exact key y

lemma to_function_integral (e : extended_structure_field_extension_valuation) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ} (j : K →ₐ[ℚ] ℚ⸨X⸩)
    (hg : transcendental_growth_condition ℚ K g) (hs : ∃ s, (j s).order = 1) (x y : K) (η : ℚ⸨X⸩)
    (v : AbsoluteValue ℚ ℝ)
    (h : ∀ O : ValuationSubring ℚ⸨X⸩, (∀ a, algebraMap ℚ ℚ⸨X⸩ a ∈ O ↔ v a ≤ 1) →
      ∃ u ∈ Subfield.closure {j x, j y},
        O.valuation η ≤ O.valuation (LaurentSeries.derivative ℚ u / u)) :
    integer_valued_on_kernel 1 (valuation_adjoin_subalgebra j) η v := by
  intro O hO
  obtain ⟨u, hu, hle⟩ := h O hO
  exact ⟨u, subfield_closure_le_image e j hg hs x y hu, by rwa [pow_one]⟩

lemma valuation_lt_one_iff_comap {O : ValuationSubring ℚ⸨X⸩} {v : AbsoluteValue ℚ ℝ}
    (hO : ∀ q, algebraMap ℚ ℚ⸨X⸩ q ∈ O ↔ v q ≤ 1) {q : ℚ} (hq : q ≠ 0) (h : v q < 1) :
    O.valuation (algebraMap ℚ ℚ⸨X⸩ q) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have h1 : O.valuation (algebraMap ℚ ℚ⸨X⸩ q⁻¹) ≤ 1 := by
    rw [map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ hc
  have h2 := (hO q⁻¹).1 ((O.valuation_le_one_iff _).1 h1)
  rw [map_inv₀] at h2
  have frame_derivative_formula : 0 < v q := v.pos hq
  have := (inv_le_one₀ frame_derivative_formula).1 h2
  linarith

end no_counterexample_odd_gcd

theorem one_condition_holds : one_condition_mordell_heights_and_laurent_derivatives := by
  intro e loc h_intro_51 law two cof n hn a ha b B hF
  obtain ⟨R, r_nonneg, second_component_4⟩ := e.uniform_constant
  obtain ⟨c, t₀, hc0, top_val_eq⟩ := e.h_asymptotic_degree_bound
  obtain ⟨norm_quotient_bound, hD0⟩ := e.leibniz ℚ
  have hg2 : 2 ≤ 2 * n + 1 - n.gcd 4 := by
    have := Nat.gcd_le_left 4 hn
    omega
  set g := 2 * n + 1 - n.gcd 4 with hg
  set ap := max a 0 with hap
  have h_ap_lt_one : ap < 1 := max_lt ha one_pos
  have h_ap_nonneg : 0 ≤ ap := le_max_right _ _
  set K0 : ℝ := Real.log (small g) + Real.log 6 + Real.log n with hK0
  set C0 : ℝ := 5 + Real.log R + Real.log c + Real.log 8 + Real.log n with valuation_compat_4
  have h_log_thirteen_pos : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hden : 0 < 3 * (1 - ap) * Real.log 13 := by
    have : 0 < 1 - ap := by linarith
    positivity
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt ((C0 + ap * K0 + B) / (3 * (1 - ap) * Real.log 13))
  obtain ⟨s, hsj⟩ : ∃ s : ℕ, s = j₁ + t₀ + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 13 ^ s := ⟨_, rfl⟩
  have j_plus_one_le_t : s < t := by rw [ht]; exact Nat.lt_pow_self (by norm_num)
  have h_t_ge_13 : 13 ≤ t := by rw [ht]; exact Nat.le_self_pow (by omega) 13
  have height_of_finite_family_nonneg : t₀ ≤ t := by omega
  have w_log_t : Real.log t = s * Real.log 13 := by rw [ht]; push_cast; rw [Real.log_pow]
  have h_det_norm_lower_bound : C0 + ap * K0 + B < 3 * (1 - ap) * Real.log t := by
    rw [div_lt_iff₀ hden] at hj₁
    rw [w_log_t]
    have : (j₁ : ℝ) ≤ s := by rw [hsj]; push_cast; linarith
    nlinarith
  have infimum_related_value : ((t : ℕ) : ℤ) % 12 = 1 := by
    have h := Int.ModEq.pow s (show (13 : ℤ) ≡ 1 [ZMOD 12] by decide)
    rw [one_pow] at h
    rw [ht]; push_cast; exact h
  set a' : ℚ := (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)) with ha'
  obtain ⟨-, habs, height_one_spectrum_bound_2, h_log_height_sum⟩ := e.valuation_lt_one_7 t a' h_t_ge_13 rfl
  have h_subalgebra_incl : (13 : ℚ) ≤ t := by exact_mod_cast h_t_ge_13
  have h_a_ne_zero_3 : a' ≠ 0 := by
    rw [ha']
    exact div_ne_zero (ne_of_gt (by nlinarith)) (ne_of_gt (by nlinarith))
  have h_a_ge_one : a' - 1 ≠ 0 := fun h => by rw [h, abs_zero] at height_one_spectrum_bound_2; norm_num at height_one_spectrum_bound_2
  obtain ⟨K, _, _, x, y, j, tower_function_growth_tower_construction, hyx, ⟨j_eq_x, hyo, hyc, h_place_height_2⟩, total_coeff_degree, hgen, h_main_bound_4⟩ :=
    cof n t a' hn h_t_ge_13 rfl
  have hs1 : ∃ s, (j s).order = 1 := ⟨x - algebraMap ℚ K a', by
    rw [map_sub, j_eq_x, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyc
    exact h_place_height_2 hyc.symm
  have h_map_ne_zero_10 : j y ≠ 0 := (map_ne_zero j).2 hy0
  set G : ℚ[X] := (combined_field_map (t : ℤ)).map (Int.castRingHom ℚ) with hG
  have h_aeval_ne_zero_3 : G = combined_field_map (t : ℚ) := by rw [hG, no_counterexample_odd_gcd.valuation_map_compat]; simp
  have h_bounded_4 : degree_preservation_with_transcendental 2 G := by
    rw [h_aeval_ne_zero_3]
    refine (e.h_genus_two_property ℚ (t : ℚ) (by norm_num)).1 ?_
    have h1 : (0 : ℚ) < t := by linarith
    have h2 : (0 : ℚ) < t + 1 := by linarith
    have h3 : (0 : ℚ) < 3 * t - 1 := by linarith
    have h4 : (0 : ℚ) < t - 3 := by linarith
    exact (mul_pos (mul_pos (mul_pos h1 h2) h3) h4).ne'
  have h_y_sq : y ^ 2 = aeval x G := by
    rw [hyx, hG, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  obtain ⟨hA, cone_satisfaction⟩ := e.conjunction_2 ℚ K g j (by omega) hgen hs1
  have h_t_ge_13_2 : (13 : ℤ) ≤ t := by exact_mod_cast h_t_ge_13
  set M : ℤ := ((t : ℤ) + 1) * (3 * t - 1) * (t - 3) with hM
  have omega1_relation : 0 < M := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have char_coeff_nonneg : 0 < small g := Nat.factorial_pos _
  have n_small_m_ne_zero : (n : ℤ) * ((small g : ℤ) * M) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn.ne') (mul_ne_zero (by exact_mod_cast char_coeff_nonneg.ne') omega1_relation.ne')
  obtain ⟨S, hS, hS0, h_s_le_bound⟩ := e.nonvanishing_spectrum_set ℚ _ n_small_m_ne_zero
  have hS' : ∀ w ∉ S, height_bounds_product_formula g (valuation_adjoin_subalgebra j) w.1 := by
    intro w hw
    obtain ⟨hwn, h_prod_bound⟩ := no_counterexample_odd_gcd.finite_place_product_one_valuation_bounds_and_contradictions w n _ (hS w hw)
    obtain ⟨aeval_homogeneous_scaling_span_integrality_transcendence, h_bound_result_3⟩ := no_counterexample_odd_gcd.finite_place_product_one_valuation_bounds_and_contradictions w (small g) M h_prod_bound
    have gauss_valuation_on_polynomials : 78 ∣ small g := by
      unfold small
      refine Nat.dvd_factorial (by norm_num) ?_
      calc 78 ≤ 10 ^ 4 := by norm_num
        _ ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    obtain ⟨q, hq⟩ : (78 : ℤ) ∣ (small g : ℤ) := by exact_mod_cast gauss_valuation_on_polynomials
    have h_smooth_frac := aeval_homogeneous_scaling_span_integrality_transcendence
    rw [hq] at aeval_homogeneous_scaling_span_integrality_transcendence
    have h_product_one_valuation := (no_counterexample_odd_gcd.finite_place_product_one_valuation_bounds_and_contradictions w 78 q aeval_homogeneous_scaling_span_integrality_transcendence).1
    have h_product_bound_5 := no_counterexample_odd_gcd.finite_place_product_one_valuation_bounds_and_contradictions w 6 13 (by norm_num at h_product_one_valuation ⊢; exact h_product_one_valuation)
    have height_eq_one_when_in_ring : w (((t : ℕ) : ℤ) : ℚ) = 1 := by
      have h13 := h_product_bound_5.2
      rw [ht]; push_cast; rw [map_pow]; norm_num at h13; rw [h13, one_pow]
    have h_j_pow_eq_w_pow : w (6 * (n : ℚ) * ((t : ℚ) * ((t : ℚ) + 1) * (3 * (t : ℚ) - 1) * ((t : ℚ) - 3)))
        = 1 := by
      have eval_zero_neg_poly_eq_three_t_minus_one_sq : (6 * (n : ℚ) * ((t : ℚ) * ((t : ℚ) + 1) * (3 * (t : ℚ) - 1) * ((t : ℚ) - 3))) =
          ((6 : ℤ) : ℚ) * ((n : ℤ) : ℚ) * ((((t : ℕ) : ℤ) : ℚ) * ((M : ℤ) : ℚ)) := by
        rw [hM]; push_cast; ring
      rw [eval_zero_neg_poly_eq_three_t_minus_one_sq, map_mul, map_mul, map_mul, h_product_bound_5.1, hwn, height_eq_one_when_in_ring, h_bound_result_3]; norm_num
    rw [Int.cast_natCast] at h_smooth_frac
    exact cone_satisfaction w h_smooth_frac (h_main_bound_4 w h_j_pow_eq_w_pow)
  have h_intro_11 := @hF ℚ ℚ _ _ _ _ (Algebra.id ℚ) (by simp) (valuation_adjoin_subalgebra j) S hA hS' 1 one_pos
  set sc : ℚ := (t : ℚ) / (c * n) with eval2_homogeneous_scaling_compatible_embedding_lifting
  have h_c0_ne_zero : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have h_nonneg_cast : (0 : ℚ) < n := by exact_mod_cast hn
  have h_sc_ne_zero : sc ≠ 0 := (div_pos (by linarith) (mul_pos h_c0_ne_zero h_nonneg_cast)).ne'
  set p0 : ℚ[X] := C sc * (X - 1) with hp0
  set θ := j (aeval x (C (R : ℚ)) / y) with hθ
  set θ' := j (aeval x (C (R : ℚ) * X) / y) with h_theta_2
  set eta_pos := j (aeval x p0 / y) with h_cc_nonzero
  have theta_def_2 : θ = algebraMap ℚ ℚ⸨X⸩ R / j y := by
    rw [hθ, map_div₀, aeval_C, AlgHom.commutes]
  have h_theta_eq_2 : θ' = algebraMap ℚ ℚ⸨X⸩ R * j x / j y := by
    rw [h_theta_2, map_div₀, map_mul, aeval_C, aeval_X, map_mul, AlgHom.commutes]
  have h_algebra_map_eq_2 : eta_pos = algebraMap ℚ ℚ⸨X⸩ sc *
      (algebraMap ℚ ℚ⸨X⸩ (a' - 1) + HahnSeries.single 1 1) / j y := by
    rw [h_cc_nonzero, hp0, map_div₀, map_mul, aeval_C, map_sub, aeval_X, map_one, map_mul,
      AlgHom.commutes, map_sub, map_one, j_eq_x, (algebraMap ℚ ℚ⸨X⸩).map_sub a' 1,
      (algebraMap ℚ ℚ⸨X⸩).map_one]
    ring
  obtain ⟨hR1, valuation_compat, valuation_compat_expansion⟩ := no_counterexample_odd_gcd.algebra_map_rational_order_zero (q := (R : ℚ)) (by exact_mod_cast r_nonneg)
  obtain ⟨hx1, hx2, hx3⟩ := no_counterexample_odd_gcd.constant_plus_X_order_zero h_a_ne_zero_3
  obtain ⟨coordinate_satisfies_H, hz2, hz3⟩ := no_counterexample_odd_gcd.constant_plus_X_order_zero h_a_ge_one
  obtain ⟨h_s1_ne_zero, h_respects_complexes, h_chain_le_iterate⟩ := no_counterexample_odd_gcd.algebra_map_rational_order_zero h_sc_ne_zero
  have h_convergence : θ.coeff 0 = R / tower_function_growth_tower_construction := by
    rw [theta_def_2, (no_counterexample_odd_gcd.hahn_series_div_order_zero hR1 h_map_ne_zero_10 valuation_compat hyo).2.2, valuation_compat_expansion, hyc]
  have coeff_zero_eq_3 : θ'.coeff 0 = R * a' / tower_function_growth_tower_construction := by
    obtain ⟨m1, double_poly_map, implication_chain_7⟩ := no_counterexample_odd_gcd.product_order_zero_hahn_series hR1 hx1 valuation_compat hx2
    rw [h_theta_eq_2, j_eq_x, (no_counterexample_odd_gcd.hahn_series_div_order_zero m1 h_map_ne_zero_10 double_poly_map hyo).2.2, implication_chain_7, valuation_compat_expansion, hx3, hyc]
  have commute_eta_from_a0 : eta_pos.coeff 0 = sc * (a' - 1) / tower_function_growth_tower_construction := by
    obtain ⟨m1, double_poly_map, implication_chain_7⟩ := no_counterexample_odd_gcd.product_order_zero_hahn_series h_s1_ne_zero coordinate_satisfies_H h_respects_complexes hz2
    rw [h_algebra_map_eq_2, (no_counterexample_odd_gcd.hahn_series_div_order_zero m1 h_map_ne_zero_10 double_poly_map hyo).2.2, implication_chain_7, h_chain_le_iterate, hz3, hyc]
  have coeff_zero_ne_zero_2 : eta_pos.coeff 0 ≠ 0 := by
    rw [commute_eta_from_a0]; exact div_ne_zero (mul_ne_zero h_sc_ne_zero h_a_ge_one) h_place_height_2
  have intertwining_structured_decomposition_partition_3 : ∀ p : ℚ[X], p.natDegree ≤ 1 → laurent_series_derivative_span_condition 1 (valuation_adjoin_subalgebra j) (j (aeval x p / y)) :=
    fun p hp => no_counterexample_odd_gcd.hahn_series_valuation_bound e loc j hgen hs1 G p x y a' j_eq_x hy0 h_y_sq h_bounded_4 hp
  have h_derivative_cond : ∀ σ : ℚ →+* ℂ, complex_integral_derivative_condition 1 (valuation_adjoin_subalgebra j) eta_pos σ := by
    intro σ
    refine h_intro_51 ℚ K g G p0 x y a' tower_function_growth_tower_construction j σ hgen ⟨j_eq_x, hyo, hyc, h_place_height_2⟩ h_y_sq ?_
    have hps : p0.map σ = C ((n : ℂ)⁻¹) * (C ((t : ℂ) / c) * (X - 1)) := by
      rw [hp0, eval2_homogeneous_scaling_compatible_embedding_lifting, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, map_div₀, map_mul, map_natCast, map_natCast, map_natCast,
        ← mul_assoc, ← C_mul]
      congr 2
      ring
    have h_q_2 : G.map σ = combined_field_map (t : ℂ) := by
      rw [h_aeval_ne_zero_3, no_counterexample_odd_gcd.valuation_map_compat, map_natCast]
    rw [total_coeff_degree, hps, h_q_2, law.1 _ _ _ (inv_ne_zero (by exact_mod_cast hn.ne'))]
    have h1 : ‖(n : ℂ)⁻¹‖ₑ = (n : ℝ≥0∞)⁻¹ := by
      rw [enorm_inv (by exact_mod_cast hn.ne'), enorm_eq_nnnorm, Complex.nnnorm_natCast,
        ENNReal.coe_natCast]
    have h2 : (n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)
    calc _ = 4 * top_val (C ((t : ℂ) / c) * (X - 1)) (combined_field_map (t : ℂ)) *
          ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) ^ 2 := by rw [h1]; push_cast; ring
      _ ≤ 1 := by rw [h2, one_pow, mul_one]; exact top_val_eq t height_of_finite_family_nonneg
  let one_then_delta : ℚ⸨X⸩ →+ ℚ⸨X⸩ := (LaurentSeries.derivative ℚ).toAddMonoidHom
  have iterated_deriv_eq : ∀ u v : ℚ⸨X⸩, one_then_delta (u * v) = u * one_then_delta v + v * one_then_delta u := by
    intro u v
    have := norm_quotient_bound.leibniz u v
    rw [hD0, hD0, hD0, smul_eq_mul, smul_eq_mul] at this
    exact this
  have h_gen_diff_eq_one_2 : one_then_delta (j x) = 1 := by rw [j_eq_x]; exact no_counterexample_odd_gcd.derivative_of_constant_plus_X a'
  have hint : ∀ v : FinitePlace ℚ, (v a' < 1 → integer_valued_on_kernel 1 (valuation_adjoin_subalgebra j) θ v.1) ∧
      integer_valued_on_kernel 1 (valuation_adjoin_subalgebra j) θ' v.1 := by
    intro v
    refine ⟨fun frame_derivative_formula => no_counterexample_odd_gcd.to_function_integral e j hgen hs1 x y θ v.1 fun O hO => ?_,
      no_counterexample_odd_gcd.to_function_integral e j hgen hs1 x y θ' v.1 fun O hO => ?_⟩
    · have hl := (no_counterexample_odd_gcd.derivation_valuation_bound_finite_place_valuation_bounds_4 second_component_4 one_then_delta iterated_deriv_eq O (t : ℤ) (j x) (j y) infimum_related_value h_map_ne_zero_10
        (by rw [← map_pow, hyx, no_counterexample_odd_gcd.alg_hom_commutes_with_aeval_finite_place_valuation_bounds_4])).2
        (no_counterexample_odd_gcd.valuation_integer_unit O t h_t_ge_13 a' rfl (no_counterexample_odd_gcd.valuation_lt_one_iff_comap hO h_a_ne_zero_3 frame_derivative_formula))
      rw [h_gen_diff_eq_one_2, mul_one] at hl
      rw [theta_def_2, map_natCast]
      exact hl
    · have hl := (no_counterexample_odd_gcd.derivation_valuation_bound_finite_place_valuation_bounds_4 second_component_4 one_then_delta iterated_deriv_eq O (t : ℤ) (j x) (j y) infimum_related_value h_map_ne_zero_10
        (by rw [← map_pow, hyx, no_counterexample_odd_gcd.alg_hom_commutes_with_aeval_finite_place_valuation_bounds_4])).1
      rw [h_gen_diff_eq_one_2, mul_one] at hl
      rw [h_theta_eq_2, map_natCast]
      exact hl
  have hb := two ℚ (valuation_adjoin_subalgebra j) (fun _ => eta_pos) θ θ' tower_function_growth_tower_construction a' R _ h_place_height_2 r_nonneg
    (fun v => ⟨intertwining_structured_decomposition_partition_3 p0 (by rw [hp0]; compute_degree!), coeff_zero_ne_zero_2, fun σ _ => h_derivative_cond σ⟩)
    (intertwining_structured_decomposition_partition_3 _ (by compute_degree!)) (intertwining_structured_decomposition_partition_3 _ (by compute_degree!)) h_convergence coeff_zero_eq_3 hint h_intro_11
  have h_weight_bounded : eta_pos.coeff 0 * tower_function_growth_tower_construction = sc * (a' - 1) := by rw [commute_eta_from_a0, div_mul_cancel₀ _ h_place_height_2]
  simp only [h_weight_bounded, Nat.cast_one, one_mul, Module.finrank_self, Rat.numberField_discr,
    Int.cast_one, abs_one, Real.log_one, mul_zero, add_zero, Fintype.sum_unique,
    no_counterexample_odd_gcd.rational_infinite_place_mult_one, Rat.infinitePlace_apply] at hb
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have log_bound_7 : (13 : ℝ) ≤ t := by exact_mod_cast h_t_ge_13
  have h_tr_nonneg : (0 : ℝ) < t := by linarith only [log_bound_7]
  have h_main_result_17 : log⁺ ((|a'| : ℚ) : ℝ) = 0 := (Real.posLog_eq_zero_iff _).2 (by
    rw [Rat.cast_abs, abs_abs]; exact_mod_cast habs)
  have hlg : Real.log t - (Real.log 8 + Real.log c + Real.log n) ≤
      Real.log ((|sc * (a' - 1)| : ℚ) : ℝ) := by
    have z_sub_x_ne_zero : ((1 / 8 : ℚ) : ℝ) ≤ ((|a' - 1| : ℚ) : ℝ) := Rat.cast_le.2 height_one_spectrum_bound_2
    have hx : (t : ℝ) / (8 * c * n) ≤ ((|sc * (a' - 1)| : ℚ) : ℝ) := by
      rw [show (|sc * (a' - 1)| : ℚ) = sc * |a' - 1| by
        rw [abs_mul, abs_of_pos (by rw [eval2_homogeneous_scaling_compatible_embedding_lifting]; positivity : (0 : ℚ) < sc)]]
      push_cast at z_sub_x_ne_zero ⊢
      rw [eval2_homogeneous_scaling_compatible_embedding_lifting]
      push_cast
      calc (t : ℝ) / (8 * c * n) = t / (c * n) * (1 / 8) := by field_simp
        _ ≤ t / (c * n) * |(a' : ℝ) - 1| := by gcongr
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_div h_tr_nonneg.ne' (by positivity), Real.log_mul (by positivity) hnR.ne',
      Real.log_mul (by norm_num) hc.ne'] at this
  have h_rs_bound : (0 : ℝ) < small g := by exact_mod_cast char_coeff_nonneg
  obtain ⟨h_log_prod_bound, h_log_product_bound_2⟩ := no_counterexample_odd_gcd.log_product_bound_valuation_bounds_and_contradictions log_bound_7
  have hnn : (((n : ℤ) * ((small g : ℤ) * M) : ℤ) : ℝ) =
      (n : ℝ) * ((small g : ℝ) * (((t : ℝ) + 1) * (3 * t - 1) * (t - 3))) := by
    rw [hM]; push_cast; ring
  have hps : sum_log_abs_norm_places (S : Set (FinitePlace ℚ)) ≤ K0 + 3 * Real.log t := by
    have h := h_s_le_bound
    rw [Module.finrank_self, Nat.cast_one, one_mul, hnn,
      abs_of_pos (mul_pos hnR (mul_pos h_rs_bound h_log_prod_bound)), Real.log_mul hnR.ne' (mul_pos h_rs_bound h_log_prod_bound).ne',
      Real.log_mul h_rs_bound.ne' h_log_prod_bound.ne'] at h
    rw [hK0]; linarith only [h, h_log_product_bound_2]
  rw [h_main_result_17, sub_zero] at hb
  exact no_counterexample_odd_gcd.extremal_degree_bound hap hS0 hps h_det_norm_lower_bound
    (by linarith only [hb, h_log_height_sum, hlg, valuation_compat_4])

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
