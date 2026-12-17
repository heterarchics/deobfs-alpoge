module
public import Proofs.height_polynomial_root_bound
public import Proofs.bounded_poly_coefficients
public import Proofs.northcott_height_bound
public import Proofs.sum_log_norms_bound

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

def height_bound_formula_def (e H : ℕ) : ℕ :=
  e * height_bound_fn e (e * H) + e * height_bound_fn e H +
    (e + 1) * H * ((e + 1) * H + 1) ^ e + 1

theorem height_bound_monotone_valuation_height_bounds_5_3 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    height_bound_formula_def e H ≤ height_bound_formula_def e' H' := by
  unfold height_bound_formula_def
  gcongr
  all_goals first
    | exact height_bound_fn_monotone he (Nat.mul_le_mul he hH)
    | exact height_bound_fn_monotone he hH
    | omega

theorem height_bound_primrec_valuation_height_bounds_5_3 : Primrec₂ height_bound_formula_def := by
  have house_pow_le_pow_house : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hE : Primrec fun q : ℕ × ℕ => q.1 := Primrec.fst
  have hR' : Primrec fun q : ℕ × ℕ => height_bound_fn q.1 (q.1 * q.2) :=
    height_bound_fn_primrec.comp hE (Primrec.nat_mul.comp hE Primrec.snd)
  have hR : Primrec fun q : ℕ × ℕ => height_bound_fn q.1 q.2 :=
    height_bound_fn_primrec.comp hE Primrec.snd
  have hA : Primrec fun q : ℕ × ℕ => (q.1 + 1) * q.2 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp hE (Primrec.const 1)) Primrec.snd
  have hM : Primrec fun q : ℕ × ℕ => (q.1 + 1) * q.2 * ((q.1 + 1) * q.2 + 1) ^ q.1 :=
    Primrec.nat_mul.comp hA (house_pow_le_pow_house.comp (Primrec.nat_add.comp hA (Primrec.const 1)) hE)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_mul.comp hE hR') (Primrec.nat_mul.comp hE hR)) hM) (Primrec.const 1)

private lemma height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma height_poly_nonneg {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) :
    0 ≤ defect_sum f x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => log_natCast_nonneg _) (Nat.cast_nonneg _)

private lemma height_comp_bound {p g G Q : ℚ[X]} {N n : ℕ} (hn : n ≠ 0)
    (hQ : G ^ N = g.comp p * Q)
    (hnp : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x p) ≤ 1)
    (n_lt_q : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x Q) ≤ 1)
    {F : Type} [Field F] [NumberField F] (x : F) (hG : aeval x G ≠ 0) :
    defect_sum g (aeval x p) ≤ defect_sum G x + log n := by
  have hQf : {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F x ∨ v.valuation F (aeval x G) < 1}.Finite :=
    ((finite_valuations_gt_one x).union (finite_valuations_lt_one hG)).subset fun _ boolean_component_weight => boolean_component_weight
  have key := sum_log_norm_subadditive_valuation_height_bounds_5
    (P := fun v => 1 < v.valuation F (aeval x p) ∨ v.valuation F (aeval (aeval x p) g) < 1)
    (Q := fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x G) < 1)
    (R := fun v => (n : 𝓞 F) ∈ v.asIdeal) hQf (finite_primes_containing_element_valuation_height_bounds_5 hn) (by
      intro v boolean_component_weight
      refine (em ((n : 𝓞 F) ∈ v.asIdeal)).elim Or.inr fun hR => Or.inl ?_
      refine (em (1 < v.valuation F x)).elim Or.inl fun hx => Or.inr ?_
      have hx' : v.valuation F x ≤ 1 := not_lt.mp hx
      rcases boolean_component_weight with boolean_component_weight | boolean_component_weight
      · exact absurd (hnp F x v hR hx') (not_le.mpr boolean_component_weight)
      · have h1 : v.valuation F (aeval x (G ^ N)) < 1 := by
          rw [hQ, map_mul, aeval_comp, map_mul]
          exact mul_lt_one_of_lt_of_le boolean_component_weight (n_lt_q F x v hR hx')
        rw [map_pow, map_pow] at h1
        by_contra h
        exact absurd h1 (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp h) N)))
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hc := sum_log_norms_le_log_n_main F n hn
  unfold defect_sum
  refine (div_le_div_of_nonneg_right key hd).trans ?_
  rw [add_div]
  linarith

private lemma exists_integer_poly_lift_valuation_height_bounds_5 {P : ℚ[X]} {e H : ℕ} (h : poly_bounded_coeffs P e H) :
    ∃ P' : ℤ[X], P'.map (Int.castRingHom ℚ) = P ∧ ∀ i, |P'.coeff i| ≤ (H : ℤ) := by
  obtain ⟨P', hP'⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts P).2 fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩)
  refine ⟨P', hP', fun i => ?_⟩
  obtain ⟨z, h_mem_6, hz⟩ := h.2 i
  have h1 := congrArg (fun Q => Q.coeff i) hP'
  simp only [coeff_map, eq_intCast] at h1
  rwa [show P'.coeff i = z by exact_mod_cast h1.trans hz.symm]

private lemma int_poly_valuation_le_one {F : Type} [Field F] [NumberField F] (P : ℤ[X]) {x : F}
    (v : HeightOneSpectrum (𝓞 F)) (hx : v.valuation F x ≤ 1) :
    v.valuation F (aeval x (P.map (Int.castRingHom ℚ))) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, coeff_map]
  refine mul_le_one' ?_ (pow_le_one' hx i)
  have h : algebraMap ℚ F (Int.castRingHom ℚ (P.coeff i)) = algebraMap (𝓞 F) F (P.coeff i : 𝓞 F) := by
    simp
  rw [h]
  exact v.valuation_le_one _

private lemma divisor_quotient_valuation_bound {P G : ℚ[X]} {e M e' H' N : ℕ} (hP0 : P ≠ 0) (hP : poly_bounded_coeffs P e M)
    (hG : poly_bounded_coeffs G e' H') (hPG : P ∣ G ^ N) :
    ∃ (n : ℕ) (Q : ℚ[X]), 0 < n ∧ n ≤ M ∧ G ^ N = P * Q ∧
      ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
        (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x Q) ≤ 1 := by
  obtain ⟨f, hf, hfM⟩ := exists_integer_poly_lift_valuation_height_bounds_5 hP
  obtain ⟨g, hg, -⟩ := exists_integer_poly_lift_valuation_height_bounds_5 (hG.pow N)
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by rintro rfl; exact hP0 (by rw [← hf, Polynomial.map_zero])
  have derivation_valuation_transfer_from_hypotheses : ((f.content.natAbs : ℕ) : ℤ) = f.content :=
    Int.natAbs_of_nonneg (Int.nonneg_of_normalize_eq_self normalize_content)
  have quadratic_form_real_part_nonnegativity : 0 < f.content.natAbs := Int.natAbs_pos.2 (mt content_eq_zero_iff.1 rational_in_zmultiples_implies_zero)
  have bilinear_form_neg_left : P = C ((f.content.natAbs : ℕ) : ℚ) * f.primPart.map (Int.castRingHom ℚ) := by
    rw [← hf]
    conv_lhs => rw [eq_C_content_mul_primPart f]
    rw [Polynomial.map_mul, map_C, ← derivation_valuation_transfer_from_hypotheses]
    simp
  have hdvd : f.primPart.map (Int.castRingHom ℚ) ∣ g.map (Int.castRingHom ℚ) := by
    rw [hg]
    exact (Dvd.intro_left _ bilinear_form_neg_left.symm).trans hPG
  obtain ⟨Q₁, hQ₁⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ f.isPrimitive_primPart).2 hdvd
  refine ⟨f.content.natAbs, C ((f.content.natAbs : ℚ)⁻¹) * Q₁.map (Int.castRingHom ℚ), quadratic_form_real_part_nonnegativity, ?_, ?_, ?_⟩
  · have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 rational_in_zmultiples_implies_zero
    have h1 : f.content.natAbs ∣ f.leadingCoeff.natAbs := Int.natAbs_dvd_natAbs.2 (content_dvd_coeff _)
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 hlc) h1
    have h3 : (f.leadingCoeff.natAbs : ℤ) ≤ M := by
      rw [Int.natCast_natAbs]
      exact hfM f.natDegree
    omega
  · have hc : C ((f.content.natAbs : ℕ) : ℚ) * C ((f.content.natAbs : ℚ)⁻¹) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ (by exact_mod_cast quadratic_form_real_part_nonnegativity.ne'), C_1]
    rw [← hg, hQ₁, Polynomial.map_mul, bilinear_form_neg_left]
    calc _ = C ((f.content.natAbs : ℕ) : ℚ) * C ((f.content.natAbs : ℚ)⁻¹) *
          (f.primPart.map (Int.castRingHom ℚ) * Q₁.map (Int.castRingHom ℚ)) := by rw [hc, one_mul]
      _ = _ := by ring
  · intro F _ _ x v hn hx
    rw [map_mul, aeval_C, map_mul]
    refine mul_le_one' (le_of_eq ?_) (int_poly_valuation_le_one Q₁ v hx)
    have h1 : v.valuation F (algebraMap (𝓞 F) F (f.content.natAbs : 𝓞 F)) = 1 :=
      v.valuation_eq_one_iff_notMem.2 hn
    simp only [map_natCast] at h1
    simp only [map_inv₀, map_natCast, h1, inv_one]

theorem height_transfer_composition {p g G : ℚ[X]} {e H : ℕ} (hp1 : 1 ≤ p.natDegree)
    (h_g_dominates : g.comp p = derivative p * G) (h_min_spec : G ≠ 0) (hN : ∃ N : ℕ, g.comp p ∣ G ^ N) (hp : poly_bounded_coeffs p e H)
    (hg : poly_bounded_coeffs g e H) (h_q_2 : poly_bounded_coeffs G e H) {ε analytic_group_data : ℝ} (hε0 : 0 < ε) (strong_kernel_prop : 0 ≤ analytic_group_data)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : -log 2 ≤ B)
    (has_deriv_at_smul_single : vojta_inequality_for_field F g (ε / p.natDegree) (B + analytic_group_data)) : vojta_inequality_for_field F G ε (B + (analytic_group_data + height_bound_formula_def e H)) := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp1
  have hp' : derivative p ≠ 0 := fun h => by have := derivative_eq_zero.mp h; omega
  have one_le_h : 1 ≤ H := by
    obtain ⟨z, hz, h_z_pow_eq⟩ := hp.2 p.natDegree
    have norm_nonneg_z : z ≠ 0 := by
      rintro rfl
      exact hp0 (leadingCoeff_eq_zero.1 (by rw [leadingCoeff, ← h_z_pow_eq]; simp))
    exact_mod_cast (Int.one_le_abs norm_nonneg_z).trans hz
  have h_g_comp_ne_zero : g.comp p ≠ 0 := by rw [h_g_dominates]; exact mul_ne_zero hp' h_min_spec
  obtain ⟨N, hN⟩ := hN
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (e + 1) * H * ((e + 1) * H + 1) ^ e := ⟨_, rfl⟩
  obtain ⟨n, Q, quadratic_form_real_part_nonnegativity, hm_root, hQ, n_lt_q⟩ := divisor_quotient_valuation_bound h_g_comp_ne_zero (hg.comp hp) h_q_2 hN
  rw [← hM] at hm_root
  have h_cleared_bounded : poly_cleared_bounded (1 : ℚ[X]) e H := poly_bounded_coeffs.poly_bounded_implies_cleared ⟨by simp, fun i => ⟨if i = 0 then 1 else 0,
    by split_ifs <;> simp; omega, by simp only [coeff_one]; split_ifs <;> simp_all⟩⟩ one_le_h
  have hc := fun x : F => ht_ratio_main_bound isCoprime_one_right (hp.poly_bounded_implies_cleared one_le_h) h_cleared_bounded F x
  have h_second_component_9 := height_bound_from_polynomial_root hp'
    (hp.predicate_closed_under_derivative.poly_bounded_implies_cleared (by simpa using Nat.mul_le_mul (hp1.trans hp.1) one_le_h)) F
  have hK : ((height_bound_formula_def e H : ℕ) : ℝ) =
      e * (height_bound_fn e (e * H) : ℝ) + e * (height_bound_fn e H : ℝ) + M + 1 := by
    rw [hM]; unfold height_bound_formula_def; push_cast; ring
  have h_height_nonneg_3 : (0 : ℝ) ≤ height_bound_fn e H := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have r_nonneg : 0 ≤ e * (height_bound_fn e H : ℝ) ∧ 0 ≤ e * (height_bound_fn e (e * H) : ℝ) :=
    ⟨mul_nonneg he0 h_height_nonneg_3, mul_nonneg he0 (Nat.cast_nonneg _)⟩
  have nonvanishing_log_representation : log 2 < 1 ∧ log (n : ℝ) ≤ M := ⟨by linarith [Real.log_two_lt_d9], by
    linarith [Real.log_le_sub_one_of_pos (x := (n : ℝ)) (by exact_mod_cast quadratic_form_real_part_nonnegativity),
      (by exact_mod_cast hm_root : (n : ℝ) ≤ M)]⟩
  have hnp : ∀ (F : Type) [Field F] [NumberField F] (x : F) (v : HeightOneSpectrum (𝓞 F)),
      (n : 𝓞 F) ∉ v.asIdeal → v.valuation F x ≤ 1 → v.valuation F (aeval x p) ≤ 1 := by
    intro F _ _ x v _ hx
    obtain ⟨P, hP, -⟩ := exists_integer_poly_lift_valuation_height_bounds_5 hp
    exact hP ▸ int_poly_valuation_le_one P v hx
  have h_degree_norm_bound : (G.natDegree : ℝ) ≤ e := by exact_mod_cast h_q_2.1
  have h_separation_4 : (g.natDegree : ℝ) ≤ e := by exact_mod_cast hg.1
  have hm0 : (0 : ℝ) < p.natDegree := by exact_mod_cast hp1
  have logHeight_nat_bound : g.natDegree * p.natDegree + 1 = p.natDegree + G.natDegree := by
    have h := congrArg natDegree h_g_dominates
    rw [natDegree_comp, natDegree_mul hp' h_min_spec, natDegree_derivative] at h
    omega
  set a : ℝ := (g.natDegree : ℝ) - 1 - ε / p.natDegree with a_norm_sq
  have total_coeff_degree : (G.natDegree : ℝ) - 1 - ε = p.natDegree * a := by
    have h := congrArg (Nat.cast (R := ℝ)) logHeight_nat_bound
    push_cast at h
    rw [a_norm_sq]; field_simp; linarith
  have max_height_le_n_times : a ≤ e := by linarith [div_pos hε0 hm0]
  intro x scaled_denominator_result
  have htx := height_nonneg_height_reduction_main_theorem x
  have htc := height_poly_nonneg G x
  rw [hK]
  by_cases hx : aeval x (derivative p) = 0
  · have h2 : ((G.natDegree : ℝ) - 1 - ε) * ht x ≤ e * (height_bound_fn e (e * H) : ℝ) :=
      calc ((G.natDegree : ℝ) - 1 - ε) * ht x ≤ G.natDegree * ht x := by nlinarith
        _ ≤ e * (height_bound_fn e (e * H) : ℝ) := mul_le_mul h_degree_norm_bound (h_second_component_9    x hx) htx he0
    linarith
  rw [total_coeff_degree]
  by_cases ha : 0 ≤ a
  · have hgx : aeval (aeval x p) g ≠ 0 := by rw [← aeval_comp, h_g_dominates, map_mul]; exact mul_ne_zero hx scaled_denominator_result
    have h1 : a * ht (aeval x p) ≤ defect_sum    g (aeval x p) + (B + analytic_group_data) := has_deriv_at_smul_single (aeval x p) hgx
    have h2 := hc x
    simp only [map_one, div_one, natDegree_one, Nat.max_zero] at h2
    have h3 : (p.natDegree : ℝ) * ht x - height_bound_fn e H ≤ ht (aeval x p) := by
      linarith [(abs_le.mp h2).1]
    have h4 := height_comp_bound quadratic_form_real_part_nonnegativity.ne' hQ hnp     n_lt_q x scaled_denominator_result
    have h5 : a * (p.natDegree * ht x - height_bound_fn e H) ≤ a * ht (aeval x p) :=
      mul_le_mul_of_nonneg_left h3 ha
    have reduction_coordinate_height_dichotomy : a * (height_bound_fn e H : ℝ)      ≤ e * height_bound_fn e H :=
      mul_le_mul_of_nonneg_right max_height_le_n_times h_height_nonneg_3
    nlinarith
  · have h1 : (p.natDegree : ℝ) * a * ht x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hm0.le (not_le.mp ha).le) htx
    linarith

end valuation_height_bounds_4
