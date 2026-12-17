import Proofs.norm_bound_approximation
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical

namespace bilinear_height_inequality

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

theorem valuation_order_preserved {b : Valuation Ω ℝ≥0} {V : ValuationSubring K} (hb : adjoin_simple_condition b V) {a a' : Ω}
    (ha' : a' ≠ 0) (h : b a ≤ b a') :
    V.valuation (algebraMap Ω K a) ≤ V.valuation (algebraMap Ω K a') := by
  rw [valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V (by simpa using ha'), ← map_div₀]
  exact hb _ (by rw [map_div₀]; exact div_le_one_of_le₀ h (by simp))

theorem valuation_of_integral_closure_singleton_omega [IsAlgClosed K] {b : Valuation Ω ℝ≥0} {V : ValuationSubring K} (hb : adjoin_simple_condition b V) :
    ∃ τ : Ω, τ ≠ 0 ∧ b τ = max 1 (b t) ∧ integral_element_structure.weight_function_sieve_bilinear_intersection_axioms (ef K t) V = V.valuation (algebraMap Ω K τ) := by
  have hs : (![1, algebraMap Ω K t] : Fin 2 → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have e : integral_element_structure.weight_function_sieve_bilinear_intersection_axioms (ef K t) V = max (V.valuation 1) (V.valuation (algebraMap Ω K t)) := by
    rw [ef, integral_element_structure.valuation_of_support_divisor hs]
    simp [Fin.univ_succ]
  by_cases ht : b t ≤ 1
  · refine ⟨1, one_ne_zero, by simp [ht], ?_⟩
    rw [e, max_eq_left]
    · simp
    · have h1 := valuation_order_preserved (K := K) hb one_ne_zero (a := t) (by simpa using ht)
      rwa [map_one] at h1
  · have height_of_finite_family_nonneg : t ≠ 0 := by rintro rfl; simp at ht
    refine ⟨t, height_of_finite_family_nonneg, (max_eq_right (not_le.1 ht).le).symm, ?_⟩
    rw [e, max_eq_right]
    have h1 := valuation_order_preserved          (K := K) hb height_of_finite_family_nonneg (a := 1) (by simpa using (not_le.1 ht).le)
    rwa [map_one] at h1

theorem exponential_polynomial_inequality {A C T : ℝ≥0} (hA : 0 < A) (hC : 0 < C) (hT : 1 ≤ T) (n p₁ p₂ : ℕ) (q : ℝ)
    (hq : (n : ℝ) * q = p₁ - p₂) (h : 0 ≤ -neg_log C + q * neg_log T + neg_log A) : A ^ n * T ^ p₁ ≤ C ^ n * T ^ p₂ := by
  have valuation_subring_integral_2 : 0 < T := zero_lt_one.trans_le hT
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  simp only [neg_log] at h
  have e : (n : ℝ) * (q * Real.log T) = (p₁ - p₂) * Real.log T := by rw [← mul_assoc, hq]
  have hn : (0 : ℝ) ≤ n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h hn]

theorem hyperelliptic_uniform_boundedness_main (valuation_extension_property_via_adjoin : hyperelliptic_data_bundle) (hL : transcendental_extension_setup L t) [IsAlgClosed K] : algebraic_independence_bounding L Ω (ef K t) := by
  refine integral_element_structure.bounded_iff_exists_valuation_bound.2 ⟨1, one_ne_zero, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := ((valuation_extension_property_via_adjoin.under L Ω t hL K V).1).1 hV
  obtain ⟨τ, g_nonzero_tau, hτ, hf⟩ := valuation_of_integral_closure_singleton_omega (t := t) hb
  have h1 := valuation_order_preserved (K := K) hb g_nonzero_tau (a := 1) (by rw [hτ, map_one]; exact le_max_left _ _)
  rwa [map_one, ← hf] at h1

theorem perturbed_divisor_existence (k : main_prop_structure) (valuation_extension_property_via_adjoin : hyperelliptic_data_bundle) (hL : transcendental_extension_setup L t) [IsAlgClosed K] (N : lattice_integral_closure K) (c : ring_hom_data L t → Ω)
    (hc : ∀ b, c b ≠ 0) (hs : finite_dg_structure fun b => -neg_log (b.1 (c b)))
    (hN : ∀ b V, adjoin_simple_condition b.1 V → ∀ u, good_element_structure_derivation_valuation_approximation N V u → algebraMap Ω K (c b) / u ∈ V) (q : ℚ)
    (hq : (q : ℝ) < step_mean fun b : ring_hom_data L t => -neg_log (b.1 (c b))) : algebraic_independence_bounding L Ω (N - q • ef K t) := by
  obtain ⟨hT, hTm, -⟩ := valuation_extension_property_via_adjoin.valuation_growth L Ω t hL
  have extended_model := k.local_existence_main hL
  have h_witness_16 : finite_dg_structure fun b : ring_hom_data L t => (q : ℝ) * neg_log (max 1 (b.1 t)) :=
    finite_dg_structure.map₂ extended_model.both (fun y _ => (q : ℝ) * y) (by simp) hT hT
  have hψ : finite_dg_structure fun b : ring_hom_data L t => -neg_log (b.1 (c b)) + (q : ℝ) * neg_log (max 1 (b.1 t)) :=
    finite_dg_structure.map₂ extended_model.both (· + ·) (by simp) hs h_witness_16
  have hm : step_mean (fun b : ring_hom_data L t => -neg_log (b.1 (c b)) + (q : ℝ) * neg_log (max 1 (b.1 t))) =
      (step_mean fun b : ring_hom_data L t => -neg_log (b.1 (c b))) - q := by
    have h1 : step_mean (fun b : ring_hom_data L t => -neg_log (b.1 (c b)) + (q : ℝ) * neg_log (max 1 (b.1 t))) =
        (step_mean fun b : ring_hom_data L t => -neg_log (b.1 (c b))) + step_mean fun b : ring_hom_data L t => (q : ℝ) * neg_log (max 1 (b.1 t)) :=
      extended_model.integral_axioms_2.add _ _ hs h_witness_16
    have h2 : (step_mean fun b : ring_hom_data L t => (q : ℝ) * neg_log (max 1 (b.1 t))) =
        (q : ℝ) * step_mean fun b : ring_hom_data L t => neg_log (max 1 (b.1 t)) :=
      extended_model.integral_axioms_2.smul (q : ℝ) _ hT
    rw [h1, h2, hTm]
    ring
  obtain ⟨a, ha0, ha⟩ := valuation_extension_property_via_adjoin.core_K_indexed L Ω t hL _ hψ (by rw [hm]; linarith)
  refine integral_element_structure.bounded_iff_exists_valuation_bound.2 ⟨algebraMap Ω K a, by simpa using ha0, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := ((valuation_extension_property_via_adjoin.under L Ω t hL K V).1).1 hV
  have hnq : (q.den : ℚ) * q = (q.num.toNat : ℚ) - ((-q.num).toNat : ℚ) := by
    rw [mul_comm, Rat.mul_den_eq_num]
    exact_mod_cast (Int.toNat_sub_toNat_neg q.num).symm
  have hD : (q.den : ℚ) • (N - q • ef K t) + (q.num.toNat : ℚ) • ef K t =
      (q.den : ℚ) • N + ((-q.num).toNat : ℚ) • ef K t := by
    rw [smul_sub, smul_smul, hnq, sub_smul]
    abel
  have log_height_upper_bound_height_bounds_and_monotonicity := congrArg (fun D => integral_element_structure.weight_function_sieve_bilinear_intersection_axioms D V) hD
  simp only [integral_element_structure.S_bound_add_le_shift, integral_element_structure.valuation_nsmul_divisor] at log_height_upper_bound_height_bounds_and_monotonicity
  obtain ⟨τ, g_nonzero_tau, hτ, hf⟩ := valuation_of_integral_closure_singleton_omega (t := t) hb
  obtain ⟨u, hu0, hu⟩ := integral_element_structure.divisor_valuation_exists_nonzero N V
  have hcu : V.valuation (algebraMap Ω K (c b)) ≤ integral_element_structure.weight_function_sieve_bilinear_intersection_axioms N V := by
    rw [← hu, valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V hu0]
    exact hN b V hb u (integral_element_structure.divisor_equiv_iff_valuation_eq.2 hu)
  have finrank_eq_3 : b.1 a ^ q.den * max 1 (b.1 t) ^ q.num.toNat ≤ b.1 (c b) ^ q.den * max 1 (b.1 t) ^ (-q.num).toNat :=
    exponential_polynomial_inequality (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha0)) (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hc b)))
      (le_max_left _ _) _ _ _ (q : ℝ) (by exact_mod_cast hnq) (by have := ha b; linarith)
  have frame_derivative_formula := valuation_order_preserved (K := K) hb (a := a ^ q.den * τ ^ q.num.toNat) (a' := c b ^ q.den * τ ^ (-q.num).toNat)
    (by simp [hc b, g_nonzero_tau]) (by simpa only [map_mul, map_pow, hτ] using finrank_eq_3)
  simp only [map_mul, map_pow, ← hf] at frame_derivative_formula
  have hle : V.valuation (algebraMap Ω K a) ^ q.den * integral_element_structure.weight_function_sieve_bilinear_intersection_axioms (ef K t) V ^ q.num.toNat ≤
      integral_element_structure.weight_function_sieve_bilinear_intersection_axioms (N - q • ef K t) V ^ q.den * integral_element_structure.weight_function_sieve_bilinear_intersection_axioms (ef K t) V ^ q.num.toNat := by
    rw [log_height_upper_bound_height_bounds_and_monotonicity]
    exact frame_derivative_formula.trans (mul_le_mul_left (pow_le_pow_left' hcu _) _)
  rw [← integral_element_structure.value_group_pow_le_iff q.den_nz]
  have hX := pow_ne_zero q.num.toNat (integral_element_structure.divisor_valuation_ne_zero (ef K t) V)
  simpa [mul_assoc, mul_inv_cancel₀ hX] using mul_le_mul_left hle (integral_element_structure.weight_function_sieve_bilinear_intersection_axioms (ef K t) V ^ q.num.toNat)⁻¹

end bilinear_height_inequality

theorem module_conclusion_implies_bilinear_height : implication_h_m_to_bilinear_height := by
  intro k valuation_extension_property_via_adjoin _ L Ω K _ _ _ _ _ t x hL hK B H N c hH hc hs hN
  have := hK.closed
  have hf : 0 ≤ B H (ef K t) := hH _ (bilinear_height_inequality.hyperelliptic_uniform_boundedness_main valuation_extension_property_via_adjoin hL)
  have key : ∀ q : ℚ, (q : ℝ) < (step_mean fun b : ring_hom_data L t => -neg_log (b.1 (c b))) → (q : ℝ) * B H (ef K t) ≤ B H N := by
    intro q hq
    have := hH _ (bilinear_height_inequality.perturbed_divisor_existence k valuation_extension_property_via_adjoin hL N c hc hs hN q hq)
    rwa [map_sub, map_smul, Rat.smul_def, sub_nonneg] at this
  by_contra hlt'
  have hlt := lt_of_not_ge hlt'
  rcases hf.eq_or_lt with h0 | hpos
  · obtain ⟨q, hq⟩ := exists_rat_lt (step_mean fun b : ring_hom_data L t => -neg_log (b.1 (c b)))
    have := key q hq
    rw [← h0] at this hlt
    simp only [mul_zero] at this hlt
    linarith
  · obtain ⟨q, h1, h2⟩ := exists_rat_btwn ((div_lt_iff₀ hpos).2 hlt)
    have := key q h2
    rw [div_lt_iff₀ hpos] at h1
    linarith

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
