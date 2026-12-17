module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial
open scoped Polynomial

namespace weight_grading_and_partial_derivatives

theorem weight_grading_as_sum (g : lie_adjoint_and_bilinear_forms) (lam ν : ℚ) (s : Finset (Fin 2 →₀ ℕ)) (hs : g.support ⊆ s) :
    of_option g lam ν = ∑ m ∈ s, if wt lam m = ν then Polynomial.monomial (m 0) (g.coeff m) else 0 := by
  unfold of_option
  rw [Finset.sum_filter]
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]
  simp

theorem weight_grading_additive (g h : lie_adjoint_and_bilinear_forms) (lam ν : ℚ) : of_option (g + h) lam ν = of_option g lam ν + of_option h lam ν := by
  classical
  rw [weight_grading_as_sum (g + h) lam ν _ support_add, weight_grading_as_sum g lam ν _ Finset.subset_union_left,
    weight_grading_as_sum h lam ν _ Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

theorem weight_grading_monomial (n : Fin 2 →₀ ℕ) (c lam ν : ℚ) :
    of_option (monomial n c) lam ν = if wt lam n = ν then Polynomial.monomial (n 0) c else 0 := by
  rw [weight_grading_as_sum _ lam ν {n} support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

theorem weight_grading_nonzero (f : lie_adjoint_and_bilinear_forms) (lam ν : ℚ) (h : ∃ m ∈ f.support, wt lam m = ν) :
    of_option f lam ν ≠ 0 := by
  intro hE
  obtain ⟨m, hm, hw⟩ := h
  have hc := congrArg (fun p => Polynomial.coeff p (m 0)) hE
  simp only [Polynomial.coeff_zero] at hc
  rw [weight_grading_as_sum f lam ν f.support subset_rfl, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single m] at hc
  · simp only [hw, ↓reduceIte, Polynomial.coeff_monomial_same] at hc
    exact (mem_support_iff.mp hm) hc
  · intro m' _ kernel_nonzero
    split_ifs with hw'
    · rw [Polynomial.coeff_monomial, ite_eq_right_iff]
      intro h0
      exfalso
      apply kernel_nonzero
      have h1 : (m' 1 : ℚ) = m 1 := by
        unfold wt at hw hw'
        rw [h0] at hw'
        linarith
      ext i
      fin_cases i
      · exact h0
      · exact_mod_cast h1
    · simp
  · intro h
    exact absurd hm h

theorem pderiv_support_characterization (i : Fin 2) (g : lie_adjoint_and_bilinear_forms) (m : Fin 2 →₀ ℕ) (h : m ∈ (pderiv i g).support) :
    ∃ n ∈ g.support, 1 ≤ n i ∧ m = n - Finsupp.single i 1 := by
  classical
  rw [g.as_sum, map_sum] at h
  obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp (support_sum h)
  rw [pderiv_monomial, support_monomial] at hmn
  split_ifs at hmn with h0
  · simp at hmn
  · refine ⟨n, hn, ?_, Finset.mem_singleton.mp hmn⟩
    have k_nonneg := mul_ne_zero_iff.mp h0
    exact Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast k_nonneg.2)

theorem weight_decrement_var0 (lam : ℚ) (n : Fin 2 →₀ ℕ) (h : 1 ≤ n 0) :
    wt lam (n - Finsupp.single 0 1) = wt lam n - lam := by
  simp [wt, Nat.cast_sub h]
  ring

theorem weight_decrement_var1 (lam : ℚ) (n : Fin 2 →₀ ℕ) (h : 1 ≤ n 1) :
    wt lam (n - Finsupp.single 1 1) = wt lam n - 1 := by
  simp [wt, Nat.cast_sub h]
  ring

theorem weight_grading_commutes_with_derivative (g : lie_adjoint_and_bilinear_forms) (lam ν : ℚ) :
    of_option (pderiv 0 g) lam (ν - lam) = Polynomial.derivative (of_option g lam ν) := by
  induction g using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [pderiv_monomial, weight_grading_monomial, weight_grading_monomial]
    rcases Nat.eq_zero_or_pos (n 0) with h0 | h0
    · split_ifs <;> simp [h0]
    · rw [weight_decrement_var0 lam n h0]
      by_cases hw : wt lam n = ν
      · simp [hw, Polynomial.derivative_monomial]
      · have hw' : wt lam n - lam ≠ ν - lam := fun h => hw (by linarith)
        simp [hw, hw']
  | add p q hp hq => rw [map_add, weight_grading_additive, weight_grading_additive, hp, hq, map_add]

theorem x_mul_derivative_monomial (j : ℕ) (b : ℚ) :
    Polynomial.X * Polynomial.derivative (Polynomial.monomial j b) =
      Polynomial.monomial j (b * j) := by
  cases j with
  | zero => simp
  | succ j => rw [Polynomial.derivative_monomial, Nat.add_sub_cancel, Polynomial.X_mul_monomial]

theorem pderiv1_monomial (n : Fin 2 →₀ ℕ) (c lam ν : ℚ) :
    of_option (pderiv 1 (monomial n c)) lam (ν - 1) =
      if wt lam n = ν then Polynomial.monomial (n 0) (c * n 1) else 0 := by
  rw [pderiv_monomial, weight_grading_monomial]
  rcases Nat.eq_zero_or_pos (n 1) with h1 | h1
  · split_ifs <;> simp [h1]
  · rw [weight_decrement_var1 lam n h1]
    by_cases hw : wt lam n = ν
    · simp [hw]
    · have hw' : wt lam n - 1 ≠ ν - 1 := fun h => hw (by linarith)
      simp [hw, hw']

theorem pderiv1_Leibniz_rule (g : lie_adjoint_and_bilinear_forms) (lam ν : ℚ) :
    of_option (pderiv 1 g) lam (ν - 1) = Polynomial.C ν * of_option g lam ν -
      Polynomial.C lam * (Polynomial.X * Polynomial.derivative (of_option g lam ν)) := by
  induction g using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [pderiv1_monomial, weight_grading_monomial]
    split_ifs with hw
    · rw [x_mul_derivative_monomial, Polynomial.C_mul_monomial, Polynomial.C_mul_monomial,
        ← map_sub]
      congr 1
      unfold wt at hw
      linear_combination c * hw
    · simp
  | add p q hp hq =>
    rw [map_add, weight_grading_additive, weight_grading_additive, hp, hq, Polynomial.derivative_add]
    ring

theorem succ_construction (a α : ℝ) (β G : ℝ[X]) (r : ℕ) (hβ : β.eval a ≠ 0) (hG : G.eval a ≠ 0) :
    ∃ G' : ℝ[X], Polynomial.C α * ((Polynomial.X - Polynomial.C a) ^ (r + 1) * G) +
        β * Polynomial.derivative ((Polynomial.X - Polynomial.C a) ^ (r + 1) * G) =
        (Polynomial.X - Polynomial.C a) ^ r * G' ∧ G'.eval a ≠ 0 := by
  refine ⟨Polynomial.C α * (Polynomial.X - Polynomial.C a) * G +
    β * (Polynomial.C (((r + 1 : ℕ) : ℝ)) * G +
      (Polynomial.X - Polynomial.C a) * Polynomial.derivative G),
    ?_, ?_⟩
  · rw [Polynomial.derivative_mul, Polynomial.derivative_X_sub_C_pow, Nat.add_sub_cancel]
    ring
  · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, mul_zero, zero_add, add_zero]
    exact mul_ne_zero hβ (mul_ne_zero (by positivity) hG)

theorem pderiv0_weight_bound (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (h : ∀ m ∈ f.support, wt lam m ≤ μ) (i : ℕ) :
    ∀ m ∈ ((pderiv 0)^[i] f).support, wt lam m ≤ μ - i * lam := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    intro m hm
    rw [Function.iterate_succ_apply'] at hm
    obtain ⟨n, hn, h1, rfl⟩ := pderiv_support_characterization 0 _ m hm
    rw [weight_decrement_var0 lam n h1]
    have := ih n hn
    push_cast
    linarith

theorem pderiv1_weight_bound (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (h : ∀ m ∈ f.support, wt lam m ≤ μ) (i : ℕ) :
    ∀ m ∈ ((pderiv 1)^[i] f).support, wt lam m ≤ μ - i := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    intro m hm
    rw [Function.iterate_succ_apply'] at hm
    obtain ⟨n, hn, h1, rfl⟩ := pderiv_support_characterization 1 _ m hm
    rw [weight_decrement_var1 lam n h1]
    have := ih n hn
    push_cast
    linarith

theorem pderiv0_factor_preservation (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (a : ℝ) (k : ℕ) (G : ℝ[X])
    (hE : (of_option f lam μ).map (algebraMap ℚ ℝ) = (Polynomial.X - Polynomial.C a) ^ k * G)
    (hG : G.eval a ≠ 0) (i : ℕ) (hi : i ≤ k) :
    ∃ G' : ℝ[X], (of_option ((pderiv 0)^[i] f) lam (μ - i * lam)).map (algebraMap ℚ ℝ) =
      (Polynomial.X - Polynomial.C a) ^ (k - i) * G' ∧ G'.eval a ≠ 0 := by
  induction i with
  | zero => exact ⟨G, by simpa using hE, hG⟩
  | succ i ih =>
    obtain ⟨G', h1, h2⟩ := ih (by omega)
    have hki : k - i = (k - (i + 1)) + 1 := by omega
    obtain ⟨G'', h3, h4⟩ := succ_construction a 0 1 G' (k - (i + 1)) (by simp) h2
    refine ⟨G'', ?_, h4⟩
    rw [Function.iterate_succ_apply', show μ - ((i + 1 : ℕ) : ℚ) * lam = (μ - i * lam) - lam by
      push_cast; ring, weight_grading_commutes_with_derivative, ← Polynomial.derivative_map, h1, hki, ← h3]
    simp

theorem pderiv1_factor_preservation (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (a : ℝ) (is_homogeneous_2 : 0 < lam) (ha : 0 < a) (k : ℕ) (G : ℝ[X])
    (hE : (of_option f lam μ).map (algebraMap ℚ ℝ) = (Polynomial.X - Polynomial.C a) ^ k * G)
    (hG : G.eval a ≠ 0) (i : ℕ) (hi : i ≤ k) :
    ∃ G' : ℝ[X], (of_option ((pderiv 1)^[i] f) lam (μ - i)).map (algebraMap ℚ ℝ) =
      (Polynomial.X - Polynomial.C a) ^ (k - i) * G' ∧ G'.eval a ≠ 0 := by
  induction i with
  | zero => exact ⟨G, by simpa using hE, hG⟩
  | succ i ih =>
    obtain ⟨G', h1, h2⟩ := ih (by omega)
    have hki : k - i = (k - (i + 1)) + 1 := by omega
    have hβ : (-(Polynomial.C (algebraMap ℚ ℝ lam) * Polynomial.X)).eval a ≠ 0 := by
      have : (algebraMap ℚ ℝ lam) ≠ 0 := by simpa using is_homogeneous_2.ne'
      simpa using mul_ne_zero this ha.ne'
    obtain ⟨G'', h3, h4⟩ := succ_construction a (algebraMap ℚ ℝ (μ - i)) _ G' (k - (i + 1)) hβ h2
    refine ⟨G'', ?_, h4⟩
    rw [Function.iterate_succ_apply', show μ - ((i + 1 : ℕ) : ℚ) = (μ - i) - 1 by push_cast; ring,
      pderiv1_Leibniz_rule, ← h3, ← hki, ← h1]
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.derivative_map]
    ring

theorem lower_bound_aeval (E_le_A : approximation_statement_hilbert_irreducibility_main) (g : lie_adjoint_and_bilinear_forms) (lam ν : ℚ) (a : ℝ) (ha : 0 < a)
    (hw : ∀ m ∈ g.support, wt lam m ≤ ν)
    (hP : ((of_option g lam ν).map (algebraMap ℚ ℝ)).eval a ≠ 0) :
    ∃ κ c e : ℝ, 0 < κ ∧ κ < a / 2 ∧ 1 ≤ c ∧ 0 < e ∧ ∀ u v : ℝ,
      |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
        e * v ^ (ν : ℝ) ≤ |aeval ![u, v] g| := by
  set P := (of_option g lam ν).map (algebraMap ℚ ℝ)
  have hPa : 0 < |P.eval a| := abs_pos.mpr hP
  obtain ⟨δ, hδ, h_p_bound⟩ := Metric.continuous_iff.mp P.continuous a (|P.eval a| / 2) (by linarith)
  set κ := min (δ / 2) (a / 4)
  have h_nonneg_expression : 0 < κ := lt_min (by linarith) (by linarith)
  have scaling_factor_prop : κ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h_param_6 : κ < a / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  obtain ⟨c, hc1, hc⟩ := E_le_A g lam ν (a + κ) (|P.eval a| / 4) hw (by linarith)
  refine ⟨κ, c, |P.eval a| / 4, h_nonneg_expression, h_param_6, hc1, by linarith, fun u v huv boolean_component_weight => ?_⟩
  have cons_le_sum_pairs : 0 < v := by linarith
  have hs : 0 < v ^ (lam : ℝ) := Real.rpow_pos_of_pos cons_le_sum_pairs _
  have hV : 0 < v ^ (ν : ℝ) := Real.rpow_pos_of_pos cons_le_sum_pairs _
  have hu : |u| ≤ (a + κ) * v ^ (lam : ℝ) := by
    have := abs_sub_abs_le_abs_sub u (a * v ^ (lam : ℝ))
    rw [abs_of_pos (mul_pos ha hs)] at this
    nlinarith
  have key := hc u v hu boolean_component_weight
  have hwa : dist (u / v ^ (lam : ℝ)) a < δ := by
    rw [Real.dist_eq]
    have : u / v ^ (lam : ℝ) - a = (u - a * v ^ (lam : ℝ)) / v ^ (lam : ℝ) := by
      field_simp
    rw [this, abs_div, abs_of_pos hs, div_lt_iff₀ hs]
    nlinarith
  have sup_tangent_det_pos := h_p_bound _ hwa
  rw [Real.dist_eq] at sup_tangent_det_pos
  have h_eval_bound : |P.eval a| / 2 ≤ |P.eval (u / v ^ (lam : ℝ))| := by
    have := abs_sub_abs_le_abs_sub (P.eval a) (P.eval (u / v ^ (lam : ℝ)))
    rw [abs_sub_comm] at sup_tangent_det_pos
    linarith
  have h_aeval_zero_2 : Polynomial.aeval (u / v ^ (lam : ℝ)) (of_option g lam ν) = P.eval (u / v ^ (lam : ℝ)) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [h_aeval_zero_2] at key
  have h1 := abs_sub_abs_le_abs_sub (v ^ (ν : ℝ) * P.eval (u / v ^ (lam : ℝ))) (aeval ![u, v] g)
  have h2 : |v ^ (ν : ℝ) * P.eval (u / v ^ (lam : ℝ)) - aeval ![u, v] g| =
      |aeval ![u, v] g - v ^ (ν : ℝ) * P.eval (u / v ^ (lam : ℝ))| := abs_sub_comm _ _
  rw [abs_mul, abs_of_pos hV] at h1
  nlinarith [mul_le_mul_of_nonneg_left h_eval_bound hV.le]

end weight_grading_and_partial_derivatives

open weight_grading_and_partial_derivatives in
theorem approximation_implies_derivative_lower_bound : main_implication_2_hilbert_irreducibility_main := by
  intro E_le_A f lam μ a hTop is_homogeneous_2 ha
  set k := summand_weight f lam μ a
  have hE : (of_option f lam μ).map (algebraMap ℚ ℝ) ≠ 0 :=
    Polynomial.map_ne_zero (weight_grading_nonzero f lam μ hTop.2)
  obtain ⟨G, hG, product_rule_arg⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hE a
  have w_analytic_at : G.eval a ≠ 0 := fun h => product_rule_arg (Polynomial.dvd_iff_isRoot.mpr h)
  obtain ⟨quaternion_complex_linear_matrix, h_min_spec, h_derivative_vanishing⟩ := pderiv0_factor_preservation f lam μ a k G hG w_analytic_at k le_rfl
  obtain ⟨wronskian_valuation_bounds, wronskian_valuation_bounds_2, h_intro⟩ := pderiv1_factor_preservation f lam μ a is_homogeneous_2 ha k G hG w_analytic_at k le_rfl
  rw [Nat.sub_self, pow_zero, one_mul] at h_min_spec wronskian_valuation_bounds_2
  obtain ⟨kappa_witness, c0, e0, h_nonneg_expression, h_witness_45, hc0, he0, h0⟩ :=
    lower_bound_aeval E_le_A _ lam _ a ha (pderiv0_weight_bound f lam μ hTop.1 k) (by rw [h_min_spec]; exact h_derivative_vanishing)
  obtain ⟨h_kappa_witness, c1, e1, h_kappa_ge_one, -, -, he1, h1⟩ :=
    lower_bound_aeval E_le_A _ lam _ a ha (pderiv1_weight_bound f lam μ hTop.1 k) (by rw [wronskian_valuation_bounds_2]; exact h_intro)
  refine ⟨min kappa_witness h_kappa_witness, max c0 c1, min e0 e1, lt_min h_nonneg_expression h_kappa_ge_one, lt_of_le_of_lt (min_le_left _ _) h_witness_45,
    le_max_of_le_left hc0, lt_min he0 he1, fun u v huv boolean_component_weight => ⟨?_, ?_⟩⟩
  · have cons_le_sum_pairs : 0 < v := by linarith [le_max_left c0 c1]
    have hs := Real.rpow_pos_of_pos cons_le_sum_pairs (lam : ℝ)
    have := h0 u v (huv.trans   (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le))
      (lt_of_le_of_lt (le_max_left _ _) boolean_component_weight)
    have hcast : (((μ - k *     lam : ℚ)) : ℝ) = (μ : ℝ) - k * lam := by push_cast; ring
    rw [hcast] at this
    exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_pos_of_pos cons_le_sum_pairs _).le) this
  · have cons_le_sum_pairs : 0 < v := by linarith [le_max_left c0 c1]
    have hs := Real.rpow_pos_of_pos cons_le_sum_pairs (lam : ℝ)
    have := h1 u v (huv.trans   (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le))
      (lt_of_le_of_lt (le_max_right _ _) boolean_component_weight)
    have hcast : (((μ - k :     ℚ)) : ℝ) = (μ : ℝ) - k := by push_cast; ring
    rw [hcast] at this
    exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_pos_of_pos cons_le_sum_pairs _).le) this

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
