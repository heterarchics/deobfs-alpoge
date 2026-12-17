module
public import Proofs.bivariate_poly_density

@[expose] public section

noncomputable section

namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main

open MvPolynomial
open scoped Polynomial

namespace slice_derivative_card_bound

theorem bivariate_poly_val_eq_aeval (f : lie_adjoint_and_bilinear_forms) (z : ℤ × ℤ) :
    ((val f z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
  unfold val ev
  rw [← MvPolynomial.aeval_eq_eval]
  change algebraMap ℚ ℝ _ = _
  rw [← MvPolynomial.aeval_algebraMap_apply]
  congr 1; ext i; fin_cases i <;> simp

def slice (f : lie_adjoint_and_bilinear_forms) (u : ℝ) : ℝ[X] := aeval ![Polynomial.C u, Polynomial.X] f

theorem slice_eval_as_aeval (f : lie_adjoint_and_bilinear_forms) (u t : ℝ) : (slice f u).eval t = aeval ![u, t] f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [slice]
  | add p q hp hq => simp_all [slice]
  | mul_X p i hp => fin_cases i <;> simp_all [slice]

theorem slice_derivative (f : lie_adjoint_and_bilinear_forms) (u : ℝ) :
    Polynomial.derivative (slice f u) = slice (pderiv 1 f) u := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [slice]
  | add p q hp hq => simp_all [slice]
  | mul_X p i hp => fin_cases i <;> simp_all [slice, Polynomial.derivative_mul, pderiv_X] <;> ring

theorem slice_iterated_derivative (f : lie_adjoint_and_bilinear_forms) (u : ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (slice f u) = slice ((pderiv 1)^[k] f) u := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, slice_derivative, ih]

theorem finset_int_card_bound (T : Finset ℤ) (x y : ℝ) (hxy : x ≤ y)
    (h : ∀ n ∈ T, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ y) : (T.card : ℝ) ≤ y - x + 1 := by
  have hsub : T ⊆ Finset.Icc ⌈x⌉ ⌊y⌋ := by
    intro n hn
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.2 (h n hn).1, Int.le_floor.2 (h n hn).2⟩
  have h1 : (T.card : ℤ) ≤ max (⌊y⌋ + 1 - ⌈x⌉) 0 := by
    rw [← Int.toNat_eq_max, ← Int.card_Icc]
    exact_mod_cast Finset.card_le_card hsub
  have h2 : ((max (⌊y⌋ + 1 - ⌈x⌉) 0 : ℤ) : ℝ) ≤ y - x + 1 := by
    push_cast
    refine max_le ?_ (by linarith)
    have := Int.floor_le y
    have := Int.le_ceil x
    linarith
  calc (T.card : ℝ) = ((T.card : ℤ) : ℝ) := by norm_cast
    _ ≤ _ := by exact_mod_cast h1
    _ ≤ _ := h2

theorem finset_int_pair_card_bound (T : Finset (ℤ × ℤ)) (x y M : ℝ) (hxy : x ≤ y)
    (hu : ∀ z ∈ T, x ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ y)
    (hM : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤ M) :
    (T.card : ℝ) ≤ (y - x + 1) * M := by
  classical
  have omega1_relation : 0 ≤ M := le_trans (Nat.cast_nonneg _) (hM 0)
  rw [Finset.card_eq_sum_card_image Prod.fst T]
  push_cast
  have last_component_2 : ∀ u ∈ T.image Prod.fst, ((T.filter fun z => z.1 = u).card : ℝ) ≤ M := by
    intro u _
    rw [← Finset.card_image_of_injOn (f := Prod.snd)]
    · exact hM u
    · intro p hp q hq h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) h
  have h_zero_locus_prop : ((T.image Prod.fst).card : ℝ) ≤ y - x + 1 := by
    refine finset_int_card_bound _ x y hxy ?_
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
    exact hu z hz
  calc ∑ u ∈ T.image Prod.fst, ((T.filter fun z => z.1 = u).card : ℝ)
      ≤ (T.image Prod.fst).card • M := Finset.sum_le_card_nsmul _ _ _ last_component_2
    _ = (T.image Prod.fst).card * M := nsmul_eq_mul _ _
    _ ≤ (y - x + 1) * M := mul_le_mul_of_nonneg_right h_zero_locus_prop omega1_relation

theorem abs_diff_bound_iff_interval {a κ l u v : ℝ} :
    |u - a * v ^ l| ≤ κ * v ^ l ↔ (a - κ) * v ^ l ≤ u ∧ u ≤ (a + κ) * v ^ l := by
  rw [abs_sub_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem power_bound_manipulation (v C K e ε m F G : ℝ) (k : ℕ) (boolean_component_weight : 1 ≤ v) (hK : 0 ≤ K)
    (he : 0 < e) (ideal_restriction_norm_bound : e * v ^ m ≤ G) (bound_monotone_exponent : G ≤ (C * (K * v) ^ ε) ^ k * (2 * v) ^ k * F) :
    v ^ (m - ε * k - k) ≤ C ^ k * K ^ (ε * k) * 2 ^ k / e * F := by
  have cons_le_sum_pairs : 0 < v := by linarith
  have hw : 0 < v ^ (ε * k + k : ℝ) := Real.rpow_pos_of_pos cons_le_sum_pairs _
  have key : (C * (K * v) ^ ε) ^ k * (2 * v) ^ k =
      C ^ k * K ^ (ε * k) * 2 ^ k * v ^ (ε * k + k : ℝ) := by
    rw [Real.mul_rpow hK cons_le_sum_pairs.le, mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast hK,
      ← Real.rpow_mul_natCast cons_le_sum_pairs.le, Real.rpow_add cons_le_sum_pairs, Real.rpow_natCast]
    ring
  have hsplit : v ^ m = v ^ (m - ε * k - k) * v ^ (ε * k + k : ℝ) := by
    rw [← Real.rpow_add cons_le_sum_pairs]
    ring_nf
  have h3 : (e * v ^ (m - ε * k - k)) * v ^ (ε * k + k : ℝ) ≤
      (C ^ k * K ^ (ε * k) * 2 ^ k * F) * v ^ (ε * k + k : ℝ) := by
    have := ideal_restriction_norm_bound.trans (bound_monotone_exponent.trans_eq (by rw [key]))
    rw [hsplit] at this
    linarith
  have h4 := le_of_mul_le_mul_right h3 hw
  rw [div_mul_eq_mul_div, le_div_iff₀ he]
  linarith


theorem card_bound_via_parameters (l μ ρ e algebraic_height_bounds_3 C1 h_b_bound B N card : ℝ) (k : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hμ : l + k * (1 + l) < μ) (hρ : l < ρ) (he : 0 < e) (hCs : 0 ≤ algebraic_height_bounds_3) (spectrum_map_comp : 0 < C1)
    (hKu : 0 ≤ h_b_bound) (hB : 1 ≤ B) (hN : 1 ≤ N) (hBN : B ^ ρ ≤ C1 * N)
    (h1 : card ≤ h_b_bound * B ^ l * (B + 1))
    (h2 : card ≤ h_b_bound * B ^ l * (algebraic_height_bounds_3 * (1 + (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ)))) :
    card ≤ (2 * h_b_bound + h_b_bound * algebraic_height_bounds_3 * (C1 ^ (l / ρ) + e ^ (-(1 / k : ℝ)))) *
      N ^ (1 - min (1 - l / ρ) (1 - (1 + l) / μ)) := by
  have h_ker_finrank_eq : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_delta_bound_3 : 0 < ρ := by linarith
  have hμ0 : 0 < μ := by nlinarith
  have hB0 : 0 < B := by linarith
  have valuation_bound_submodule_2 : 0 < N := by linarith
  set δ := min (1 - l / ρ) (1 - (1 + l) / μ) with hδ
  have hA : N ^ ((1 + l) / μ) ≤ N ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_right (1 - l / ρ) (1 - (1 + l) / μ)])
  have hA' : N ^ (l / ρ) ≤ N ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_left (1 - l / ρ) (1 - (1 + l) / μ)])
  have h_det_nonzero : 0 ≤ N ^ (1 - δ) := Real.rpow_nonneg valuation_bound_submodule_2.le _
  have h_degree_bound_9 : 1 ≤ B ^ l := Real.one_le_rpow hB hl.le
  have h_one_le_c : 0 ≤ C1 ^ (l / ρ) := Real.rpow_nonneg spectrum_map_comp.le _
  have coroot_commutes_with_other_e : 0 ≤ e ^ (-(1 / k : ℝ)) := Real.rpow_nonneg he.le _
  have h_prod_bound : 0 ≤ h_b_bound * algebraic_height_bounds_3 * (C1 ^ (l / ρ) + e ^ (-(1 / k : ℝ))) * N ^ (1 - δ) := by positivity
  by_cases p_j_eq_two_false : B ^ μ ≤ N
  · have e1 : B ^ l * B = (B ^ μ) ^ ((1 + l) / μ) := by
      rw [← Real.rpow_mul hB0.le, mul_div_cancel₀ _ hμ0.ne', Real.rpow_add hB0, Real.rpow_one]
      ring
    have e2 : (B ^ μ) ^ ((1 + l) / μ) ≤ N ^ ((1 + l) / μ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) p_j_eq_two_false (by positivity)
    have eval_rename_sum_inr_eq_aeval_map : B ^ l * (B + 1) ≤ 2 * N ^ (1 - δ) := by nlinarith
    calc card ≤ h_b_bound * B ^ l * (B + 1) := h1
      _ = h_b_bound * (B ^ l * (B + 1)) := by ring
      _ ≤ h_b_bound * (2 * N ^ (1 - δ)) := mul_le_mul_of_nonneg_left eval_rename_sum_inr_eq_aeval_map hKu
      _ ≤ _ := by nlinarith
  · rw [not_le] at p_j_eq_two_false
    have f1 : B ^ l ≤ C1 ^ (l / ρ) * N ^ (1 - δ) := by
      have : B ^ l = (B ^ ρ) ^ (l / ρ) := by
        rw [← Real.rpow_mul hB0.le, mul_div_cancel₀ _ h_delta_bound_3.ne']
      rw [this]
      calc (B ^ ρ) ^ (l / ρ) ≤ (C1 * N) ^ (l / ρ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hBN (by positivity)
        _ = C1 ^ (l / ρ) * N ^ (l / ρ) := Real.mul_rpow spectrum_map_comp.le valuation_bound_submodule_2.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hA' h_one_le_c
    have f2 : B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) ≤ e ^ (-(1 / k : ℝ)) * N ^ (1 - δ) := by
      have transition_matrix_existence : (0 : ℝ) < k := by linarith
      set β : ℝ := l - (μ - k) * (1 / k) with hβ
      have beta_ne_zero : β ≤ 0 := by
        rw [hβ]
        have : (μ - k) * (1 / k) = (μ - k) / k := by ring
        rw [this, sub_nonpos, le_div_iff₀ transition_matrix_existence]
        nlinarith
      have g1 : B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) =
          e ^ (-(1 / k : ℝ)) * (N ^ (1 / k : ℝ) * B ^ β) := by
        rw [Real.div_rpow valuation_bound_submodule_2.le (by positivity), Real.mul_rpow he.le (by positivity),
          ← Real.rpow_mul hB0.le, Real.rpow_neg he.le, hβ, Real.rpow_sub hB0]
        field_simp
      have h_param_bound_3 : N ^ (1 / μ) ≤ B := by
        calc N ^ (1 / μ) ≤ (B ^ μ) ^ (1 / μ) :=
              Real.rpow_le_rpow valuation_bound_submodule_2.le p_j_eq_two_false.le (by positivity)
          _ = B := by rw [← Real.rpow_mul hB0.le, mul_one_div_cancel hμ0.ne', Real.rpow_one]
      have g2 : B ^ β ≤ (N ^ (1 / μ)) ^ β :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos valuation_bound_submodule_2 _) h_param_bound_3 beta_ne_zero
      have eta2_over_eta3_cubed : N ^ (1 / k : ℝ) * (N ^ (1 / μ)) ^ β = N ^ ((1 + l) / μ) := by
        rw [← Real.rpow_mul valuation_bound_submodule_2.le, ← Real.rpow_add valuation_bound_submodule_2, hβ]
        congr 1
        field_simp
        ring
      rw [g1]
      refine mul_le_mul_of_nonneg_left ?_ coroot_commutes_with_other_e
      calc N ^ (1 / k : ℝ) * B ^ β ≤ N ^ (1 / k : ℝ) * (N ^ (1 / μ)) ^ β :=
            mul_le_mul_of_nonneg_left g2 (Real.rpow_nonneg valuation_bound_submodule_2.le _)
        _ = _ := eta2_over_eta3_cubed
        _ ≤ _ := hA
    have hX : 0 ≤ (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) := Real.rpow_nonneg (by positivity) _
    calc card ≤ h_b_bound * B ^ l * (algebraic_height_bounds_3 * (1 + (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ))) := h2
      _ = h_b_bound * algebraic_height_bounds_3 * (B ^ l + B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ)) := by ring
      _ ≤ h_b_bound * algebraic_height_bounds_3 * (C1 ^ (l / ρ) * N ^ (1 - δ) + e ^ (-(1 / k : ℝ)) * N ^ (1 - δ)) := by
        gcongr
      _ ≤ _ := by nlinarith


theorem admissible_D_bound (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (a κ c e C ε : ℝ) (k : ℕ)
    (l_ne_one : (lam : ℝ) ≤ 1) (hκ : 0 < κ) (h_param_6 : κ < a) (hc : 1 ≤ c) (he : 0 < e) (hC : 1 ≤ C)
    (hε : 0 < ε)
    (ideal_restriction_norm_bound : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k * lam) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)|)
    (z : ℤ × ℤ) (hz : ((z.1 : ℚ), (z.2 : ℚ)) ∈ approximate_power_region lam a κ c)
    (bound_monotone_exponent : |(val ((pderiv 0)^[k] f) z : ℝ)| ≤
      (C * S_bound z ^ ε) ^ k * (1 + |(z.2 : ℝ)|) ^ k * |(val f z : ℝ)|) :
    (z.2 : ℝ) ^ ((μ : ℝ) - k * lam - ε * k - k) ≤
      C ^ k * (2 + a + κ) ^ (ε * k) * 2 ^ k / e * |(val f z : ℝ)| := by
  simp only [approximate_power_region, Set.mem_ofPred_eq, Rat.cast_intCast] at hz
  obtain ⟨coordinate_satisfies_H, hz2⟩ := hz
  have boolean_component_weight : 1 ≤ (z.2 : ℝ) := by linarith
  have cons_le_sum_pairs : 0 < (z.2 : ℝ) := by linarith
  have v_eval_ratio_eq : (z.2 : ℝ) ^ (lam : ℝ) ≤ z.2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le boolean_component_weight l_ne_one
  have h_valuation_ne_zero : 0 < (z.2 : ℝ) ^ (lam : ℝ) := Real.rpow_pos_of_pos cons_le_sum_pairs _
  obtain ⟨hu1, hu2⟩ := abs_diff_bound_iff_interval.1 coordinate_satisfies_H
  have hu0 : 0 < (z.1 : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) h_valuation_ne_zero) hu1
  have h_bounded_dependence_13 : 0 ≤ S_bound z := by unfold S_bound; positivity
  have log_height_upper_bound_height_bounds_and_monotonicity : S_bound z ≤ (2 + a + κ) * z.2 := by
    unfold S_bound
    rw [abs_of_pos hu0, abs_of_pos cons_le_sum_pairs]
    nlinarith
  refine power_bound_manipulation (z.2 : ℝ) C (2 + a + κ) e ε _ _ _ k boolean_component_weight (by linarith) he
    (ideal_restriction_norm_bound _ _ coordinate_satisfies_H hz2) ?_
  rw [← bivariate_poly_val_eq_aeval]
  refine bound_monotone_exponent.trans ?_
  have valuation_compat_3 : 0 ≤ C := by linarith
  have h2 : 1 + |(z.2 : ℝ)| ≤ 2 * z.2 := by rw [abs_of_pos cons_le_sum_pairs]; linarith
  have h3 : S_bound z ^ ε ≤ ((2 + a + κ) * z.2) ^ ε := Real.rpow_le_rpow h_bounded_dependence_13 log_height_upper_bound_height_bounds_and_monotonicity hε.le
  have h4 : 0 ≤ ((2 + a + κ) * (z.2 : ℝ)) ^ ε := Real.rpow_nonneg (by nlinarith) _
  have h5 : 0 ≤ (C * ((2 + a + κ) * (z.2 : ℝ)) ^ ε) ^ k := pow_nonneg (mul_nonneg valuation_compat_3 h4) k
  gcongr


theorem card_bound_via_derivative_lower_bound (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (a κ c e algebraic_height_bounds_3 B N : ℝ) (k : ℕ) (u : ℤ)
    (hl : 0 < (lam : ℝ)) (hκ : 0 < κ) (h_param_6 : κ < a) (he : 0 < e) (hB : 1 ≤ B) (hN : 0 ≤ N)
    (mem_support_sum : (k : ℝ) < μ)
    (ideal_restriction_norm_bound : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k) ≤ |aeval ![u, v] ((pderiv 1)^[k] f)|)
    (hCs : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
        (T.card : ℝ) ≤ algebraic_height_bounds_3 * (1 + (N / L) ^ (1 / k : ℝ)))
    (V : Finset ℤ)
    (hV : ∀ v ∈ V, |(u : ℝ) - a * (v : ℝ) ^ (lam : ℝ)| ≤ κ * (v : ℝ) ^ (lam : ℝ) ∧ c < v ∧
      B ≤ v ∧ |aeval ![(u : ℝ), (v : ℝ)] f| ≤ N) :
    (V.card : ℝ) ≤ algebraic_height_bounds_3 * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ)) := by
  have hL : 0 < e * B ^ ((μ : ℝ) - k) := mul_pos he (Real.rpow_pos_of_pos (by linarith) _)
  rcases V.eq_empty_or_nonempty with rfl | kernel_nonzero
  · have := hCs 0 1 0 (e * B ^ ((μ : ℝ) - k)) N ∅ hL hN
      (by intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1, ht.2]) (by simp)
    simpa using this
  · refine hCs (slice f u) (V.min' kernel_nonzero) (V.max' kernel_nonzero) _ N V hL hN ?_ ?_
    · intro t ht
      rw [slice_iterated_derivative, slice_eval_as_aeval]
      obtain ⟨h1, h2⟩ := ht
      obtain ⟨base_expansion_le, min_poly_eval_zero, h_min_mem, -⟩ := hV _ (V.min'_mem kernel_nonzero)
      obtain ⟨defect_bound_2, -, -, -⟩ := hV _ (V.max'_mem kernel_nonzero)
      have h_teichmuller_zero : B ≤ t := le_trans h_min_mem h1
      have height_of_finite_family_nonneg : 0 < t := by linarith
      have hm0 : (0 : ℝ) ≤ (V.min' kernel_nonzero : ℝ) := by linarith
      have h_u_approx_bound : |(u : ℝ) - a * t ^ (lam : ℝ)| ≤ κ * t ^ (lam : ℝ) := by
        rw [abs_diff_bound_iff_interval] at base_expansion_le defect_bound_2 ⊢
        have m1 : ((V.min' kernel_nonzero : ℤ) : ℝ) ^ (lam : ℝ) ≤ t ^ (lam : ℝ) :=
          Real.rpow_le_rpow hm0 h1 hl.le
        have double_poly_map : t ^ (lam : ℝ) ≤ ((V.max' kernel_nonzero : ℤ) : ℝ) ^ (lam : ℝ) :=
          Real.rpow_le_rpow height_of_finite_family_nonneg.le h2 hl.le
        have implication_chain_3 := mul_le_mul_of_nonneg_left m1 (by linarith : (0 : ℝ) ≤ a + κ)
        have galois_division_valuation := mul_le_mul_of_nonneg_left double_poly_map (by linarith : (0 : ℝ) ≤ a - κ)
        constructor <;> linarith [base_expansion_le.2, defect_bound_2.1]
      calc e * B ^ ((μ : ℝ) - k) ≤ e * t ^ ((μ : ℝ) - k) := by
            gcongr
        _ ≤ _ := ideal_restriction_norm_bound _ _ h_u_approx_bound (by linarith)
    · intro n hn
      refine ⟨⟨by exact_mod_cast V.min'_le n hn, by exact_mod_cast V.le_max' n hn⟩, ?_⟩
      rw [slice_eval_as_aeval]
      exact (hV n hn).2.2.2


theorem count_scaled (f : lie_adjoint_and_bilinear_forms) (lam μ : ℚ) (a κ c e algebraic_height_bounds_3 B N : ℝ) (k : ℕ) (hl : 0 < (lam : ℝ))
    (l_ne_one : (lam : ℝ) ≤ 1) (hκ : 0 < κ) (h_param_6 : κ < a) (he : 0 < e) (hB : 1 ≤ B) (hN : 0 ≤ N)
    (mem_support_sum : (k : ℝ) < μ)
    (ideal_restriction_norm_bound : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k) ≤ |aeval ![u, v] ((pderiv 1)^[k] f)|)
    (hCs : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
        (T.card : ℝ) ≤ algebraic_height_bounds_3 * (1 + (N / L) ^ (1 / k : ℝ)))
    (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (lam : ℝ)| ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧
      c < z.2 ∧ B ≤ z.2 ∧ (z.2 : ℝ) ≤ 2 * B ∧ |aeval ![(z.1 : ℝ), (z.2 : ℝ)] f| ≤ N) :
    (T.card : ℝ) ≤ (a + 3 * κ + 1) * B ^ (lam : ℝ) * (B + 1) ∧
      (T.card : ℝ) ≤ (a + 3 * κ + 1) * B ^ (lam : ℝ) *
        (algebraic_height_bounds_3 * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ))) := by
  have hB0 : 0 < B := by linarith
  have h_degree_bound_9 : 1 ≤ B ^ (lam : ℝ) := Real.one_le_rpow hB hl.le
  have h_pow_ne_zero : (2 * B) ^ (lam : ℝ) ≤ 2 * B ^ (lam : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hB0.le]
    have : (2 : ℝ) ^ (lam : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) l_ne_one
    nlinarith [Real.rpow_pos_of_pos hB0 (lam : ℝ)]
  have hxy : (a - κ) * B ^ (lam : ℝ) ≤ (a + κ) * (2 * B ^ (lam : ℝ)) := by nlinarith
  have hu : ∀ z ∈ T, (a - κ) * B ^ (lam : ℝ) ≤ (z.1 : ℝ) ∧
      (z.1 : ℝ) ≤ (a + κ) * (2 * B ^ (lam : ℝ)) := by
    intro z hz
    obtain ⟨h1, -, h3, h4, -⟩ := hT z hz
    obtain ⟨l1, q_times_H1_times_exp_le_H1_pi⟩ := abs_diff_bound_iff_interval.1 h1
    have p1 : B ^ (lam : ℝ) ≤ (z.2 : ℝ) ^ (lam : ℝ) := Real.rpow_le_rpow hB0.le h3 hl.le
    have p2 : (z.2 : ℝ) ^ (lam : ℝ) ≤ (2 * B) ^ (lam : ℝ) :=
      Real.rpow_le_rpow (by linarith) h4 hl.le
    have q_bracket_bound := mul_le_mul_of_nonneg_left p1 (by linarith : (0 : ℝ) ≤ a - κ)
    have pm_identity := mul_le_mul_of_nonneg_left (p2.trans h_pow_ne_zero) (by linarith : (0 : ℝ) ≤ a + κ)
    constructor <;> linarith
  have hlen : (a + κ) * (2 * B ^ (lam : ℝ)) - (a - κ) * B ^ (lam : ℝ) + 1 ≤
      (a + 3 * κ + 1) * B ^ (lam : ℝ) := by nlinarith
  have hM1 : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤ B + 1 := by
    intro u
    have := finset_int_card_bound ((T.filter fun z => z.1 = u).image Prod.snd) B (2 * B)
      (by linarith) (by
        intro n hn
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
        have := hT z (Finset.mem_filter.1 hz).1
        exact ⟨this.2.2.1, this.2.2.2.1⟩)
    linarith
  have hM2 : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤
      algebraic_height_bounds_3 * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ)) := by
    intro u
    refine card_bound_via_derivative_lower_bound f lam μ a κ c e algebraic_height_bounds_3 B N k u hl hκ h_param_6 he hB hN mem_support_sum ideal_restriction_norm_bound hCs _ ?_
    intro v boolean_component_weight
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 boolean_component_weight
    obtain ⟨hypothesis_z, hzu⟩ := Finset.mem_filter.1 hz
    obtain ⟨h1, h2, h3, -, h5⟩ := hT z hypothesis_z
    subst hzu
    exact ⟨h1, h2, h3, h5⟩
  have h_m_ge_one := finset_int_pair_card_bound T _ _ _ hxy hu hM1
  have m_at_least_two := finset_int_pair_card_bound T _ _ _ hxy hu hM2
  constructor
  · exact h_m_ge_one.trans (mul_le_mul_of_nonneg_right hlen (by linarith))
  · exact m_at_least_two.trans (mul_le_mul_of_nonneg_right hlen (le_trans (Nat.cast_nonneg _) (hM2 0)))

end slice_derivative_card_bound

open slice_derivative_card_bound in
theorem main_result_46 : chain_to_lambda_le_one := by
  intro h_module_ext h_d_eq_eval hSub rank_bound_inequality f lam μ a hTop is_homogeneous_2 sigmoid_lt_one_x ha hk hμ
  obtain ⟨κ, c, e, hκ, h_param_6, hc, he, hT⟩ := rank_bound_inequality f lam μ a hTop is_homogeneous_2 ha
  set k := summand_weight f lam μ a with k_def
  have transition_matrix_existence : 0 < k := hk
  have hl : (0 : ℝ) < lam := by exact_mod_cast is_homogeneous_2
  have l_ne_one : (lam : ℝ) ≤ 1 := by exact_mod_cast sigmoid_lt_one_x
  have mu_existence : (lam : ℝ) + k * (1 + lam) < μ := by exact_mod_cast hμ
  have h_ker_finrank_eq : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have kappa_lt_a : κ < a := by linarith
  have mem_support_sum : (k : ℝ) < μ := by nlinarith
  set ε : ℝ := (μ - k * (1 + lam) - lam) / (2 * k) with set_eps
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨H, C, hH, hC, h_height_bound_28⟩ := h_module_ext f ε hε
  obtain ⟨algebraic_height_bounds_3, hCs⟩ := hSub k transition_matrix_existence
  have term_jgmsav : 0 ≤ algebraic_height_bounds_3 := by
    have := hCs 0 1 0 1 0 ∅ one_pos le_rfl
      (by intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1, ht.2]) (by simp)
    rw [zero_div, Real.zero_rpow (by positivity), add_zero, mul_one, Finset.card_empty,
      Nat.cast_zero] at this
    exact this
  set ρ : ℝ := (μ : ℝ) - k * lam - ε * k - k with h_rho_def_2
  have hρ : (lam : ℝ) < ρ := by
    have : ε * k = (μ - k * (1 + lam) - lam) / 2 := by
      rw [set_eps]
      field_simp
    rw [h_rho_def_2, this]
    linarith
  have h_delta_bound_3 : 0 < ρ := by linarith
  set C1 : ℝ := C ^ k * (2 + a + κ) ^ (ε * k) * 2 ^ k / e with h_c1_def
  have spectrum_map_comp : 0 < C1 := by
    have : 0 < 2 + a + κ := by linarith
    positivity
  have h_log_height_sum : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ approximate_power_region lam a κ c → val H z ≠ 0 →
      (z.2 : ℝ) ^ ρ ≤ C1 * |(val f z : ℝ)| := by
    intro z hz h_coeff_degree_2
    have bound_monotone_exponent := h_height_bound_28 z h_coeff_degree_2 k 0
    simp only [Function.iterate_zero_apply, add_zero, pow_zero, mul_one] at bound_monotone_exponent
    exact admissible_D_bound f lam μ a κ c e C ε k l_ne_one hκ kappa_lt_a hc he hC hε
      (fun u v h1 h2 => (hT u v h1 h2).1) z hz bound_monotone_exponent
  set δ : ℝ := min (1 - lam / ρ) (1 - (1 + lam) / μ) with h_det_eq_7
  have hδ : 0 < δ := lt_min (by rw [sub_pos, div_lt_one h_delta_bound_3]; exact hρ)
    (by rw [sub_pos, div_lt_one (by linarith)]; nlinarith)
  set h_b_bound : ℝ := a + 3 * κ + 1 with hKu
  set K2 : ℝ := 2 * h_b_bound + h_b_bound * algebraic_height_bounds_3 * (C1 ^ ((lam : ℝ) / ρ) + e ^ (-(1 / k : ℝ))) with hK2
  refine ⟨κ, c, hκ, by linarith, ?_⟩
  refine h_d_eq_eval f H (approximate_power_region lam a κ c) δ (max K2 (C1 ^ (1 / ρ))) (1 / ρ) hH hδ ?_ ?_ ?_
  · intro z hz
    simp only [approximate_power_region, Set.mem_ofPred_eq] at hz
    have : (1 : ℝ) < z.2 := by linarith [hz.2]
    exact_mod_cast this.le
  · intro z hz h_coeff_degree_2
    have h1 := h_log_height_sum z hz h_coeff_degree_2
    simp only [approximate_power_region, Set.mem_ofPred_eq, Rat.cast_intCast] at hz
    have cons_le_sum_pairs : 0 < (z.2 : ℝ) := by linarith [hz.2]
    have hF : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
    calc (z.2 : ℝ) = ((z.2 : ℝ) ^ ρ) ^ (1 / ρ) := by
          rw [← Real.rpow_mul cons_le_sum_pairs.le, mul_one_div_cancel h_delta_bound_3.ne', Real.rpow_one]
      _ ≤ (C1 * (1 + |(val f z : ℝ)|)) ^ (1 / ρ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg cons_le_sum_pairs.le _) (h1.trans (by nlinarith)) (by positivity)
      _ = C1 ^ (1 / ρ) * (1 + |(val f z : ℝ)|) ^ (1 / ρ) := Real.mul_rpow spectrum_map_comp.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
  · intro N B hN hB T hTm
    have fiber_count_indexed := count_scaled f lam μ a κ c e algebraic_height_bounds_3 B N k hl l_ne_one hκ kappa_lt_a he hB (by linarith) mem_support_sum
      (fun u v h1 h2 => (hT u v h1 h2).2) hCs T (by
        intro z hz
        obtain ⟨h_witness_2, -, h_kappa_in_set, h_fourth_component, h_last_cond_2⟩ := hTm z hz
        simp only [approximate_power_region, Set.mem_ofPred_eq, Rat.cast_intCast] at h_witness_2
        rw [bivariate_poly_val_eq_aeval] at h_kappa_in_set
        exact ⟨h_witness_2.1, h_witness_2.2, h_fourth_component, h_last_cond_2, h_kappa_in_set⟩)
    have h_det_nonzero : 0 ≤ N ^ (1 - δ) := Real.rpow_nonneg (by linarith) _
    rcases T.eq_empty_or_nonempty with h_one_le_t_pow | ⟨z, hz⟩
    · rw [h_one_le_t_pow, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (le_max_of_le_right (Real.rpow_nonneg spectrum_map_comp.le _)) h_det_nonzero
    · obtain ⟨h_witness_2, h_mem_8, h_kappa_in_set, h_indexed_eq, -⟩ := hTm z hz
      have hBN : B ^ ρ ≤ C1 * N := by
        calc B ^ ρ ≤ (z.2 : ℝ) ^ ρ := Real.rpow_le_rpow (by linarith) h_indexed_eq h_delta_bound_3.le
          _ ≤ C1 * |(val f z : ℝ)| := h_log_height_sum z h_witness_2 h_mem_8
          _ ≤ C1 * N := mul_le_mul_of_nonneg_left h_kappa_in_set spectrum_map_comp.le
      have := card_bound_via_parameters lam μ ρ e algebraic_height_bounds_3 C1 h_b_bound B N T.card k transition_matrix_existence hl mu_existence hρ he term_jgmsav spectrum_map_comp
        (by linarith) hB hN hBN fiber_count_indexed.1 fiber_count_indexed.2
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_det_nonzero)

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
