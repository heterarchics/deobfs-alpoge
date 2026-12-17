module
public import Proofs.homogeneous_polynomial_slices
public import Proofs.fractional_root_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
open MvPolynomial

namespace uniform_bound_hasse_derivatives

theorem eval_coe_eq_aeval_uniform_bound_hasse_derivatives (G : lie_adjoint_and_bilinear_forms) (x y : ℚ) :
    ((eval ![x, y] G : ℚ) : ℝ) = aeval ![(x : ℝ), (y : ℝ)] G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

theorem val_coe_eq_aeval (G : lie_adjoint_and_bilinear_forms) (z : ℤ × ℤ) : ((val G z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] G := by
  rw [val, ev, eval_coe_eq_aeval_uniform_bound_hasse_derivatives]
  simp

theorem mean_value_inequality_lower_bound (P : Polynomial ℝ) (x y L : ℝ)
    (hL : ∀ t, min x y ≤ t → t ≤ max x y → L ≤ |P.derivative.eval t|) :
    L * |x - y| ≤ |P.eval x - P.eval y| := by
  wlog hxy : x < y generalizing x y
  · rcases (not_lt.1 hxy).lt_or_eq with h | rfl
    · have := this y x (fun t h1 h2 => hL t (by rwa [min_comm]) (by rwa [max_comm])) h
      rwa [abs_sub_comm y x, abs_sub_comm (P.eval y)] at this
    · simp
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (fun t => P.eval t)
    (fun t => P.derivative.eval t) hxy P.continuous.continuousOn (fun t _ => P.hasDerivAt t)
  have hyx : 0 < y - x := sub_pos.2 hxy
  have hL' := hL c (by rw [min_eq_left hxy.le]; exact hc.1.le)
    (by rw [max_eq_right hxy.le]; exact hc.2.le)
  have hd' : P.eval y - P.eval x = P.derivative.eval c * (y - x) := by
    rw [hd, div_mul_cancel₀ _ hyx.ne']
  rw [abs_sub_comm x y, abs_of_pos hyx, abs_sub_comm, hd', abs_mul, abs_of_pos hyx]
  exact mul_le_mul_of_nonneg_right hL' hyx.le

theorem abs_sub_triangle_inequality (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le x, le_abs_self x, neg_abs_le y, le_abs_self y]


theorem diophantine_approximation_key_estimate (f H : lie_adjoint_and_bilinear_forms) (k : ℕ) (hk : 1 ≤ k) (a b algebraic_closure_zmod_p_probabilistic_independence_bounds_2 kappa_witness c0 e0 integral_valuation_lift : ℝ) (ha : 0 < a)
    (h_nonneg_expression : 0 < kappa_witness) (hc0 : 1 ≤ c0) (he0 : 0 < e0) (h_divisibility : 1 ≤ integral_valuation_lift)
    (log_approx_bound : ∀ v : ℝ, 1 ≤ v → |aeval ![a * v + b, v] ((pderiv 0)^[k - 1] f)| ≤ algebraic_closure_zmod_p_probabilistic_independence_bounds_2 * v ^ k)
    (ideal_restriction_norm_bound : ∀ u v : ℝ, |u - a * v| ≤ kappa_witness * v → c0 < v →
      e0 * v ^ (k + 1) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)|)
    (hch : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (integral_valuation_lift * S_bound z ^ (1 / (4 * (k : ℝ)))) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (z : ℤ × ℤ) (hz : ((z.1 : ℚ), (z.2 : ℚ)) ∈ approximate_power_region 1 a (kappa_witness / 2) (c0 + 2 * |b| / kappa_witness))
    (h_coeff_degree_2 : val H z ≠ 0) :
    1 ≤ (z.2 : ℝ) ∧ |(z.1 : ℝ) - a * z.2| ≤ kappa_witness / 2 * z.2 ∧ S_bound z ≤ (2 + a + kappa_witness) * z.2 ∧
      (z.2 : ℝ) ^ 3 ≤ (integral_valuation_lift ^ k * 2 ^ k) ^ 4 * (2 + a + kappa_witness) / e0 ^ 4 * |(val f z : ℝ)| ^ 4 ∧
      e0 * (z.2 : ℝ) ^ (k + 1) * |(z.1 : ℝ) - a * z.2 - b| ≤
        integral_valuation_lift ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * S_bound z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| +
          |algebraic_closure_zmod_p_probabilistic_independence_bounds_2| * (z.2 : ℝ) ^ k := by
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  have hcb : 0 ≤ 2 * |b| / kappa_witness := by positivity
  simp only [approximate_power_region, Set.mem_ofPred_eq, Rat.cast_intCast, Rat.cast_one, Real.rpow_one] at hz
  obtain ⟨coordinate_satisfies_H, hz2⟩ := hz
  rw [val_coe_eq_aeval]
  obtain ⟨U, hU⟩ : ∃ U : ℝ, (z.1 : ℝ) = U := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : ℝ, (z.2 : ℝ) = V := ⟨_, rfl⟩
  have log_height_upper_bound_height_bounds_and_monotonicity : S_bound z = 1 + |U| + |V| := by rw [S_bound, hU, hV]
  simp only [hU, hV] at coordinate_satisfies_H hz2 ⊢
  have hV1 : 1 ≤ V := by linarith
  have hV0 : 0 < V := by linarith
  have c0_lt_v : c0 < V := by linarith
  have le_valuation_subring : |b| ≤ kappa_witness / 2 * V := by
    have h1 : 2 * |b| / kappa_witness < V := by linarith
    rw [div_lt_iff₀ h_nonneg_expression] at h1
    linarith
  have h_weight_bound_6 : S_bound z ≤ (2 + a + kappa_witness) * V := by
    rw [log_height_upper_bound_height_bounds_and_monotonicity, abs_of_pos hV0]
    have vars_subset_v : 0 < a * V := by positivity
    have h1 : |U| ≤ a * V + kappa_witness / 2 * V := by
      have := abs_le.1 coordinate_satisfies_H
      rw [abs_le]
      constructor <;> nlinarith [this.1, this.2]
    nlinarith
  have h_one_le_sz : 1 ≤ S_bound z := by rw [log_height_upper_bound_height_bounds_and_monotonicity]; linarith [abs_nonneg U, abs_nonneg V]
  have h_bounded_dependence_13 : 0 ≤ S_bound z := by linarith
  have hchain : ∀ i, i ≤ k → |aeval ![U, V] ((pderiv 0)^[i] f)| ≤
      integral_valuation_lift ^ i * (2 * V) ^ i * S_bound z ^ (1 / 4 : ℝ) * |aeval ![U, V] f| := by
    intro i hi
    have h := hch z h_coeff_degree_2 i 0
    simp only [Function.iterate_zero, id, add_zero, pow_zero, mul_one, val_coe_eq_aeval, hU, hV] at h
    refine h.trans ?_
    rw [mul_pow, ← Real.rpow_natCast (S_bound z ^ _), ← Real.rpow_mul h_bounded_dependence_13, abs_of_pos hV0]
    have h1 : S_bound z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) ≤ S_bound z ^ (1 / 4 : ℝ) := by
      refine Real.rpow_le_rpow_of_exponent_le h_one_le_sz ?_
      have : (i : ℝ) ≤ k := by exact_mod_cast hi
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : (1 + V) ^ i ≤ (2 * V) ^ i := pow_le_pow_left₀ (by linarith) (by linarith) i
    have h3 : 0 ≤ S_bound z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) := Real.rpow_nonneg h_bounded_dependence_13 _
    have h4 : 0 ≤ integral_valuation_lift ^ i := by positivity
    calc integral_valuation_lift ^ i * S_bound z ^ (1 / (4 * (k : ℝ)) * (i : ℝ)) * (1 + V) ^ i * |aeval ![U, V] f|
        ≤ integral_valuation_lift ^ i * S_bound z ^ (1 / 4 : ℝ) * (2 * V) ^ i * |aeval ![U, V] f| := by
          gcongr
      _ = _ := by ring
  have h_inductive := ideal_restriction_norm_bound U V (coordinate_satisfies_H.trans (by nlinarith)) c0_lt_v
  refine ⟨hV1, coordinate_satisfies_H, h_weight_bound_6, ?_, ?_⟩
  · have h1 := h_inductive.trans (hchain k le_rfl)
    have h_k_upper : 0 < V ^ k := by positivity
    have h2 : e0 * V ≤ integral_valuation_lift ^ k * 2 ^ k * S_bound z ^ (1 / 4 : ℝ) * |aeval ![U, V] f| := by
      rw [mul_pow, pow_succ] at h1
      refine le_of_mul_le_mul_left ?_ h_k_upper
      linarith
    have pow_four_inv_four : (S_bound z ^ (1 / 4 : ℝ)) ^ 4 = S_bound z := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_bounded_dependence_13]; norm_num
    have h3 : (e0 * V) ^ 4 ≤ (integral_valuation_lift ^ k * 2 ^ k) ^ 4 * S_bound z * |aeval ![U, V] f| ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) h2 4
      rwa [show (integral_valuation_lift ^ k * 2 ^ k * S_bound z ^ (1 / 4 : ℝ) * |aeval ![U, V] f|) ^ 4 =
        (integral_valuation_lift ^ k * 2 ^ k) ^ 4 * (S_bound z ^ (1 / 4 : ℝ)) ^ 4 * |aeval ![U, V] f| ^ 4 by ring,
        pow_four_inv_four] at this
    have h4 : (e0 * V) ^ 4 ≤ (integral_valuation_lift ^ k * 2 ^ k) ^ 4 * ((2 + a + kappa_witness) * V) * |aeval ![U, V] f| ^ 4 :=
      h3.trans (by gcongr)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ hV0
    linarith
  · have hgk : pderiv 0 ((pderiv 0)^[k - 1] f) = (pderiv 0)^[k] f := by
      rw [← Function.iterate_succ_apply' (pderiv 0), Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
    have alg_hom_result := mean_value_inequality_lower_bound (slice_substitution_v V ((pderiv 0)^[k - 1] f)) U (a * V + b) (e0 * V ^ (k + 1))
      (fun t height_eq_one_when_in_ring height_of_pair_u_one => by
        rw [derivative_eq_pderiv, hgk, eval_as_aeval_uniform_bound_hasse_derivatives]
        refine ideal_restriction_norm_bound t V ?_ c0_lt_v
        have l1 : a * V - kappa_witness / 2 * V ≤ t :=
          le_trans (le_min (by linarith [(abs_le.1 coordinate_satisfies_H).1]) (by linarith [(abs_le.1 le_valuation_subring).1])) height_eq_one_when_in_ring
        have q_times_H1_times_exp_le_H1_pi : t ≤ a * V + kappa_witness / 2 * V :=
          le_trans height_of_pair_u_one (max_le (by linarith [(abs_le.1 coordinate_satisfies_H).2]) (by linarith [(abs_le.1 le_valuation_subring).2]))
        rw [abs_le]
        constructor <;> nlinarith)
    rw [eval_as_aeval_uniform_bound_hasse_derivatives, eval_as_aeval_uniform_bound_hasse_derivatives] at alg_hom_result
    have hg1 := hchain (k - 1) (by omega)
    have hg2 := log_approx_bound V hV1
    have h_abs_bound_2 : algebraic_closure_zmod_p_probabilistic_independence_bounds_2 * V ^ k ≤ |algebraic_closure_zmod_p_probabilistic_independence_bounds_2| * V ^ k :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    rw [sub_sub]
    refine alg_hom_result.trans ((abs_sub_triangle_inequality _ _).trans ?_)
    linarith

theorem cubic_quartic_bound_uniform_bound_hasse_derivatives {V F K : ℝ} (hF : 0 ≤ F) (h : V ^ 3 ≤ K * F ^ 4) :
    V ≤ max 1 K * (1 + F) ^ 2 := by
  have hM1 : (1 : ℝ) ≤ max 1 K := le_max_left _ _
  have kt_bound : K ≤ max 1 K := le_max_right _ _
  by_contra hcon
  push Not at hcon
  have h1 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num : (3 : ℕ) ≠ 0)
  have h2 : F ^ 4 ≤ ((1 + F) ^ 2) ^ 3 :=
    calc F ^ 4 ≤ (1 + F) ^ 4 := pow_le_pow_left₀ hF (by linarith) 4
      _ ≤ (1 + F) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = ((1 + F) ^ 2) ^ 3 := by ring
  have h3 : K * F ^ 4 ≤ (max 1 K * (1 + F) ^ 2) ^ 3 := by
    rw [mul_pow]
    exact mul_le_mul (kt_bound.trans (le_self_pow₀ hM1 (by norm_num))) h2 (by positivity) (by positivity)
  linarith

theorem counting_points_height_bound (f H : lie_adjoint_and_bilinear_forms) (k : ℕ) (S : Set (ℚ × ℚ)) (a b algebraic_closure_zmod_p_probabilistic_independence_bounds_2 kappa_witness e0 integral_valuation_lift analytic_stratification_jets algebraic_height_bounds_3 approximable_set_matroid_filtration_valuation K1 K2 valuation_bounds A1 : ℝ)
    (e : ℕ) (h_nonneg_expression : 0 < kappa_witness) (he0 : 0 < e0) (h_divisibility : 1 ≤ integral_valuation_lift) (k1_pos : 0 ≤ K1) (hA1 : 0 < A1)
    (he1 : 1 ≤ e) (e2_intertwining : e ≤ 2) (hk : 1 ≤ k)
    (hK2 : K2 = integral_valuation_lift ^ (k - 1) * 2 ^ (k - 1) / e0) (h_one_le_pow : valuation_bounds = |algebraic_closure_zmod_p_probabilistic_independence_bounds_2| / e0)
    (existence_special_eigenvector : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 →
      1 ≤ (z.2 : ℝ) ∧ |(z.1 : ℝ) - a * z.2| ≤ kappa_witness / 2 * z.2 ∧ S_bound z ≤ A1 * z.2 ∧
      (z.2 : ℝ) ^ 3 ≤ K1 * |(val f z : ℝ)| ^ 4 ∧
      e0 * (z.2 : ℝ) ^ (k + 1) * |(z.1 : ℝ) - a * z.2 - b| ≤
        integral_valuation_lift ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * S_bound z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| +
          |algebraic_closure_zmod_p_probabilistic_independence_bounds_2| * (z.2 : ℝ) ^ k)
    (cramer_rule_det : ∀ (s t w l : ℝ) (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l →
      (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
        (T.card : ℝ) ≤ analytic_stratification_jets * (1 + l * (w + w ^ (1 / e : ℝ))))
    (hCs : ∀ (B N : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N → B ^ 3 ≤ N → 1 ≤ e → e ≤ 2 →
      1 + B * (2 * (kappa_witness / 2) * B + (2 * (kappa_witness / 2) * B) ^ (1 / e : ℝ)) ≤ algebraic_height_bounds_3 * N ^ (3 / 4 : ℝ))
    (h_span_ideal : ∀ (B N R : ℝ) (e : ℕ), 1 ≤ B → 1 ≤ N → N ≤ B ^ 3 → B ^ 3 ≤ K1 * N ^ 4 → 0 ≤ R →
      R ^ 4 = 2 * A1 * B → 1 ≤ e → e ≤ 2 →
      1 + B * ((K2 * R * N / B ^ 2 + valuation_bounds / B) + (K2 * R * N / B ^ 2 + valuation_bounds / B) ^ (1 / e : ℝ)) ≤
        approximable_set_matroid_filtration_valuation * N ^ (3 / 4 : ℝ))
    (N B : ℝ) (hN : 1 ≤ N) (hB : 1 ≤ B) (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧
      B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) :
    (T.card : ℝ) ≤ max (max 1 K1) (max analytic_stratification_jets 0 * max algebraic_height_bounds_3 approximable_set_matroid_filtration_valuation) * N ^ (1 - 1 / 4 : ℝ) := by
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
  have h_n_rpow_nonneg : 0 ≤ N ^ (3 / 4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hB0 : 0 < B := by linarith
  rcases T.eq_empty_or_nonempty with rfl | ⟨z0, norm_nonneg_z⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (le_trans zero_le_one ((le_max_left _ _).trans (le_max_left _ _))) h_n_rpow_nonneg
  have p_adic_instances : B ^ 3 ≤ K1 * N ^ 4 := by
    obtain ⟨hs, hHs, h_rank_function, h_prod_eq_one, -⟩ := hT z0 norm_nonneg_z
    obtain ⟨-, -, -, hV3, -⟩ := existence_special_eigenvector z0 hs hHs
    calc B ^ 3 ≤ (z0.2 : ℝ) ^ 3 := pow_le_pow_left₀ hB0.le h_prod_eq_one 3
      _ ≤ K1 * |(val f z0 : ℝ)| ^ 4 := hV3
      _ ≤ K1 * N ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h_rank_function 4) k1_pos
  have approximation_bound_3 : ∀ s w : ℝ, 0 ≤ w → (∀ z ∈ T, |(z.1 : ℝ) - a * z.2 - s| ≤ w) →
      (T.card : ℝ) ≤ max analytic_stratification_jets 0 * (1 + B * (w + w ^ (1 / e : ℝ))) := by
    intro s w hw hzs
    refine (cramer_rule_det s B w B T hw hB fun z hz => ⟨hzs z hz, ?_⟩).trans ?_
    · obtain ⟨-, -, -, h_prod_eq_one, hV2⟩ := hT z hz
      rw [abs_le]
      constructor <;> linarith
    · exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (add_nonneg zero_le_one (mul_nonneg hB0.le (add_nonneg hw (Real.rpow_nonneg hw _))))
  rcases le_or_gt (B ^ 3) N with aeval_homogeneous_scaling_span_integrality_transcendence | hlg
  · have h := approximation_bound_3 0 (2 * (kappa_witness / 2) * B) (mul_nonneg (by positivity) hB0.le) fun z hz => by
      obtain ⟨hs, hHs, -, -, hV2⟩ := hT z hz
      obtain ⟨-, coordinate_satisfies_H, -⟩ := existence_special_eigenvector z hs hHs
      rw [sub_zero]
      exact coordinate_satisfies_H.trans (by nlinarith)
    calc (T.card : ℝ)
        ≤ max analytic_stratification_jets 0 * (1 + B * (2 * (kappa_witness / 2) * B + (2 * (kappa_witness / 2) * B) ^ (1 / e : ℝ))) := h
      _ ≤ max analytic_stratification_jets 0 * (algebraic_height_bounds_3 * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hCs B N e hB hN aeval_homogeneous_scaling_span_integrality_transcendence he1 e2_intertwining) (le_max_right _ _)
      _ ≤ max analytic_stratification_jets 0 * (max algebraic_height_bounds_3 approximable_set_matroid_filtration_valuation * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) h_n_rpow_nonneg)
          (le_max_right _ _)
      _ ≤ max (max 1 K1) (max analytic_stratification_jets 0 * max algebraic_height_bounds_3 approximable_set_matroid_filtration_valuation) * N ^ (3 / 4 : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) h_n_rpow_nonneg
  · have hAB : 0 ≤ 2 * A1 * B := by positivity
    set R : ℝ := (2 * A1 * B) ^ (1 / 4 : ℝ) with hR
    have r_nonneg : 0 ≤ R := Real.rpow_nonneg hAB _
    have r_ge_four : R ^ 4 = 2 * A1 * B := by
      rw [hR, ← Real.rpow_natCast, ← Real.rpow_mul hAB]; norm_num
    have k2_nonneg : 0 ≤ K2 := by rw [hK2]; positivity
    have h_val_bounds_nonneg : 0 ≤ valuation_bounds := by rw [h_one_le_pow]; positivity
    have hw0 : 0 ≤ K2 * R * N / B ^ 2 + valuation_bounds / B := by
      have : 0 ≤ N := by linarith
      positivity
    have h := approximation_bound_3 b (K2 * R * N / B ^ 2 + valuation_bounds / B) hw0 fun z hz => by
      obtain ⟨hs, hHs, h_rank_function, h_prod_eq_one, hV2⟩ := hT z hz
      obtain ⟨hV1, -, h_weight_bound_6, -, alg_hom_result⟩ := existence_special_eigenvector z hs hHs
      have hV0 : 0 < (z.2 : ℝ) := by linarith
      have h_bounded_dependence_13 : 0 ≤ S_bound z := by rw [S_bound]; positivity
      have h_rho_bound_4 : S_bound z ^ (1 / 4 : ℝ) ≤ R := by
        rw [hR]
        refine Real.rpow_le_rpow h_bounded_dependence_13 (h_weight_bound_6.trans ?_) (by norm_num)
        nlinarith
      have hP : 0 < e0 * (z.2 : ℝ) ^ (k + 1) := by positivity
      refine le_of_mul_le_mul_left (alg_hom_result.trans ?_) hP
      have e1 : e0 * (z.2 : ℝ) ^ (k + 1) * (K2 * R * N / B ^ 2 + valuation_bounds / B) =
          integral_valuation_lift ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * R * N * ((z.2 : ℝ) ^ 2 / B ^ 2) +
            |algebraic_closure_zmod_p_probabilistic_independence_bounds_2| * (z.2 : ℝ) ^ k * ((z.2 : ℝ) / B) := by
        rw [hK2, h_one_le_pow, show (z.2 : ℝ) ^ (k + 1) = (z.2 : ℝ) ^ (k - 1) * (z.2 : ℝ) ^ 2 by
            rw [← pow_add]; congr 1; omega,
          show (z.2 : ℝ) ^ k = (z.2 : ℝ) ^ (k - 1) * (z.2 : ℝ) by
            rw [← pow_succ]; congr 1; omega, mul_pow]
        field_simp
      rw [e1]
      have hA : 0 ≤ integral_valuation_lift ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) := by positivity
      have ratio_sq_bound : 1 ≤ (z.2 : ℝ) ^ 2 / B ^ 2 := by
        rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ hB0.le h_prod_eq_one 2
      have bounded_analytic : 1 ≤ (z.2 : ℝ) / B := by rw [one_le_div hB0]; exact h_prod_eq_one
      have t1 : integral_valuation_lift ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * S_bound z ^ (1 / 4 : ℝ) * |(val f z : ℝ)| ≤
          integral_valuation_lift ^ (k - 1) * (2 * (z.2 : ℝ)) ^ (k - 1) * R * N * ((z.2 : ℝ) ^ 2 / B ^ 2) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left h_rho_bound_4 hA) h_rank_function (abs_nonneg _) (mul_nonneg hA r_nonneg)).trans
          (le_mul_of_one_le_right (mul_nonneg (mul_nonneg hA r_nonneg) (by linarith)) ratio_sq_bound)
      have t2 : |algebraic_closure_zmod_p_probabilistic_independence_bounds_2| * (z.2 : ℝ) ^ k ≤ |algebraic_closure_zmod_p_probabilistic_independence_bounds_2| * (z.2 : ℝ) ^ k * ((z.2 : ℝ) / B) :=
        le_mul_of_one_le_right (by positivity) bounded_analytic
      linarith
    calc (T.card : ℝ) ≤ max analytic_stratification_jets 0 * (1 + B * ((K2 * R * N / B ^ 2 + valuation_bounds / B) +
          (K2 * R * N / B ^ 2 + valuation_bounds / B) ^ (1 / e : ℝ))) := h
      _ ≤ max analytic_stratification_jets 0 * (approximable_set_matroid_filtration_valuation * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (h_span_ideal B N R e hB hN hlg.le p_adic_instances r_nonneg r_ge_four he1 e2_intertwining) (le_max_right _ _)
      _ ≤ max analytic_stratification_jets 0 * (max algebraic_height_bounds_3 approximable_set_matroid_filtration_valuation * N ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right _ _) h_n_rpow_nonneg)
          (le_max_right _ _)
      _ ≤ max (max 1 K1) (max analytic_stratification_jets 0 * max algebraic_height_bounds_3 approximable_set_matroid_filtration_valuation) * N ^ (3 / 4 : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) h_n_rpow_nonneg

end uniform_bound_hasse_derivatives

open uniform_bound_hasse_derivatives in
theorem main_theorem_implication_holds_hilbert_irreducibility_main : main_theorem_implication_hilbert_irreducibility_main := by
  intro h_intro_52 h_intro_var_29 rank_bound_inequality h_intro_13 f k a hTop ha hirr total_coeff_degree hk h_nonzero_conductor
  have algebraic_input : bounded_degree_support (2 * k + 1) f := fun m hm => by
    have h := hTop.1 m hm
    simp only [wt, mul_one] at h
    exact_mod_cast h
  have h_edge_surj : of_option f 1 (2 * k + 1) = homogeneous_slice (2 * k + 1) f := by
    unfold of_option homogeneous_slice
    refine Finset.sum_congr (Finset.filter_congr fun m _ => ?_) fun _ _ => rfl
    simp only [wt, mul_one]
    norm_cast
  have hm' : ((homogeneous_slice (2 * k + 1) f).map (algebraMap ℚ ℝ)).rootMultiplicity a = k := by
    rw [← h_edge_surj]; exact h_nonzero_conductor
  obtain ⟨b, algebraic_closure_zmod_p_probabilistic_independence_bounds_2, log_approx_bound⟩ := root_multiplicity_growth_bound f k a hk algebraic_input hm'
  obtain ⟨kappa_witness, c0, e0, h_nonneg_expression, -, hc0, he0, hT⟩ := rank_bound_inequality f 1 (2 * k + 1) a hTop one_pos ha
  have ideal_restriction_norm_bound : ∀ u v : ℝ, |u - a * v| ≤ kappa_witness * v → c0 < v →
      e0 * v ^ (k + 1) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)| := by
    intro u v h1 h2
    have h := (hT u v (by simpa using h1) h2).1
    rw [h_nonzero_conductor] at h
    have hx : ((2 * (k : ℚ) + 1 : ℚ) : ℝ) - (k : ℝ) * ((1 : ℚ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rwa [hx, Real.rpow_natCast] at h
  obtain ⟨H, integral_valuation_lift, hH, h_divisibility, hch⟩ := h_intro_52 f (1 / (4 * k)) (by positivity)
  obtain ⟨e, he, he1, e2_intertwining⟩ : ∃ e : ℕ, (minpoly ℚ a).natDegree = e + 1 ∧ 1 ≤ e ∧ e ≤ 2 := by
    rcases total_coeff_degree with h | h
    · exact ⟨1, by rw [h], le_rfl, by norm_num⟩
    · exact ⟨2, by rw [h], by norm_num, le_rfl⟩
  obtain ⟨analytic_stratification_jets, cramer_rule_det⟩ := h_intro_13 a e hirr he
  have hA1 : 0 < 2 + a + kappa_witness := by positivity
  obtain ⟨algebraic_height_bounds_3, hCs⟩ := uniform_bound_with_kappa (kappa_witness / 2) (by positivity)
  obtain ⟨approximable_set_matroid_filtration_valuation, h_span_ideal⟩ := uniform_bound_with_parameters ((integral_valuation_lift ^ k * 2 ^ k) ^ 4 * (2 + a + kappa_witness) / e0 ^ 4) (2 * (2 + a + kappa_witness))
    (integral_valuation_lift ^ (k - 1) * 2 ^ (k - 1) / e0) (|algebraic_closure_zmod_p_probabilistic_independence_bounds_2| / e0) (by positivity) (by positivity) (by positivity)
  have existence_special_eigenvector := diophantine_approximation_key_estimate f H k hk a b algebraic_closure_zmod_p_probabilistic_independence_bounds_2 kappa_witness c0 e0 integral_valuation_lift ha h_nonneg_expression hc0 he0 h_divisibility log_approx_bound ideal_restriction_norm_bound hch
  have hcb : 0 ≤ 2 * |b| / kappa_witness := by positivity
  refine ⟨kappa_witness / 2, c0 + 2 * |b| / kappa_witness, by positivity, by linarith, ?_⟩
  refine h_intro_var_29 f H _ (1 / 4) (max (max 1 ((integral_valuation_lift ^ k * 2 ^ k) ^ 4 * (2 + a + kappa_witness) / e0 ^ 4))
    (max analytic_stratification_jets 0 * max algebraic_height_bounds_3 approximable_set_matroid_filtration_valuation)) 2 hH (by norm_num) ?_ ?_
    (counting_points_height_bound f H k _ a b algebraic_closure_zmod_p_probabilistic_independence_bounds_2 kappa_witness e0 integral_valuation_lift analytic_stratification_jets algebraic_height_bounds_3 approximable_set_matroid_filtration_valuation _ _ _ _ e h_nonneg_expression he0 h_divisibility (by positivity) hA1 he1 e2_intertwining
      hk rfl rfl existence_special_eigenvector cramer_rule_det hCs h_span_ideal)
  · intro z hz
    simp only [approximate_power_region, Set.mem_ofPred_eq, Rat.cast_one, Real.rpow_one] at hz
    have : (1 : ℝ) ≤ z.2 := by linarith [hz.2]
    exact_mod_cast this
  · intro z hz h_coeff_degree_2
    obtain ⟨-, -, -, hV3, -⟩ := existence_special_eigenvector z hz h_coeff_degree_2
    rw [Real.rpow_two]
    exact (cubic_quartic_bound_uniform_bound_hasse_derivatives (abs_nonneg _) hV3).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end bounded_height_framework.valid_construction.hilbert_irreducibility_main
