module
public import Proofs.root_height_bound
public import Proofs.homogenize_height_bounds
public import Proofs.log_height_sum_bound_2
public import Proofs.finite_place_valuation_3
public import Proofs.height_bound_assembly_2
public import Proofs.place_height_decomposition

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_conjectures.Frame.matrix_filtration_data
open Polynomial NumberField Height Module Real

namespace cyclotomic_resultant_bounds

variable {F : Type} [Field F] [NumberField F]

theorem absNorm_le_log_plus_finite_place (w : FinitePlace F) {x : F} (h : 1 < w x) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ log⁺ (w x) := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
    linarith
  rcases bounded_height_framework.V.height_bound_assembly.finite_place_log_bound_height_bound_assembly bounded_height_framework.V.height_bound_assembly.main_result_24 w hx with h0 | h0
  · have : 0 < log⁺ (w x) := by
      rw [posLog_eq_log (by rw [abs_of_nonneg (apply_nonneg w x)]; exact h.le)]
      exact log_pos h
    linarith
  · exact h0

theorem absNorm_le_log_plus_both_sides (w : FinitePlace F) {x : F} (hx : x ≠ 0) (h : w x ≠ 1) :
    log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ log⁺ (w x) + log⁺ (w x⁻¹) := by
  rcases lt_or_gt_of_ne h with h1 | h1
  · have h2 : 1 < w x⁻¹ := by
      rw [map_inv₀]
      exact (one_lt_inv₀ (FinitePlace.pos_iff.2 hx)).2 h1
    have := absNorm_le_log_plus_finite_place w h2
    linarith [posLog_nonneg (x := w x)]
  · have := absNorm_le_log_plus_finite_place w h1
    linarith [posLog_nonneg (x := w x⁻¹)]

theorem finite_place_sum_le_one_cyclotomic_resultant_bounds (w : FinitePlace F) {ι : Type} (s : Finset ι) (g : ι → F)
    (h : ∀ i ∈ s, w (g i) ≤ 1) : w (∑ i ∈ s, g i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (w.add_le _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem finite_place_poly_coeff_le_one (w : FinitePlace F) {M : ℕ} (b : Fin M → F) (hb : ∀ j, w (b j) ≤ 1) (i : ℕ) :
    w ((monic_polynomial_from_coefficients_frame_multivariate_setup b).coeff i) ≤ 1 := by
  rw [monic_polynomial_from_coefficients_frame_multivariate_setup, coeff_add, finsetSum_coeff]
  refine (w.add_le _ _).trans (max_le ?_ (finite_place_sum_le_one_cyclotomic_resultant_bounds w _ _ fun j _ => ?_))
  · rw [coeff_X_pow]
    split_ifs <;> simp
  · rw [coeff_C_mul_X_pow]
    split_ifs
    · exact hb j
    · simp

theorem cyclotomic_poly_monic (M : ℕ) : (characteristic_polynomial_template M).Monic :=
  monic_X_pow_add (degree_sum_fin_lt _)

theorem cyclotomic_poly_nat_degree (M : ℕ) : (characteristic_polynomial_template M).natDegree = M := by
  rw [characteristic_polynomial_template, natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_sum_fin_lt _),
    natDegree_X_pow]

theorem cyclotomic_poly_map_eq {M : ℕ} (b : Fin M → F) : (characteristic_polynomial_template M).map (eval_coefficients b) = monic_polynomial_from_coefficients_frame_multivariate_setup b := by
  simp [characteristic_polynomial_template, monic_polynomial_from_coefficients_frame_multivariate_setup, Polynomial.map_sum, eval_coefficients]

theorem resultant_poly_derivative_eq {M : ℕ} (b : Fin M → F) :
    resultant (monic_polynomial_from_coefficients_frame_multivariate_setup b) (derivative (monic_polynomial_from_coefficients_frame_multivariate_setup b)) = eval_coefficients b (frame_resultant M) := by
  have total_coeff_degree : (monic_polynomial_from_coefficients_frame_multivariate_setup b).natDegree = (characteristic_polynomial_template M).natDegree := by
    rw [← cyclotomic_poly_map_eq b, (cyclotomic_poly_monic M).natDegree_map]
  have h_deriv_degree_le : (derivative (monic_polynomial_from_coefficients_frame_multivariate_setup b)).natDegree = (derivative (characteristic_polynomial_template M)).natDegree := by
    rw [natDegree_derivative, natDegree_derivative, total_coeff_degree]
  rw [frame_resultant, ← resultant_map_map (φ := eval_coefficients b), ← derivative_map, cyclotomic_poly_map_eq, total_coeff_degree, h_deriv_degree_le]

theorem log_height_resultant_bound {M : ℕ} (p : mv_polynomial_rational M) : ∃ A c : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (b : Fin M → F),
      logHeight₁ (eval_coefficients b p) ≤ A * ∑ j, logHeight₁ (b j) + c * finrank ℚ F := by
  obtain ⟨c, hc⟩ := bounded_height_framework.V.main_estimates_and_descent.height_bound_main_result_height_bounds_valuations (ι := Fin M) (κ := Fin 2) ![p, 1] p.totalDegree (by
    intro j; fin_cases j <;> simp)
  refine ⟨p.totalDegree, c, Nat.cast_nonneg _, fun F _ _ b => ?_⟩
  have h1 := hc F b
  have e1 : (fun j => MvPolynomial.aeval b (![p, 1] j)) = ![eval_coefficients b p, 1] := by
    ext j; fin_cases j <;> simp [eval_coefficients, MvPolynomial.aeval_def]
  have e2 : logHeight (fun o : Option (Fin M) => o.elim 1 b) ≤ ∑ j, logHeight₁ (b j) := by
    rw [← logHeight_comp_equiv (finSuccEquiv M)]
    refine (bounded_height_framework.V.main_estimates_and_descent.log_height_le_sum_log_heights _).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ]
    simp [finSuccEquiv_zero, finSuccEquiv_succ]
  rw [e1, ← logHeight₁_eq_logHeight] at h1
  nlinarith [mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg (α := ℝ) p.totalDegree)]

theorem log_plus_finite_support (x : F) : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Function.HasFiniteSupport]
  · refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) ?_
    intro w hw
    simp only [Function.mem_support, Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    rw [h]
    simp

theorem sum_log_plus_le_log_height_cyclotomic_resultant_bounds (x : F) : ∑ᶠ w : FinitePlace F, log⁺ (w x) ≤ logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
  linarith

theorem sum_log_plus_inv_le_log_height (x : F) : ∑ᶠ w : FinitePlace F, log⁺ (w x⁻¹) ≤ logHeight₁ x := by
  simpa [logHeight₁_inv] using sum_log_plus_le_log_height_cyclotomic_resultant_bounds x⁻¹

end cyclotomic_resultant_bounds

theorem main_result_41 : cyclotomic_resultant_bounds := by
  classical
  intro N M hN hM
  obtain ⟨A, c, hA, hc⟩ := cyclotomic_resultant_bounds.log_height_resultant_bound (frame_resultant M)
  refine ⟨1 + 2 * A + 2 * |c| + 2 * log ((N * M.factorial : ℕ) : ℝ), ?_⟩
  intro F _ _ b hsep
  have logHeight_nat_bound : (monic_polynomial_from_coefficients_frame_multivariate_setup b).natDegree = M := by
    rw [← cyclotomic_resultant_bounds.cyclotomic_poly_map_eq b, (cyclotomic_resultant_bounds.cyclotomic_poly_monic M).natDegree_map,
      cyclotomic_resultant_bounds.cyclotomic_poly_nat_degree]
  have hΔ : resultant (monic_polynomial_from_coefficients_frame_multivariate_setup b) (derivative (monic_polynomial_from_coefficients_frame_multivariate_setup b)) ≠ 0 :=
    resultant_ne_zero _ _ ((separable_def _).1 hsep)
  have quadratic_form_real_part_nonnegativity : 0 < N * M.factorial := Nat.mul_pos hN (Nat.factorial_pos M)
  have hK : (((N * (monic_polynomial_from_coefficients_frame_multivariate_setup b).natDegree.factorial : ℕ)) : F) ≠ 0 := by
    rw [logHeight_nat_bound]
    exact_mod_cast quadratic_form_real_part_nonnegativity.ne'
  set Δ := resultant (monic_polynomial_from_coefficients_frame_multivariate_setup b) (derivative (monic_polynomial_from_coefficients_frame_multivariate_setup b)) with delta_def
  set K : F := ((N * (monic_polynomial_from_coefficients_frame_multivariate_setup b).natDegree.factorial : ℕ) : F) with h_k_def_2
  set g : FinitePlace F → ℝ := fun w => ∑ j, log⁺ (w (b j)) + (log⁺ (w Δ) + log⁺ (w Δ⁻¹)) +
    (log⁺ (w K) + log⁺ (w K⁻¹)) with g_def
  have hg0 : ∀ w, 0 ≤ g w := fun w => by
    have : 0 ≤ ∑ j, log⁺ (w (b j)) := Finset.sum_nonneg fun _ _ => posLog_nonneg
    simp only [g_def]
    linarith [posLog_nonneg (x := w Δ), posLog_nonneg (x := w Δ⁻¹), posLog_nonneg (x := w K),
      posLog_nonneg (x := w K⁻¹)]
  have hle : ∀ w : FinitePlace F,
      (if frame_good_reduction_condition N (monic_polynomial_from_coefficients_frame_multivariate_setup b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ g w := by
    intro w
    split_ifs with cone_satisfaction
    · exact hg0 w
    have hs : 0 ≤ ∑ j, log⁺ (w (b j)) := Finset.sum_nonneg fun _ _ => posLog_nonneg
    have p1 := posLog_nonneg (x := w Δ)
    have p2 := posLog_nonneg (x := w Δ⁻¹)
    have two_pow_le_ack_three := posLog_nonneg (x := w K)
    have pow_four_le_two_pow := posLog_nonneg (x := w K⁻¹)
    simp only [g_def]
    by_cases hb : ∀ j, w (b j) ≤ 1
    · by_cases hd : w Δ = 1
      · have hk : w K ≠ 1 := fun hk => cone_satisfaction ⟨cyclotomic_resultant_bounds.finite_place_poly_coeff_le_one w b hb, hd, hk⟩
        have := cyclotomic_resultant_bounds.absNorm_le_log_plus_both_sides w hK hk
        linarith
      · have := cyclotomic_resultant_bounds.absNorm_le_log_plus_both_sides w hΔ hd
        linarith
    · push Not at hb
      obtain ⟨j, hj⟩ := hb
      have h1 := cyclotomic_resultant_bounds.absNorm_le_log_plus_finite_place w hj
      have h2 : log⁺ (w (b j)) ≤ ∑ j, log⁺ (w (b j)) :=
        Finset.single_le_sum (f := fun j => log⁺ (w (b j))) (fun _ _ => posLog_nonneg) (Finset.mem_univ j)
      linarith
  have hfin : ∀ x : F, Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w x) :=
    cyclotomic_resultant_bounds.log_plus_finite_support
  have fb : Function.HasFiniteSupport fun w : FinitePlace F => ∑ j, log⁺ (w (b j)) :=
    Function.HasFiniteSupport.sum (fun j => hfin (b j)) Finset.univ
  have lifted_char_poly_result : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w Δ) + log⁺ (w Δ⁻¹) :=
    (hfin Δ).add (hfin Δ⁻¹)
  have exponential_growth_bound_height_bound_thue_siegel : Function.HasFiniteSupport fun w : FinitePlace F => log⁺ (w K) + log⁺ (w K⁻¹) :=
    (hfin K).add (hfin K⁻¹)
  have has_finite_support : Function.HasFiniteSupport fun w : FinitePlace F =>
      ∑ j, log⁺ (w (b j)) + (log⁺ (w Δ) + log⁺ (w Δ⁻¹)) := fb.add lifted_char_poly_result
  have h_support_finite_6 : Function.HasFiniteSupport g := has_finite_support.add exponential_growth_bound_height_bound_thue_siegel
  have bad_set_finite : Function.HasFiniteSupport fun w : FinitePlace F =>
      (if frame_good_reduction_condition N (monic_polynomial_from_coefficients_frame_multivariate_setup b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    refine Set.Finite.subset h_support_finite_6 fun w hw => ?_
    simp only [Function.mem_support] at hw ⊢
    intro h0
    have h1 := hle w
    have h2 : 0 ≤ (if frame_good_reduction_condition N (monic_polynomial_from_coefficients_frame_multivariate_setup b) w then 0 else log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
      split_ifs
      · exact le_rfl
      · exact Real.log_natCast_nonneg _
    exact hw (le_antisymm (h0 ▸ h1) h2)
  have hsum : ∑ᶠ w, g w = ∑ j, ∑ᶠ w : FinitePlace F, log⁺ (w (b j)) +
      ((∑ᶠ w : FinitePlace F, log⁺ (w Δ)) + ∑ᶠ w : FinitePlace F, log⁺ (w Δ⁻¹)) +
      ((∑ᶠ w : FinitePlace F, log⁺ (w K)) + ∑ᶠ w : FinitePlace F, log⁺ (w K⁻¹)) := by
    simp only [g_def]
    rw [finsum_add_distrib has_finite_support exponential_growth_bound_height_bound_thue_siegel, finsum_add_distrib fb lifted_char_poly_result, finsum_add_distrib (hfin Δ) (hfin Δ⁻¹),
      finsum_add_distrib (hfin K) (hfin K⁻¹), finsum_sum_comm _ _ fun j _ => hfin (b j)]
  have hb : ∑ j, ∑ᶠ w : FinitePlace F, log⁺ (w (b j)) ≤ ∑ j, logHeight₁ (b j) :=
    Finset.sum_le_sum fun j _ => cyclotomic_resultant_bounds.sum_log_plus_le_log_height_cyclotomic_resultant_bounds (b j)
  have hD1 := cyclotomic_resultant_bounds.sum_log_plus_le_log_height_cyclotomic_resultant_bounds Δ
  have local_cont_diff_congruence_2 := cyclotomic_resultant_bounds.sum_log_plus_inv_le_log_height Δ
  have hK1 := cyclotomic_resultant_bounds.sum_log_plus_le_log_height_cyclotomic_resultant_bounds K
  have hK2 := cyclotomic_resultant_bounds.sum_log_plus_inv_le_log_height K
  have h_not_in_bounds : logHeight₁ Δ ≤ A * ∑ j, logHeight₁ (b j) + c * finrank ℚ F := by
    rw [delta_def, cyclotomic_resultant_bounds.resultant_poly_derivative_eq]
    exact hc F b
  have h_ne_zero_5 : logHeight₁ K = finrank ℚ F * log ((N * M.factorial : ℕ) : ℝ) := by
    rw [h_k_def_2, logHeight_nat_bound]
    exact bounded_height_framework.height_valuation_decomposition.log_height_of_rational_integer_2 F _ quadratic_form_real_part_nonnegativity
  have hS : 0 ≤ ∑ j, logHeight₁ (b j) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hL : 0 ≤ log ((N * M.factorial : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hcd : c * finrank ℚ F ≤ |c| * finrank ℚ F := mul_le_mul_of_nonneg_right (le_abs_self c) hd
  refine (finsum_le_finsum bad_set_finite h_support_finite_6 hle).trans ?_
  rw [hsum]
  nlinarith [mul_nonneg (abs_nonneg c) hS, mul_nonneg hL hS, mul_nonneg hA hd, mul_nonneg (abs_nonneg c) hd]

end bounded_height_framework.height_bound_conjectures.Frame.matrix_filtration_data
