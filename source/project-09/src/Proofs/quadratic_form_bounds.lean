import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.quadratic_form_volume_bounds

open bounded_height_framework.main_multivariable_approximation

variable {N n : ℕ}

theorem volume_sum_log_inequality (h_weight_bound_3 : weight_bound_properties) {y : complex_vector_main_multivariable_approximation N} (hy : y ≠ 0) {V : Fin n → complex_vector_main_multivariable_approximation N}
    (hV : 0 < inner_product_of_up_maps_formula (Fin.cons y V : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) :
    (n : ℝ) - ∑ j, normalized_schur_complement y (V j) ≤
      -Real.log (inner_product_of_up_maps_formula (Fin.cons y V : Fin (n + 1) → complex_vector_main_multivariable_approximation N)) + (n + 1) * Real.log (squared_norm_sum_main_multivariable_approximation y) := by
  set S := ∑ j, normalized_schur_complement y (V j) with h_s_def_3
  set g := inner_product_of_up_maps_formula (Fin.cons y V : Fin (n + 1) → complex_vector_main_multivariable_approximation N) with hg
  have hG := (h_weight_bound_3 N n).2 y hy
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => ((hG.2 (V j)).2.1)
  have hle : g ≤ squared_norm_sum_main_multivariable_approximation y ^ (n + 1) * (S / n) ^ n := hG.1 V
  have H_product_rule : 0 < squared_norm_sum_main_multivariable_approximation y ^ (n + 1) * (S / n) ^ n := lt_of_lt_of_le hV hle
  have ha : squared_norm_sum_main_multivariable_approximation y ^ (n + 1) ≠ 0 := fun h => by rw [h, zero_mul] at H_product_rule; exact lt_irrefl _ H_product_rule
  have hb : (S / n) ^ n ≠ 0 := fun h => by rw [h, mul_zero] at H_product_rule; exact lt_irrefl _ H_product_rule
  have nonvanishing_log_representation : Real.log g ≤ (n + 1) * Real.log (squared_norm_sum_main_multivariable_approximation y) + n * Real.log (S / n) := by
    have := Real.log_le_log hV hle
    rw [Real.log_mul ha hb, Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have v_le_bound_expr : (n : ℝ) * Real.log (S / n) ≤ S - n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [h_s_def_3]
    · have hn : (0 : ℝ) < n := by exact_mod_cast hpos
      have hSn : S / n ≠ 0 := fun h => hb (by rw [h]; exact zero_pow hpos.ne')
      have h_u_pos : 0 < S / n := lt_of_le_of_ne (div_nonneg hS0 hn.le) (Ne.symm hSn)
      have := Real.log_le_sub_one_of_pos h_u_pos
      calc (n : ℝ) * Real.log (S / n) ≤ n * (S / n - 1) := mul_le_mul_of_nonneg_left this hn.le
        _ = S - n := by field_simp
  linarith

private lemma hermitian_form_scalar_mul {k : ℕ} (H : Matrix (Fin k) (Fin k) ℂ) (c : ℂ) (V : complex_vector_main_multivariable_approximation k) :
    product_upper_set H (c • V) = ‖c‖ ^ 2 * product_upper_set H V := by
  unfold product_upper_set
  rw [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [show star c = (starRingEnd ℂ) c from rfl, RCLike.mul_conj]; push_cast; rfl
  rw [this, Complex.re_ofReal_mul]

private lemma continuous_matrix_vector_map {k : ℕ} :
    Continuous fun p : (Fin k → Fin k → ℂ) × complex_vector_main_multivariable_approximation k => product_upper_set (Matrix.of p.1) p.2 := by
  unfold product_upper_set
  refine Complex.continuous_re.comp ?_
  refine Continuous.dotProduct (by fun_prop) ?_
  exact Continuous.matrix_mulVec (by exact continuous_fst) continuous_snd

theorem circle_average_bound_scalar_invariance_and_analytic_bounds (height_with_unity_prepended : hermitian_majorant_and_circle_average) (C : cone_with_dual_gauss_kernel N n) {δ : ℝ} {φ : complex_vector_main_multivariable_approximation N → ℝ}
    (hφ : smooth_scale_invariant φ) {X : ℂ → complex_vector_main_multivariable_approximation N} {b : ℂ → Fin n → complex_vector_main_multivariable_approximation N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (hb : AnalyticOnNhd ℂ b (closedBall 0 1))
    (hXC : ∀ z ∈ closedBall (0 : ℂ) 1, X z ∈ C.cone_set)
    (hs : ∀ z ∈ sphere (0 : ℂ) 1, ∑ j, C.submodule_x δ φ (X z) (b z j) ≤ n) :
    ∑ j, Real.circleAverage (fun z => C.submodule_x δ φ (X z) (z • b z j)) 0 1 ≤ n := by
  obtain ⟨H, h_continuous_on, hH⟩ := (height_with_unity_prepended N n C δ φ hφ).1
  have h_sphere_subset : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hcont : ∀ j, ContinuousOn (fun z => C.submodule_x δ φ (X z) (z • b z j)) (sphere (0 : ℂ) 1) := by
    intro j
    have h_analytic_at_3 : ContinuousOn X (closedBall (0 : ℂ) 1) := fun z hz => (hX z hz).continuousAt.continuousWithinAt
    have hbc : ContinuousOn b (closedBall (0 : ℂ) 1) := fun z hz => (hb z hz).continuousAt.continuousWithinAt
    have h_continuous_on_6 : ContinuousOn (fun z => H (X z)) (closedBall (0 : ℂ) 1) := h_continuous_on.comp h_analytic_at_3 fun z hz => hXC z hz
    have hV : ContinuousOn (fun z : ℂ => z • b z j) (closedBall (0 : ℂ) 1) :=
      continuousOn_id.smul (continuous_apply j |>.comp_continuousOn hbc)
    have hQ := (continuous_matrix_vector_map (k := N)).comp_continuousOn (h_continuous_on_6.prodMk hV)
    refine (hQ.mono h_sphere_subset).congr fun z hz => ?_
    rw [(hH (X z) (hXC z (h_sphere_subset hz))).2]
    rfl
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      CircleIntegrable (fun z => C.submodule_x δ φ (X z) (z • b z j)) 0 1 :=
    fun j _ => (hcont j).circleIntegrable zero_le_one
  rw [← Real.circleAverage_fun_sum hint]
  refine Real.circleAverage_mono_on_of_le_circle ?_ fun z hz => ?_
  · exact (continuousOn_finsetSum _ fun j _ => hcont j).circleIntegrable zero_le_one
  · rw [abs_one] at hz
    have coordinate_satisfies_H : ‖z‖ = 1 := by simpa using hz
    have h_xc_apply := hXC z (h_sphere_subset hz)
    calc ∑ j, C.submodule_x δ φ (X z) (z • b z j) = ∑ j, C.submodule_x δ φ (X z) (b z j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [(hH (X z) h_xc_apply).2, (hH (X z) h_xc_apply).2, hermitian_form_scalar_mul, coordinate_satisfies_H, one_pow, one_mul]
      _ ≤ n := hs z hz

end bounded_height_framework.main_multivariable_approximation.quadratic_form_volume_bounds
