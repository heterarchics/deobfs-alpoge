import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace inner_product_analytic_bounds

open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)
open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate

theorem weight_succ_decomposition {n : ℕ} (z : complex_vector_main_multivariable_approximation (n + 1)) :
    squared_norm_sum_main_multivariable_approximation z = ‖z 0‖ ^ 2 + squared_norm_sum_main_multivariable_approximation (Fin.tail z : complex_vector_main_multivariable_approximation n) := by
  simp [squared_norm_sum_main_multivariable_approximation, Fin.sum_univ_succ, Fin.tail]

theorem inner_product_continuous {n : ℕ} (a : complex_vector_main_multivariable_approximation (n + 1)) : Continuous (cross_rel a) := by
  unfold cross_rel; fun_prop

theorem inner_product_analytic {n : ℕ} (a z : complex_vector_main_multivariable_approximation (n + 1)) : AnalyticAt ℂ (cross_rel a) z := by
  have hp : ∀ i : Fin (n + 1), AnalyticAt ℂ (fun w : complex_vector_main_multivariable_approximation (n + 1) => w i) z := fun i =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) => ℂ) i).analyticAt z
  have hs : AnalyticAt ℂ (fun w : complex_vector_main_multivariable_approximation (n + 1) => ∑ i : Fin n, a i.succ * w i.succ) z := by
    have := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) (Finset.univ : Finset (Fin n))
      (f := fun i (w : complex_vector_main_multivariable_approximation (n + 1)) => a i.succ * w i.succ)
      (fun i _ => analyticAt_const.mul (hp i.succ))
    convert this using 1
    ext w; simp
  exact (hp 0).sub (analyticAt_const.add hs)

theorem cauchy_schwarz_inequality_inner_product_analytic_bounds {n : ℕ} (a z : complex_vector_main_multivariable_approximation (n + 1)) :
    ‖cross_rel a z‖ ^ 2 ≤ (1 + squared_norm_sum_main_multivariable_approximation a) * (1 + squared_norm_sum_main_multivariable_approximation z) := by
  rw [weight_succ_decomposition a, weight_succ_decomposition z]
  set p := ‖a 0‖
  set q := ‖z 0‖
  set S := ∑ i : Fin n, ‖a i.succ‖ * ‖z i.succ‖
  set A := squared_norm_sum_main_multivariable_approximation (Fin.tail a : complex_vector_main_multivariable_approximation n)
  set Z := squared_norm_sum_main_multivariable_approximation (Fin.tail z : complex_vector_main_multivariable_approximation n)
  have hA : A = ∑ i : Fin n, ‖a i.succ‖ ^ 2 := rfl
  have morphism_evaluation_at_points : Z = ∑ i : Fin n, ‖z i.succ‖ ^ 2 := rfl
  have hT : ‖cross_rel a z‖ ≤ q + p + S := by
    unfold cross_rel
    calc ‖z 0 - (a 0 + ∑ i : Fin n, a i.succ * z i.succ)‖
        ≤ ‖z 0‖ + ‖a 0 + ∑ i : Fin n, a i.succ * z i.succ‖ := norm_sub_le _ _
      _ ≤ ‖z 0‖ + (‖a 0‖ + ‖∑ i : Fin n, a i.succ * z i.succ‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖z 0‖ + (‖a 0‖ + ∑ i : Fin n, ‖a i.succ * z i.succ‖) := by
          gcongr; exact norm_sum_le _ _
      _ = q + p + S := by simp [S]; ring
  have hCS : S ^ 2 ≤ A * Z := by
    rw [hA, morphism_evaluation_at_points]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h_poly_coeff_nonneg : 0 ≤ A := by rw [hA]; positivity
  have h_z_nonneg : 0 ≤ Z := by rw [morphism_evaluation_at_points]; positivity
  have hS0 : 0 ≤ S := by positivity
  have hp0 : 0 ≤ p := norm_nonneg _
  have zero_character_bounded_denominator : 0 ≤ q := norm_nonneg _
  set sc_from_ack_two := Real.sqrt A
  set sZ := Real.sqrt Z
  have hsA : sc_from_ack_two ^ 2 = A := Real.sq_sqrt h_poly_coeff_nonneg
  have evaluation_property : sZ ^ 2 = Z := Real.sq_sqrt h_z_nonneg
  have sqrt_nonneg_2 : 0 ≤ sc_from_ack_two := Real.sqrt_nonneg _
  have h_sz_nonneg : 0 ≤ sZ := Real.sqrt_nonneg _
  have hS : S ≤ sc_from_ack_two * sZ := by
    apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
    rw [mul_pow, hsA, evaluation_property]; exact hCS
  have h1 : ‖cross_rel a z‖ ^ 2 ≤ (q + p + sc_from_ack_two * sZ) ^ 2 := by
    have := norm_nonneg (cross_rel a z)
    gcongr
    linarith
  rw [← hsA, ← evaluation_property]
  nlinarith [sq_nonneg (1 - p * q), sq_nonneg (sZ - sc_from_ack_two * q), sq_nonneg (p * sZ - sc_from_ack_two)]

theorem inner_product_zero_iff {n : ℕ} (a z : complex_vector_main_multivariable_approximation (n + 1)) : cross_rel a z = 0 ↔ pair_shift a (Fin.tail z) = z := by
  unfold cross_rel pair_shift
  constructor
  · intro h
    rw [sub_eq_zero] at h
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [h, Fin.tail]
    · simp [Fin.tail]
  · intro h
    have h0 := congrFun h 0
    simp only [Fin.cons_zero] at h0
    rw [← h0]
    simp [Fin.tail]

theorem tail_map_differentiable {n : ℕ} (a : complex_vector_main_multivariable_approximation (n + 1)) : Differentiable ℂ (pair_shift a) := by
  rw [differentiable_pi]
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [pair_shift, Fin.cons_zero]; fun_prop
  · simp only [pair_shift, Fin.cons_succ]; fun_prop

theorem complex_ball_volume_bound (c : ℂ) (ε : ℝ) :
    volume (ball c ε) ≤ ENNReal.ofReal (Real.pi * ε ^ 2) := by
  rcases le_or_gt ε 0 with h | h
  · rw [ball_eq_empty.2 h, measure_empty]; exact zero_le
  · apply le_of_eq
    rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow h.le,
      mul_comm, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

theorem integral_bound_by_range {n : ℕ} (a : complex_vector_main_multivariable_approximation (n + 1)) (G : complex_vector_main_multivariable_approximation n → ℝ≥0∞) (ε : ℝ) :
    ∫⁻ z in {z | ‖cross_rel a z‖ < ε}, G (Fin.tail z) ≤
      ENNReal.ofReal (Real.pi * ε ^ 2) * ∫⁻ η, G η := by
  set c : complex_vector_main_multivariable_approximation n → ℂ := fun η => a 0 + ∑ i : Fin n, a i.succ * η i with hc
  have hmeas : MeasurableSet {z : complex_vector_main_multivariable_approximation (n + 1) | ‖cross_rel a z‖ < ε} :=
    (isOpen_lt (inner_product_continuous a).norm continuous_const).measurableSet
  rw [← lintegral_indicator hmeas]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℂ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℂ)) 0
  let f : ℂ × complex_vector_main_multivariable_approximation n → ℝ≥0∞ := fun p => (ball (c p.2) ε).indicator (fun _ => G p.2) p.1
  have hf : (fun z => {z | ‖cross_rel a z‖ < ε}.indicator (fun z => G (Fin.tail z)) z) =
      fun z => f (e z) := by
    funext z
    have he : e z = (z 0, Fin.tail z) := by
      simp [e, MeasurableEquiv.piFinSuccAbove]
    rw [he]
    simp only [f, Set.indicator, Set.mem_ofPred_eq, mem_ball, dist_eq_norm, cross_rel, hc, Fin.tail]
    split_ifs <;> rfl
  rw [hf, hmp.lintegral_comp_emb e.measurableEmbedding f, ← lintegral_prod_swap]
  refine (lintegral_prod_le _).trans ?_
  have opaque_X_property_from_group_data : ∀ η : complex_vector_main_multivariable_approximation n,
      ∫⁻ w : ℂ, f (η, w).swap ≤ G η * ENNReal.ofReal (Real.pi * ε ^ 2) := by
    intro η
    simp only [f, Prod.swap]
    rw [lintegral_indicator_const measurableSet_ball]
    gcongr
    exact complex_ball_volume_bound _ _
  refine (lintegral_mono opaque_X_property_from_group_data).trans (le_of_eq ?_)
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm]

end inner_product_analytic_bounds

theorem inner_product_analytic_bounds : good_weight_condition := by
  intro n a
  exact ⟨fun z => ⟨inner_product_analytic_bounds.inner_product_analytic a z, inner_product_analytic_bounds.cauchy_schwarz_inequality_inner_product_analytic_bounds a z,
    inner_product_analytic_bounds.inner_product_zero_iff a z, inner_product_analytic_bounds.weight_succ_decomposition z⟩, inner_product_analytic_bounds.tail_map_differentiable a,
    fun G ε => inner_product_analytic_bounds.integral_bound_by_range a G ε⟩

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
