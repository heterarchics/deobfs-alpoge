import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace bounded_height_framework.main_multivariable_approximation.compact_support_integration

variable {n : ℕ}

private lemma function_zero_outside_tsupport {β : Type} [Zero β] [TopologicalSpace β] {f : complex_vector_main_multivariable_approximation n → β} {x : complex_vector_main_multivariable_approximation n}
    (hx : x ∉ tsupport f) : f x = 0 :=
  (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds

private lemma continuous_product_compact_support_compact_support_integration {U : Set (complex_vector_main_multivariable_approximation n)} {ψ φ : complex_vector_main_multivariable_approximation n → ℝ} (hU : IsOpen U)
    (hψ : Continuous ψ) (hφ : ContinuousOn φ U) (hs : tsupport ψ ⊆ U) :
    Continuous (fun x => ψ x * φ x) :=
  ContinuousOn.continuous_of_tsupport_subset (hψ.continuousOn.mul hφ) hU
    ((tsupport_mul_subset_left).trans hs)

private lemma has_compact_support_of_subset {f g : complex_vector_main_multivariable_approximation n → ℝ} (hg : HasCompactSupport g)
    (h : Function.support f ⊆ tsupport g) : HasCompactSupport f :=
  IsCompact.of_isClosed_subset hg (isClosed_tsupport f) (closure_minimal h (isClosed_tsupport g))

private lemma integrable_product_compact_support {U : Set (complex_vector_main_multivariable_approximation n)} {ψ φ : complex_vector_main_multivariable_approximation n → ℝ} (hU : IsOpen U)
    (hψ : Continuous ψ) (h_compact_support_2 : HasCompactSupport ψ) (hφ : ContinuousOn φ U) (hs : tsupport ψ ⊆ U) :
    Integrable (fun x => ψ x * φ x) :=
  (continuous_product_compact_support_compact_support_integration hU hψ hφ hs).integrable_of_hasCompactSupport h_compact_support_2.mul_right

private lemma integration_by_parts_second_derivative {χ v : complex_vector_main_multivariable_approximation n → ℝ} {U : Set (complex_vector_main_multivariable_approximation n)} (hU : IsOpen U)
    (hχ : ContDiff ℝ 2 χ) (has_compact_support : HasCompactSupport χ) (hsU : tsupport χ ⊆ U)
    (boolean_component_weight : ContDiffOn ℝ 2 v U) (u : complex_vector_main_multivariable_approximation n) :
    ∫ x, χ x * fderiv ℝ (fderiv ℝ v) x u u = ∫ x, fderiv ℝ (fderiv ℝ χ) x u u * v x := by
  have hv1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := boolean_component_weight.fderiv_of_isOpen hU (by norm_num)
  have global_presentation_existence_conjecture_trivial : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
    (hv1.fderiv_of_isOpen hU (by norm_num) : ContDiffOn ℝ 0 _ U).continuousOn
  have h_forall_k_j : ∀ x ∈ U, DifferentiableAt ℝ v x := fun x hx =>
    (boolean_component_weight.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)
  have h_has_fderiv_3 : ∀ x ∈ U, HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x := fun x hx =>
    ((hv1.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  set g₁ : complex_vector_main_multivariable_approximation n → ℝ := fun x => fderiv ℝ v x u with hg₁
  have g_one_has_fderiv : ∀ x ∈ U, HasFDerivAt g₁
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ v) x)) x := fun x hx =>
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x (h_has_fderiv_3 x hx)
  have fderiv_eq_second : ∀ x ∈ U, fderiv ℝ g₁ x u = fderiv ℝ (fderiv ℝ v) x u u := fun x hx => by
    rw [(g_one_has_fderiv x hx).fderiv]; rfl
  have h_cont_on : ContinuousOn g₁ U :=
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp_continuousOn hv1.continuousOn)
  have h_continuous_on_9 : ContinuousOn (fun x => fderiv ℝ g₁ x u) U := by
    have : ContinuousOn (fun x => fderiv ℝ (fderiv ℝ v) x u u) U :=
      ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
        (ContinuousLinearMap.apply ℝ (complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) u).continuous).comp_continuousOn global_presentation_existence_conjecture_trivial
    exact this.congr fun x hx => fderiv_eq_second x hx
  have h_cont_diff_3 : ContDiff ℝ 1 (fderiv ℝ χ) := hχ.fderiv_right (by norm_num)
  have chi_differentiable_at : ∀ x, DifferentiableAt ℝ χ x := fun x => (hχ.differentiable (by norm_num)) x
  set f₂ : complex_vector_main_multivariable_approximation n → ℝ := fun x => fderiv ℝ χ x u with hf₂
  have f2_has_deriv : ∀ x, HasFDerivAt f₂
      ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ χ) x)) x := fun x =>
    (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp x
      ((h_cont_diff_3.differentiable (by norm_num)) x).hasFDerivAt
  have hf₂' : ∀ x, fderiv ℝ f₂ x u = fderiv ℝ (fderiv ℝ χ) x u u := fun x => by
    rw [(f2_has_deriv x).fderiv]; rfl
  have h_continuous_7 : Continuous f₂ :=
    (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp h_cont_diff_3.continuous
  have h_cont_fderiv_2 : Continuous (fun x => fderiv ℝ (fderiv ℝ χ) x u u) :=
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) u).continuous).comp
      ((hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num))
  have support_subset_tsupport : Function.support f₂ ⊆ tsupport χ := by
    intro x hx
    by_contra h
    apply hx
    have : fderiv ℝ χ x = 0 := function_zero_outside_tsupport (fun h' => h (tsupport_fderiv_subset ℝ h'))
    simp [hf₂, this]
  have tsupport_subset_3 : tsupport f₂ ⊆ tsupport χ := closure_minimal support_subset_tsupport (isClosed_tsupport χ)
  have f2_compact_support : HasCompactSupport f₂ := has_compact_support_of_subset has_compact_support support_subset_tsupport
  have h_support_subset : Function.support (fun x => fderiv ℝ (fderiv ℝ χ) x u u) ⊆ tsupport χ := by
    intro x hx
    by_contra h
    apply hx
    have : fderiv ℝ (fderiv ℝ χ) x = 0 := function_zero_outside_tsupport
      (fun h' => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
    simp [this]
  have h_has_compact_support : HasCompactSupport (fun x => fderiv ℝ (fderiv ℝ χ) x u u) :=
    has_compact_support_of_subset has_compact_support h_support_subset
  have h_support_subset_6 : tsupport (fun x => fderiv ℝ (fderiv ℝ χ) x u u) ⊆ tsupport χ :=
    closure_minimal h_support_subset (isClosed_tsupport χ)
  have hvc : ContinuousOn v U := boolean_component_weight.continuousOn
  have h_continuous_fderiv : ContinuousOn (fun x => fderiv ℝ v x u) U := h_cont_on
  have mixed_sub : ∫ x, χ x * fderiv ℝ g₁ x u = -∫ x, fderiv ℝ χ x u * g₁ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (integrable_product_compact_support hU h_continuous_7 f2_compact_support h_cont_on (tsupport_subset_3.trans hsU))
      (integrable_product_compact_support hU hχ.continuous has_compact_support h_continuous_on_9 hsU)
      (integrable_product_compact_support hU hχ.continuous has_compact_support h_cont_on hsU)
      (fun x _ => chi_differentiable_at x)
      (fun x hx => (g_one_has_fderiv x (hsU hx)).differentiableAt)
  have second_order_expansion_identity_derivation_extension : ∫ x, f₂ x * fderiv ℝ v x u = -∫ x, fderiv ℝ f₂ x u * v x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (by
        have := integrable_product_compact_support hU h_cont_fderiv_2 h_has_compact_support hvc (h_support_subset_6.trans hsU)
        exact this.congr (Eventually.of_forall fun x => by simp only [hf₂' x]))
      (integrable_product_compact_support hU h_continuous_7 f2_compact_support h_continuous_fderiv (tsupport_subset_3.trans hsU))
      (integrable_product_compact_support hU h_continuous_7 f2_compact_support hvc (tsupport_subset_3.trans hsU))
      (fun x _ => (f2_has_deriv x).differentiableAt)
      (fun x hx => h_forall_k_j x (hsU (tsupport_subset_3 hx)))
  have lhs : ∫ x, χ x * fderiv ℝ (fderiv ℝ v) x u u = ∫ x, χ x * fderiv ℝ g₁ x u := by
    congr 1; funext x
    by_cases hx : x ∈ U
    · rw [fderiv_eq_second x hx]
    · have : χ x = 0 := function_zero_outside_tsupport (fun h => hx (hsU h))
      simp [this]
  rw [lhs, mixed_sub]
  change -∫ x, f₂ x * fderiv ℝ v x u = _
  rw [second_order_expansion_identity_derivation_extension, neg_neg]
  congr 1; funext x; rw [hf₂' x]

theorem local_integral_bound_by_sup {n : ℕ} (y₀ : complex_vector_main_multivariable_approximation n) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₁₂ : r₁ < r₂) :
    ∃ C : ENNReal, C ≠ ⊤ ∧ ∀ (b : ℝ) (v : complex_vector_main_multivariable_approximation n → ℝ), (∀ y ∈ ball y₀ r₂, ContDiffAt ℝ 2 v y) →
      (∀ y ∈ ball y₀ r₂, |v y| ≤ b) → (∀ y ∈ ball y₀ r₂, 0 ≤ directional_second_deriv_sum v y) →
        ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (directional_second_deriv_sum v y) ≤ ENNReal.ofReal b * C := by
  let χ : ContDiffBump y₀ := ⟨r₁, (r₁ + r₂) / 2, h₁, by linarith⟩
  have hχ : ContDiff ℝ 2 χ := χ.contDiff
  have has_compact_support : HasCompactSupport χ := χ.hasCompactSupport
  set U : Set (complex_vector_main_multivariable_approximation n) := ball y₀ r₂ with submatrix_def
  have hU : IsOpen U := isOpen_ball
  have hsU : tsupport χ ⊆ U := by
    rw [χ.tsupport_eq]; exact closedBall_subset_ball (by simp [χ]; linarith)
  set Q : (complex_vector_main_multivariable_approximation n → ℝ) → complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n → ℝ := fun f x u => fderiv ℝ (fderiv ℝ f) x u u with hQ
  have pred_trace : ∀ (f : complex_vector_main_multivariable_approximation n → ℝ) x, directional_second_deriv_sum f x = ∑ j, (Q f x (standard_basis_vector_main_multivariable_approximation j) + Q f x (I • standard_basis_vector_main_multivariable_approximation j)) / 4 := by
    intro f x; rfl
  set T : complex_vector_main_multivariable_approximation n → ℝ := directional_second_deriv_sum χ with hT
  have h_cont_fderiv_3 : Continuous (fderiv ℝ (fderiv ℝ χ)) :=
    (hχ.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  have h_continuous_q : ∀ u, Continuous (fun x => Q χ x u) := fun u =>
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) u).continuous).comp h_cont_fderiv_3
  have h_continuous_5 : Continuous T := by
    have : T = fun x => ∑ j, (Q χ x (standard_basis_vector_main_multivariable_approximation j) + Q χ x (I • standard_basis_vector_main_multivariable_approximation j)) / 4 := funext fun x => pred_trace χ x
    rw [this]
    exact continuous_finsetSum _ fun j _ => ((h_continuous_q _).add (h_continuous_q _)).div_const _
  have valuation_subring_integral_2 : ∀ x, x ∉ tsupport χ → T x = 0 := by
    intro x hx
    have : fderiv ℝ (fderiv ℝ χ) x = 0 := function_zero_outside_tsupport
      (fun h' => hx (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
    rw [hT, pred_trace]; simp [hQ, this]
  have hTs : Function.support T ⊆ tsupport χ := fun x hx => by
    by_contra h; exact hx (valuation_subring_integral_2 x h)
  have h_compact_support : HasCompactSupport T := has_compact_support_of_subset has_compact_support hTs
  have tsupport_subset_2 : tsupport T ⊆ U := (closure_minimal hTs (isClosed_tsupport χ)).trans hsU
  refine ⟨ENNReal.ofReal (∫ x, |T x|), ENNReal.ofReal_ne_top, ?_⟩
  intro b v boolean_component_weight hb hnn
  have corollary_Q : 0 ≤ b := (abs_nonneg _).trans (hb y₀ (mem_ball_self (h₁.trans h₁₂)))
  have hvU : ContDiffOn ℝ 2 v U := fun x hx => (boolean_component_weight x hx).contDiffWithinAt
  have hvc : ContinuousOn v U := hvU.continuousOn
  have h_q_exists_4 : ∀ u, ContinuousOn (fun x => Q v x u) U := fun u => by
    have hv1 : ContDiffOn ℝ 1 (fderiv ℝ v) U := hvU.fderiv_of_isOpen hU (by norm_num)
    have global_presentation_existence_conjecture_trivial : ContinuousOn (fderiv ℝ (fderiv ℝ v)) U :=
      (hv1.fderiv_of_isOpen hU (by norm_num) : ContDiffOn ℝ 0 _ U).continuousOn
    exact ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp
      (ContinuousLinearMap.apply ℝ (complex_vector_main_multivariable_approximation n →L[ℝ] ℝ) u).continuous).comp_continuousOn global_presentation_existence_conjecture_trivial
  have h_integrable_chi_q : ∀ u, Integrable (fun x => χ x * Q v x u) := fun u =>
    integrable_product_compact_support hU hχ.continuous has_compact_support (h_q_exists_4 u) hsU
  have h_integrable_product : ∀ u, Integrable (fun x => Q χ x u * v x) := fun u => by
    have transcendence_basis_implies_intermediate_field_generation : Function.support (fun x => Q χ x u) ⊆ tsupport χ := by
      intro x hx
      by_contra h
      apply hx
      have : fderiv ℝ (fderiv ℝ χ) x = 0 := function_zero_outside_tsupport
        (fun h' => h (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h')))
      simp [hQ, this]
    exact integrable_product_compact_support hU (h_continuous_q u) (has_compact_support_of_subset has_compact_support transcendence_basis_implies_intermediate_field_generation) hvc
      ((closure_minimal transcendence_basis_implies_intermediate_field_generation (isClosed_tsupport χ)).trans hsU)
  have h_integral_swap : ∀ u, ∫ x, χ x * Q v x u = ∫ x, Q χ x u * v x := fun u =>
    integration_by_parts_second_derivative hU hχ has_compact_support hsU hvU u
  have char_times_second_deriv : (fun x => χ x * directional_second_deriv_sum v x) =
      fun x => ∑ j, (χ x * Q v x (standard_basis_vector_main_multivariable_approximation j) + χ x * Q v x (I • standard_basis_vector_main_multivariable_approximation j)) / 4 := by
    funext x; rw [pred_trace, Finset.mul_sum]; congr 1; funext j; ring
  have mul_le_trans_bound : (fun x => T x * v x) =
      fun x => ∑ j, (Q χ x (standard_basis_vector_main_multivariable_approximation j) * v x + Q χ x (I • standard_basis_vector_main_multivariable_approximation j) * v x) / 4 := by
    funext x; rw [hT, pred_trace, Finset.sum_mul]; congr 1; funext j; ring
  have hint : Integrable (fun x => χ x * directional_second_deriv_sum v x) := by
    rw [char_times_second_deriv]
    exact integrable_finsetSum _ fun j _ => ((h_integrable_chi_q _).add (h_integrable_chi_q _)).div_const _
  have h_integrable_product_2 : Integrable (fun x => T x * v x) := by
    rw [mul_le_trans_bound]
    exact integrable_finsetSum _ fun j _ => ((h_integrable_product _).add (h_integrable_product _)).div_const _
  have heq : ∫ x, χ x * directional_second_deriv_sum v x = ∫ x, T x * v x := by
    have choice_I2_lower_bound : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun x => (χ x * Q v x (standard_basis_vector_main_multivariable_approximation j) + χ x * Q v x (I • standard_basis_vector_main_multivariable_approximation j)) / 4) :=
      fun j _ => ((h_integrable_chi_q _).add (h_integrable_chi_q _)).div_const _
    have choice_alpha_exponential_bound : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable
        (fun x => (Q χ x (standard_basis_vector_main_multivariable_approximation j) * v x + Q χ x (I • standard_basis_vector_main_multivariable_approximation j) * v x) / 4) :=
      fun j _ => ((h_integrable_product _).add (h_integrable_product _)).div_const _
    rw [char_times_second_deriv, mul_le_trans_bound, integral_finsetSum _ choice_I2_lower_bound, integral_finsetSum _ choice_alpha_exponential_bound]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_div, integral_div, integral_add (h_integrable_chi_q _) (h_integrable_chi_q _),
      integral_add (h_integrable_product _) (h_integrable_product _), h_integral_swap, h_integral_swap]
  have hnn' : ∀ x, 0 ≤ χ x * directional_second_deriv_sum v x := by
    intro x
    by_cases hx : x ∈ U
    · exact mul_nonneg (χ.nonneg' x) (hnn x hx)
    · have : χ x = 0 := function_zero_outside_tsupport (fun h => hx (hsU h))
      simp [this]
  have hbound : ∫ x, T x * v x ≤ ∫ x, |T x| * b := by
    refine integral_mono h_integrable_product_2 ((h_continuous_5.abs.integrable_of_hasCompactSupport h_compact_support.abs).mul_const b) ?_
    intro x
    by_cases hx : x ∈ U
    · calc T x * v x ≤ |T x * v x| := le_abs_self _
        _ = |T x| * |v x| := abs_mul _ _
        _ ≤ |T x| * b := mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _)
    · have : T x = 0 := valuation_subring_integral_2 x (fun h => hx (hsU h))
      simp [this]
  calc ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (directional_second_deriv_sum v y)
      = ∫⁻ y in ball y₀ r₁, ENNReal.ofReal (χ y * directional_second_deriv_sum v y) := by
        refine setLIntegral_congr_fun measurableSet_ball fun y hy => ?_
        rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
    _ ≤ ∫⁻ y, ENNReal.ofReal (χ y * directional_second_deriv_sum v y) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ y, χ y * directional_second_deriv_sum v y) :=
        (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn')).symm
    _ ≤ ENNReal.ofReal (∫ x, |T x| * b) := by rw [heq]; exact ENNReal.ofReal_le_ofReal hbound
    _ = ENNReal.ofReal b * ENNReal.ofReal (∫ x, |T x|) := by
        rw [integral_mul_const, mul_comm, ENNReal.ofReal_mul corollary_Q]

end bounded_height_framework.main_multivariable_approximation.compact_support_integration
