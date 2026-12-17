import Proofs.viscosity_solution_equiv
import Proofs.test_function_integration
import Proofs.complex_derivative_rules
import Proofs.complex_derivative_norm_bound

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace bounded_height_framework.main_multivariable_approximation.caccioppoli_inequality

open derivative_norm_integrability

variable {n : ℕ}

theorem laplacian_lintegral_bound (hW : bochner_inequality_with_compensation) {Ω : Set (complex_vector_main_multivariable_approximation n)} (sym_implies : IsOpen Ω)
    {φ₀ φ ψ : complex_vector_main_multivariable_approximation n → ℝ} (h_cont_diff_8 : ContDiffOn ℝ ∞ φ₀ Ω) (hφ₀ : ∀ y ∈ Ω, ∀ v, 0 ≤ complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y v)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (h_main_hypothesis : ∀ y ∈ Ω, ∀ v, complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y v + 2 * squared_norm_sum_main_multivariable_approximation (fun j => complex_anti_holomorphic_derivative (fun z => (ψ z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j)) * squared_norm_sum_main_multivariable_approximation v ≤
      complex_hessian_quadratic_form_main_multivariable_approximation φ y v)
    (η : ℕ → complex_vector_main_multivariable_approximation n → ℝ) (b : ℝ) (hη : ∀ k, compact_support_test_function Ω fun z => (η k z : ℂ))
    (eta_bound_3 : ∀ k z, η k z ∈ Icc (0 : ℝ) 1)
    (h_eta_eq : ∀ y ∈ Ω, (∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ b * Real.exp (ψ y)) ∧
      ∃ k₀, ∀ᶠ z in 𝓝 y, ∀ k ≥ k₀, η k z = 1)
    (α : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n) (t : complex_vector_main_multivariable_approximation n → ℂ)
    (hα : AEStronglyMeasurable α (volume.restrict Ω)) (ht : AEStronglyMeasurable t (volume.restrict Ω))
    (top_val_lt_top : top_val Ω (fun y => squared_norm_sum_main_multivariable_approximation (α y)) (φ - ψ) < ⊤) (h_intro_22 : top_val Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) < ⊤)
    (hT : ∀ θ, compact_support_test_function Ω θ → ∫ y in Ω, (∑ j, α y j * complex_anti_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y in Ω, t y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ))
    (hS : ∀ θ, compact_support_test_function Ω θ → ∀ j k, ∫ y in Ω, (α y k * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) - α y j * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation k)) = 0) :
    ∫⁻ y in Ω, ENNReal.ofReal (complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (α y) * Real.exp (-φ y)) ≤
      2 * top_val Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ)  := by
  classical
  have h_measurable_set : MeasurableSet Ω := sym_implies.measurableSet
  have h_theta_bound_4 : ∀ k, ContDiff ℝ ∞ (η k) := fun k => by
    have h2 : (η k) = fun z => ((η k z : ℂ)).re := by ext; simp
    rw [h2]; exact reCLM.contDiff.comp (hη k).1
  have eta_diff_at : ∀ k y, DifferentiableAt ℝ (η k) y := fun k y => (h_theta_bound_4 k).differentiable (by simp) y
  set h_three_le_two_pow : ℕ → complex_vector_main_multivariable_approximation n → Fin n → ℂ := fun k y j => complex_anti_holomorphic_derivative (fun z => (η k z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) with h_cond_3
  set holomorphic_deriv_fn : ℕ → complex_vector_main_multivariable_approximation n → Fin n → ℂ := fun k y j => complex_holomorphic_derivative (fun z => (η k z : ℂ)) y (standard_basis_vector_main_multivariable_approximation j) with h_derivative_def
  set scaled_lift_map : ℕ → complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n := fun k y => (η k y : ℂ) • α y with h_scaled_lifting_map
  set joint_vanishing_ideal : ℕ → complex_vector_main_multivariable_approximation n → ℂ := fun k y => η k y * t y - Real.exp (-ψ y) * ∑ j, α y j * h_three_le_two_pow k y j with main_approximation_existence_e7_padic_matrix_and_dense_action
  set commutator_def_x : ℕ → Fin n → Fin n → complex_vector_main_multivariable_approximation n → ℂ := fun k j l y => α y l * holomorphic_deriv_fn k y j - α y j * holomorphic_deriv_fn k y l
    with h_assumption
  have hFc : ∀ k, Continuous (fun y => fderiv ℝ (fun z => (η k z : ℂ)) y) := fun k =>
    (hη k).1.continuous_fderiv (by simp)
  have h_continuous_6 : ∀ k j, Continuous fun y => h_three_le_two_pow k y j := fun k j => by
    have := hFc k; simp only [h_cond_3, complex_anti_holomorphic_derivative]; fun_prop
  have w_continuous : ∀ k j, Continuous fun y => holomorphic_deriv_fn k y j := fun k j => by
    have := hFc k; simp only [h_derivative_def, complex_holomorphic_derivative]; fun_prop
  have h_property_3 : AEStronglyMeasurable ψ (volume.restrict Ω) := hψ.continuousOn.aestronglyMeasurable h_measurable_set
  have h_max_ideal_prop : AEStronglyMeasurable φ (volume.restrict Ω) := hφ.continuousOn.aestronglyMeasurable h_measurable_set
  have h_mem_biunion : ∀ j, AEStronglyMeasurable (fun y => α y j) (volume.restrict Ω) := fun j =>
    (continuous_apply j).comp_aestronglyMeasurable hα
  have ev : ∀ y ∈ Ω, ∀ᶠ k in atTop, η k y = 1 ∧ fderiv ℝ (fun z => (η k z : ℂ)) y = 0 := by
    intro y hy
    obtain ⟨k₀, hk₀⟩ := (h_eta_eq y hy).2
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hloc : (fun z => (η k z : ℂ)) =ᶠ[𝓝 y] fun _ => (1 : ℂ) := hk₀.mono fun z hz => by simp [hz k hk]
    exact ⟨hk₀.self_of_nhds k hk, by rw [hloc.fderiv_eq]; simp⟩
  set B := max b 0 with b_def
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ y ∈ Ω, ∀ k, ‖fderiv ℝ (η k) y‖ ^ 2 ≤ B * Real.exp (ψ y) := fun y hy k =>
    ((h_eta_eq y hy).1 k).trans (by gcongr; exact le_max_left _ _)
  have h_norm_sq_bound : ∀ y ∈ Ω, ∀ k j, ‖h_three_le_two_pow k y j‖ ^ 2 ≤ B * Real.exp (ψ y) := by
    intro y hy k j
    have h1 := complex_derivative_norm_bound_real_valued (eta_diff_at k y) (standard_basis_vector_main_multivariable_approximation j)
    have ha := standard_basis_unit_norm j
    calc ‖h_three_le_two_pow k y j‖ ^ 2 ≤ (‖fderiv ℝ (η k) y‖ * 1) ^ 2 := by
          gcongr; exact h1.trans (by gcongr)
      _ ≤ _ := by simpa using hB y hy k
  have norm_bound_4 : ∀ y ∈ Ω, ∀ k j, ‖holomorphic_deriv_fn k y j‖ ^ 2 ≤ B * Real.exp (ψ y) := by
    intro y hy k j
    have h1 := holomorphic_derivative_norm_bound_real_valued (eta_diff_at k y) (standard_basis_vector_main_multivariable_approximation j)
    have ha := standard_basis_unit_norm j
    calc ‖holomorphic_deriv_fn k y j‖ ^ 2 ≤ (‖fderiv ℝ (η k) y‖ * 1) ^ 2 := by
          gcongr; exact h1.trans (by gcongr)
      _ ≤ _ := by simpa using hB y hy k
  have h_integral_ne_top : ∫⁻ y in Ω, ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (-(φ y - ψ y))) ≠ ⊤ := by
    simpa [top_val] using top_val_lt_top.ne
  have h_top_val_eq : top_val Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ) =
      ∫⁻ y in Ω, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) := by
    simp only [top_val, Pi.sub_apply, nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  have h_integral_ne_top_2 : ∫⁻ y in Ω, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≠ ⊤ := by
    rw [← h_top_val_eq]; exact h_intro_22.ne
  have aemeasurable_exp : AEMeasurable (fun y => ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (-(φ y - ψ y))))
      (volume.restrict Ω) := by
    refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
    refine AEStronglyMeasurable.mul ?_ (Real.continuous_exp.comp_aestronglyMeasurable (h_max_ideal_prop.sub h_property_3).neg)
    unfold squared_norm_sum_main_multivariable_approximation
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (h_mem_biunion j).norm.pow 2
  have h_poly_ineq_2 : ∀ y, Real.exp (-ψ y) ^ 2 * Real.exp (ψ y) * Real.exp (-(φ y - 2 * ψ y)) =
      Real.exp (-(φ y - ψ y)) := fun y => by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have h_exp_bound_2 : ∀ y, Real.exp (ψ y) * Real.exp (-φ y) = Real.exp (-(φ y - ψ y)) := fun y => by
    rw [← Real.exp_add]; ring_nf
  have monic_root_height_bound : ∀ k, ∀ y ∈ Ω, ‖joint_vanishing_ideal k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤
      2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) + 2 * (n * B) * (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (-(φ y - ψ y))) := by
    intro k y hy
    have eta_le_one_2 := eta_bound_3 k y
    have hs : ‖∑ j, α y j * h_three_le_two_pow k y j‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation (α y) * (n * (B * Real.exp (ψ y))) := by
      refine (finite_cauchy_schwarz_inequality _ _).trans ?_
      gcongr
      · unfold squared_norm_sum_main_multivariable_approximation; positivity
      · unfold squared_norm_sum_main_multivariable_approximation
        calc ∑ j, ‖h_three_le_two_pow k y j‖ ^ 2 ≤ ∑ _j : Fin n, B * Real.exp (ψ y) :=
              Finset.sum_le_sum fun j _ => h_norm_sq_bound y hy k j
          _ = _ := by simp
    have height_eq_one_when_in_ring : ‖(η k y : ℂ) * t y‖ ^ 2 ≤ ‖t y‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg eta_le_one_2.1]
      have : η k y * ‖t y‖ ≤ ‖t y‖ := mul_le_of_le_one_left (norm_nonneg _) eta_le_one_2.2
      exact pow_le_pow_left₀ (mul_nonneg eta_le_one_2.1 (norm_nonneg _)) this 2
    have h2 : ‖(Real.exp (-ψ y) : ℂ) * ∑ j, α y j * h_three_le_two_pow k y j‖ ^ 2 =
        Real.exp (-ψ y) ^ 2 * ‖∑ j, α y j * h_three_le_two_pow k y j‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; ring
    have finrank_eq_2 : ‖joint_vanishing_ideal k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤
        2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) + 2 * (n * B) * (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (-(φ y - ψ y))) := by
      have hsub := norm_sub_sq_bound ((η k y : ℂ) * t y) ((Real.exp (-ψ y) : ℂ) * ∑ j, α y j * h_three_le_two_pow k y j)
      rw [h2] at hsub
      have he := Real.exp_pos (-(φ y - 2 * ψ y))
      have e2_intertwining := Real.exp_pos (-ψ y)
      rw [← h_poly_ineq_2 y]
      have analytic_at_squared_norm : 0 ≤ squared_norm_sum_main_multivariable_approximation (α y) := by unfold squared_norm_sum_main_multivariable_approximation; positivity
      have key : ‖joint_vanishing_ideal k y‖ ^ 2 ≤ 2 * ‖t y‖ ^ 2 +
          2 * (Real.exp (-ψ y) ^ 2 * (squared_norm_sum_main_multivariable_approximation (α y) * (n * (B * Real.exp (ψ y))))) := by
        refine hsub.trans ?_
        gcongr
      calc ‖joint_vanishing_ideal k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) ≤ (2 * ‖t y‖ ^ 2 +
          2 * (Real.exp (-ψ y) ^ 2 * (squared_norm_sum_main_multivariable_approximation (α y) * (n * (B * Real.exp (ψ y)))))) *
            Real.exp (-(φ y - 2 * ψ y)) := by gcongr
        _ = _ := by ring
    exact finrank_eq_2
  have weighted_norm_bound : ∀ k j l, ∀ y ∈ Ω, ‖commutator_def_x k j l y‖ ^ 2 * Real.exp (-φ y) ≤ 4 * B * (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (-(φ y - ψ y))) := by
    intro k j l y hy
    have hsub := norm_sub_sq_bound (α y l * holomorphic_deriv_fn k y j) (α y j * holomorphic_deriv_fn k y l)
    simp only [norm_mul, mul_pow] at hsub
    have h1 := entry_bounded_by_norm (α y) l
    have h2 := entry_bounded_by_norm (α y) j
    have h3 := norm_bound_4 y hy k j
    have h4 := norm_bound_4 y hy k l
    have finrank_eq_2 : ‖commutator_def_x k j l y‖ ^ 2 * Real.exp (-φ y) ≤ 4 * B * (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (-(φ y - ψ y))) := by
      rw [← h_exp_bound_2 y]
      have he := Real.exp_pos (-φ y)
      have key : ‖commutator_def_x k j l y‖ ^ 2 ≤ 4 * B * (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (ψ y)) := by
        refine hsub.trans ?_
        have analytic_at_squared_norm : 0 ≤ squared_norm_sum_main_multivariable_approximation (α y) := by unfold squared_norm_sum_main_multivariable_approximation; positivity
        have hBe : 0 ≤ B * Real.exp (ψ y) := by positivity
        nlinarith [mul_le_mul h1 h3 (by positivity) analytic_at_squared_norm, mul_le_mul h2 h4 (by positivity) analytic_at_squared_norm]
      calc _ ≤ 4 * B * (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (ψ y)) * Real.exp (-φ y) := by gcongr
        _ = _ := by ring
    exact finrank_eq_2
  have joint_vanishing_ideal_astrong : ∀ k, AEStronglyMeasurable (joint_vanishing_ideal k) (volume.restrict Ω) := by
    intro k
    have h1 : AEStronglyMeasurable (fun y => (η k y : ℂ) * t y) (volume.restrict Ω) :=
      (Complex.continuous_ofReal.comp (h_theta_bound_4 k).continuous).aestronglyMeasurable.mul ht
    have h2 : AEStronglyMeasurable (fun y => (Real.exp (-ψ y) : ℂ) * ∑ j, α y j * h_three_le_two_pow k y j)
        (volume.restrict Ω) := by
      refine (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Real.continuous_exp.comp_aestronglyMeasurable h_property_3.neg)).mul ?_
      exact Finset.aestronglyMeasurable_fun_sum _ fun j _ => (h_mem_biunion j).mul (h_continuous_6 k j).aestronglyMeasurable
    exact h1.sub h2
  have hbt : ∀ k, ∀ y ∈ Ω, ENNReal.ofReal (‖joint_vanishing_ideal k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≤ (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (-(φ y - ψ y)))) y := by
    intro k y hy
    have finrank_eq_2 := monic_root_height_bound k y hy
    calc ENNReal.ofReal (‖joint_vanishing_ideal k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) ≤ ENNReal.ofReal
          (2 * (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
            2 * (n * B) * (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (-(φ y - ψ y)))) := ENNReal.ofReal_le_ofReal finrank_eq_2
      _ = _ := by
        have analytic_at_squared_norm : 0 ≤ squared_norm_sum_main_multivariable_approximation (α y) := by unfold squared_norm_sum_main_multivariable_approximation; positivity
        have hnB : 0 ≤ (n : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB0
        have hX : 0 ≤ ‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)) := by positivity
        have hY : 0 ≤ squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (-(φ y - ψ y)) := by positivity
        rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (mul_nonneg zero_le_two hnB) hY),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (mul_nonneg zero_le_two hnB),
          ENNReal.ofReal_mul zero_le_two]
        simp
  have h_aeval_ne_zero : ∫⁻ y in Ω, (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (-(φ y - ψ y)))) y ≠ ⊤ := by
    beta_reduce
    have hm1 : AEMeasurable (fun y => ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))))
        (volume.restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable
        ((ht.norm.pow 2).mul (Real.continuous_exp.comp_aestronglyMeasurable
          (h_max_ideal_prop.sub (h_property_3.const_mul 2)).neg)))
    rw [lintegral_add_left' (hm1.const_mul _),
      lintegral_const_mul' _ _ (by simp),
      lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) h_integral_ne_top_2,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h_integral_ne_top⟩
  have hbg : ∀ k j l, ∀ y ∈ Ω, ENNReal.ofReal (‖commutator_def_x k j l y‖ ^ 2 * Real.exp (-φ y)) ≤ (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (-(φ y - ψ y)))) y := by
    intro k j l y hy
    have finrank_eq_2 := weighted_norm_bound k j l y hy
    calc ENNReal.ofReal (‖commutator_def_x k j l y‖ ^ 2 * Real.exp (-φ y)) ≤
          ENNReal.ofReal (4 * B * (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (-(φ y - ψ y)))) := ENNReal.ofReal_le_ofReal finrank_eq_2
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
        simp
  have h_thousand_le : ∫⁻ y in Ω, (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (-(φ y - ψ y)))) y ≠ ⊤ := by
    beta_reduce
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h_integral_ne_top
  have h_ae_strongly_measurable : ∀ k, AEStronglyMeasurable (scaled_lift_map k) (volume.restrict Ω) := fun k =>
    ((Complex.continuous_ofReal.comp (h_theta_bound_4 k).continuous).aestronglyMeasurable).smul hα
  have h_ae_strongly_meas : ∀ k j l, AEStronglyMeasurable (commutator_def_x k j l) (volume.restrict Ω) := fun k j l =>
    ((h_mem_biunion l).mul (w_continuous k j).aestronglyMeasurable).sub ((h_mem_biunion j).mul (w_continuous k l).aestronglyMeasurable)
  have h_homogeneous_in_set : ∀ k y, y ∉ tsupport (fun z => (η k z : ℂ)) →
      scaled_lift_map k y = 0 ∧ joint_vanishing_ideal k y = 0 ∧ ∀ j l, commutator_def_x k j l y = 0 := by
    intro k y hy
    have h2 := fderiv_eq_zero_outside_tsupport hy
    have h1 : η k y = 0 := by simpa using image_eq_zero_of_notMem_tsupport hy
    exact ⟨by simp [h_scaled_lifting_map, h1], by simp [main_approximation_existence_e7_padic_matrix_and_dense_action, h_cond_3, complex_anti_holomorphic_derivative, h1, h2], fun j l => by simp [h_assumption, h_derivative_def, complex_holomorphic_derivative, h2]⟩
  have h_lifting_valuation_bound : ∀ {E : Type} [NormedAddCommGroup E] (f : complex_vector_main_multivariable_approximation n → E),
      AEStronglyMeasurable f (volume.restrict Ω) → (∀ y ∉ Ω, f y = 0) → AEStronglyMeasurable f volume := by
    intro E _ f hf h0
    have : Ω.indicator f = f := indicator_eq_self.2 fun y hy => by
      by_contra h; exact hy (h0 y h)
    rw [← this]; exact (aestronglyMeasurable_indicator_iff h_measurable_set).2 hf
  have hfin : ∀ (k : ℕ) (f w : complex_vector_main_multivariable_approximation n → ℝ) (G : complex_vector_main_multivariable_approximation n → ENNReal), ContinuousOn w Ω →
      (∀ y ∉ tsupport (fun z => (η k z : ℂ)), f y = 0) → (∀ y, 0 ≤ f y) →
      (∀ y ∈ Ω, ENNReal.ofReal (f y * Real.exp (-w y)) ≤ G y) → ∫⁻ y in Ω, G y ≠ ⊤ →
      ∫⁻ y, ENNReal.ofReal (f y) < ⊤ := by
    intro k f w G hw rational_in_zmultiples_implies_zero f_nonneg hfG hG
    have hC : IsCompact (tsupport (fun z => (η k z : ℂ))) := (hη k).2.1
    have map_zmultiples_eq := (hη k).2.2
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn ((Real.continuous_exp.comp_continuousOn hw).mono map_zmultiples_eq)
    have hsub : (fun y => ENNReal.ofReal (f y)).support ⊆ Ω := fun y hy => by
      by_contra h
      exact hy (by simp [rational_in_zmultiples_implies_zero y fun h' => h (map_zmultiples_eq h')])
    rw [← setLIntegral_eq_of_support_subset hsub]
    calc ∫⁻ y in Ω, ENNReal.ofReal (f y) ≤ ∫⁻ y in Ω, G y * ENNReal.ofReal (max M 0) := by
          refine setLIntegral_mono' h_measurable_set fun y hy => ?_
          by_cases h_c_exists : y ∈ tsupport (fun z => (η k z : ℂ))
          · have h1 : Real.exp (w y) ≤ max M 0 := by
              have := hM y h_c_exists
              simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
              exact this.trans (le_max_left _ _)
            have h2 : f y = f y * Real.exp (-w y) * Real.exp (w y) := by
              rw [mul_assoc, ← Real.exp_add]; simp
            have h3 : f y ≤ f y * Real.exp (-w y) * max M 0 := by
              calc f y = f y * Real.exp (-w y) * Real.exp (w y) := h2
                _ ≤ _ := mul_le_mul_of_nonneg_left h1 (mul_nonneg (f_nonneg y) (Real.exp_pos _).le)
            calc ENNReal.ofReal (f y) ≤ ENNReal.ofReal (f y * Real.exp (-w y) * max M 0) :=
                  ENNReal.ofReal_le_ofReal h3
              _ = ENNReal.ofReal (f y * Real.exp (-w y)) * ENNReal.ofReal (max M 0) :=
                  ENNReal.ofReal_mul' (le_max_right _ _)
              _ ≤ _ := mul_le_mul_left (hfG y hy) _
          · simp [rational_in_zmultiples_implies_zero y h_c_exists]
      _ = (∫⁻ y in Ω, G y) * ENNReal.ofReal (max M 0) := lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top hG.lt_top ENNReal.ofReal_lt_top
  have h_integral_finite : ∀ j, ∫⁻ y in Ω, ENNReal.ofReal (‖α y j‖ ^ 2 * Real.exp (-(φ y - ψ y))) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top h_integral_ne_top (lintegral_mono fun y => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (entry_bounded_by_norm _ _) (Real.exp_pos _).le))
  have continuous_on_exp_diff : ContinuousOn (fun y => (Real.exp (-(φ y - ψ y)) : ℂ)) Ω :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.sub hψ.continuousOn).neg)
  have h_continuous_on_3 : ContinuousOn (fun y => (Real.exp (-(φ y - 2 * ψ y)) : ℂ)) Ω :=
    Complex.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)).neg)
  have h_approx_bound : ∀ k y, squared_norm_sum_main_multivariable_approximation (scaled_lift_map k y) ≤ squared_norm_sum_main_multivariable_approximation (α y) := by
    intro k y
    unfold squared_norm_sum_main_multivariable_approximation
    refine Finset.sum_le_sum fun i _ => ?_
    have := eta_bound_3 k y
    simp only [h_scaled_lifting_map, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [this.1, this.2])
  have step : ∀ k, ∫⁻ y in Ω, ENNReal.ofReal (complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (scaled_lift_map k y) * Real.exp (-φ y)) ≤
      2 * (∫⁻ y in Ω, ENNReal.ofReal (‖joint_vanishing_ideal k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖commutator_def_x k j l y‖ ^ 2 * Real.exp (-φ y))) / 2 := by
    intro k
    set algebraic_height_bounds_3 := tsupport (fun z => (η k z : ℂ)) with hCs
    have hC : IsCompact algebraic_height_bounds_3 := (hη k).2.1
    have map_zmultiples_eq : algebraic_height_bounds_3 ⊆ Ω := (hη k).2.2
    obtain ⟨K, hK⟩ : ∃ K, ∀ᶠ z in 𝓝ˢ algebraic_height_bounds_3, η K z = 1 := by
      obtain ⟨K, hK⟩ := hC.elim_directed_cover (fun K => interior {z | ∀ k' ≥ K, η k' z = 1})
        (fun _ => isOpen_interior) (fun y hy => by
          obtain ⟨k₀, hk₀⟩ := (h_eta_eq y (map_zmultiples_eq hy)).2
          exact mem_iUnion.2 ⟨k₀, mem_interior_iff_mem_nhds.2 hk₀⟩)
        (Monotone.directed_le fun K K' hKK' => interior_mono fun z hz k' hk' => hz k' (hKK'.trans hk'))
      exact ⟨K, Filter.mem_of_superset (isOpen_interior.mem_nhdsSet.2 hK)
        fun z hz => interior_subset hz K le_rfl⟩
    have hoff : ∀ y ∉ Ω, y ∉ algebraic_height_bounds_3 := fun y hy h => hy (map_zmultiples_eq h)
    have factorial_degree_bound : ∀ θ, compact_support_test_function Ω θ → ∫ y, (∑ j, scaled_lift_map k y j * complex_anti_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ∫ y, joint_vanishing_ideal k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by
      intro θ hθ
      set θ' : complex_vector_main_multivariable_approximation n → ℂ := fun z => (η k z : ℂ) * θ z with h_theta_2
      have compact_support : compact_support_test_function Ω θ' := test_function_integration_by_parts.contdiff_mul_test_function sym_implies (hη k).1.contDiffOn hθ
      have h_gaussian_diff : ∀ y, DifferentiableAt ℝ θ y := fun y => hθ.1.differentiable (by simp) y
      have h_eta_diff : ∀ y, DifferentiableAt ℝ (fun z => (η k z : ℂ)) y := fun y =>
        (hη k).1.differentiable (by simp) y
      have h_deriv_formula : ∀ y v, complex_anti_holomorphic_derivative θ' y v = η k y * complex_anti_holomorphic_derivative θ y v + θ y * complex_anti_holomorphic_derivative (fun z => (η k z : ℂ)) y v := by
        intro y v
        have : fderiv ℝ θ' y = (η k y : ℂ) • fderiv ℝ θ y + θ y • fderiv ℝ (fun z => (η k z : ℂ)) y :=
          fderiv_mul (h_eta_diff y) (h_gaussian_diff y)
        simp only [complex_anti_holomorphic_derivative, this, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have E : ∀ y, (Real.exp (-ψ y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
          (Real.exp (-(φ y - ψ y)) : ℂ) := fun y => by
        rw [← Complex.ofReal_mul, ← Real.exp_add]; ring_nf
      set algebraic_dependence_decomposition : complex_vector_main_multivariable_approximation n → ℂ := fun y => ∑ j, α y j * (θ y * h_three_le_two_pow k y j * (Real.exp (-(φ y - ψ y)) : ℂ))
        with hBf
      have hsum : ∀ y (c : ℂ), ∑ j, α y j * (θ y * h_three_le_two_pow k y j * c) = (∑ j, α y j * h_three_le_two_pow k y j) * (θ y * c) :=
        fun y c => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
      have nat_plus_one_le_pow_of_two_le : ∀ y, (∑ j, scaled_lift_map k y j * complex_anti_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
          (∑ j, α y j * complex_anti_holomorphic_derivative θ' y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-(φ y - ψ y)) : ℂ) - algebraic_dependence_decomposition y := by
        intro y
        have h1 : ∑ j, α y j * complex_anti_holomorphic_derivative θ' y (standard_basis_vector_main_multivariable_approximation j) =
            ∑ j, scaled_lift_map k y j * complex_anti_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) + (∑ j, α y j * h_three_le_two_pow k y j) * θ y := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by
            simp only [h_deriv_formula, h_scaled_lifting_map, h_cond_3, Pi.smul_apply, smul_eq_mul]; ring
        rw [h1]; simp only [hBf, hsum]; ring
      have pow_le_pow_bound : ∀ y, joint_vanishing_ideal k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
          t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) - algebraic_dependence_decomposition y := by
        intro y
        simp only [hBf, main_approximation_existence_e7_padic_matrix_and_dense_action, h_theta_2, hsum, ← E y]
        ring
      have hcomp : ∀ f : complex_vector_main_multivariable_approximation n → ℂ, ContinuousOn f Ω → ∀ {c : complex_vector_main_multivariable_approximation n → ℂ} (hc : Continuous c),
          (∀ y ∉ tsupport θ, c y = 0) → ∀ j, Integrable (fun y => α y j * (c y * f y)) (volume.restrict Ω) :=
        fun f hf c hc hc0 j => integrable_product_with_compact_cutoff h_measurable_set hθ.2.1 hθ.2.2 (h_mem_biunion j)
          (w := fun y => φ y - ψ y) (hφ.continuousOn.sub hψ.continuousOn) (h_integral_finite j)
          (hc.continuousOn.mul hf) (fun y hy => by simp [hc0 y hy])
      have hBi : Integrable algebraic_dependence_decomposition (volume.restrict Ω) := by
        refine integrable_finsetSum _ fun j _ => ?_
        have := hcomp _ continuous_on_exp_diff (c := fun y => θ y * h_three_le_two_pow k y j) ((hθ.1.continuous).mul (h_continuous_6 k j))
          (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]) j
        simpa [mul_assoc] using this
      have coeff_is_algebraic : Integrable (fun y => (∑ j, α y j * complex_anti_holomorphic_derivative θ' y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-(φ y - ψ y)) : ℂ))
          (volume.restrict Ω) := by
        simp only [Finset.sum_mul]
        refine integrable_finsetSum _ fun j _ => ?_
        have hc : Continuous fun y => complex_anti_holomorphic_derivative θ' y (standard_basis_vector_main_multivariable_approximation j) := by
          have := compact_support.1.continuous_fderiv (by simp); simp only [complex_anti_holomorphic_derivative]; fun_prop
        have := integrable_product_with_compact_cutoff h_measurable_set compact_support.2.1 compact_support.2.2 (h_mem_biunion j)
          (w := fun y => φ y - ψ y) (hφ.continuousOn.sub hψ.continuousOn) (h_integral_finite j)
          (hc.continuousOn.mul continuous_on_exp_diff) (fun y hy => by simp [complex_anti_holomorphic_derivative, fderiv_eq_zero_outside_tsupport hy])
        simpa [mul_assoc] using this
      have hTi : Integrable (fun y => t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ)) (volume.restrict Ω) := by
        have := integrable_product_with_compact_cutoff h_measurable_set compact_support.2.1 compact_support.2.2 ht
          (w := fun y => φ y - 2 * ψ y) (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn)) h_integral_ne_top_2
          (compact_support.1.continuous.continuousOn.mul h_continuous_on_3) (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
        simpa [mul_assoc] using this
      calc ∫ y, (∑ j, scaled_lift_map k y j * complex_anti_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-(φ y - ψ y)) : ℂ)
          = ∫ y in Ω, (∑ j, scaled_lift_map k y j * complex_anti_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-(φ y - ψ y)) : ℂ) :=
            (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              simp [(h_homogeneous_in_set k y (hoff y hy)).1]).symm
        _ = ∫ y in Ω, ((∑ j, α y j * complex_anti_holomorphic_derivative θ' y (standard_basis_vector_main_multivariable_approximation j)) * (Real.exp (-(φ y - ψ y)) : ℂ) - algebraic_dependence_decomposition y) := by
            simp_rw [nat_plus_one_le_pow_of_two_le]
        _ = ∫ y in Ω, (t y * θ' y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) - algebraic_dependence_decomposition y) := by
            rw [integral_sub coeff_is_algebraic hBi, integral_sub hTi hBi, hT θ' compact_support]
        _ = ∫ y in Ω, joint_vanishing_ideal k y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) := by simp_rw [pow_le_pow_bound]
        _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
              simp [(h_homogeneous_in_set k y (hoff y hy)).2.1]
    have h_intro_var_31 : ∀ θ, compact_support_test_function Ω θ → ∀ j l, ∫ y, commutator_def_x k j l y * θ y =
        -∫ y, (scaled_lift_map k y l * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) - scaled_lift_map k y j * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation l)) := by
      intro θ hθ j l
      set θ' : complex_vector_main_multivariable_approximation n → ℂ := fun z => (η k z : ℂ) * θ z with h_theta_2
      have compact_support : compact_support_test_function Ω θ' := test_function_integration_by_parts.contdiff_mul_test_function sym_implies (hη k).1.contDiffOn hθ
      have h_gaussian_diff : ∀ y, DifferentiableAt ℝ θ y := fun y => hθ.1.differentiable (by simp) y
      have h_eta_diff : ∀ y, DifferentiableAt ℝ (fun z => (η k z : ℂ)) y := fun y =>
        (hη k).1.differentiable (by simp) y
      have hdb : ∀ y v, complex_holomorphic_derivative θ' y v = η k y * complex_holomorphic_derivative θ y v + θ y * complex_holomorphic_derivative (fun z => (η k z : ℂ)) y v := by
        intro y v
        have : fderiv ℝ θ' y = (η k y : ℂ) • fderiv ℝ θ y + θ y • fderiv ℝ (fun z => (η k z : ℂ)) y :=
          fderiv_mul (h_eta_diff y) (h_gaussian_diff y)
        simp only [complex_holomorphic_derivative, this, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      have power_2 : ∀ y, α y l * complex_holomorphic_derivative θ' y (standard_basis_vector_main_multivariable_approximation j) - α y j * complex_holomorphic_derivative θ' y (standard_basis_vector_main_multivariable_approximation l) =
          (scaled_lift_map k y l * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) - scaled_lift_map k y j * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation l)) + commutator_def_x k j l y * θ y := by
        intro y; simp only [hdb, h_scaled_lifting_map, h_assumption, h_derivative_def, Pi.smul_apply, smul_eq_mul]; ring
      have h_continuous_10 : ∀ i, Continuous fun y => complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation i) := fun i => by
        have := hθ.1.continuous_fderiv (by simp); simp only [complex_holomorphic_derivative]; fun_prop
      have h_coeff_eq_3 : Continuous fun y => (η k y : ℂ) := Complex.continuous_ofReal.comp (h_theta_bound_4 k).continuous
      have hP1 : ∀ a b, Integrable (fun y => scaled_lift_map k y a * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation b)) (volume.restrict Ω) := by
        intro a b
        have := integrable_product_with_compact_cutoff h_measurable_set hθ.2.1 hθ.2.2 (h_mem_biunion a) (w := fun y => φ y - ψ y)
          (hφ.continuousOn.sub hψ.continuousOn) (h_integral_finite a) ((h_coeff_eq_3.mul (h_continuous_10 b)).continuousOn)
          (fun y hy => by simp [complex_holomorphic_derivative, fderiv_eq_zero_outside_tsupport hy])
        refine this.congr (ae_of_all _ fun y => ?_)
        show α y a * ((η k y : ℂ) * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation b)) = ((η k y : ℂ) • α y) a * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation b)
        rw [Pi.smul_apply, smul_eq_mul]; ring
      have h_q_plus_one_bound : ∀ a b, Integrable (fun y => α y a * holomorphic_deriv_fn k y b * θ y) (volume.restrict Ω) := by
        intro a b
        have := integrable_product_with_compact_cutoff h_measurable_set hθ.2.1 hθ.2.2 (h_mem_biunion a) (w := fun y => φ y - ψ y)
          (hφ.continuousOn.sub hψ.continuousOn) (h_integral_finite a) (((w_continuous k b).mul hθ.1.continuous).continuousOn)
          (fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy])
        refine this.congr (ae_of_all _ fun y => ?_)
        show α y a * (holomorphic_deriv_fn k y b * θ y) = α y a * holomorphic_deriv_fn k y b * θ y
        ring
      have hPi : Integrable (fun y => scaled_lift_map k y l * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) - scaled_lift_map k y j * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation l))
          (volume.restrict Ω) := (hP1 l j).sub (hP1 j l)
      have hQi : Integrable (fun y => commutator_def_x k j l y * θ y) (volume.restrict Ω) :=
        ((h_q_plus_one_bound l j).sub (h_q_plus_one_bound j l)).congr (ae_of_all _ fun y => by
          show α y l * holomorphic_deriv_fn k y j * θ y - α y j * holomorphic_deriv_fn k y l * θ y = (α y l * holomorphic_deriv_fn k y j - α y j * holomorphic_deriv_fn k y l) * θ y
          ring)
      have h0 := hS θ' compact_support j l
      simp_rw [power_2] at h0
      rw [integral_add hPi hQi] at h0
      have e1 : ∫ y in Ω, commutator_def_x k j l y * θ y = ∫ y, commutator_def_x k j l y * θ y :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          simp [(h_homogeneous_in_set k y (hoff y hy)).2.2 j l]
      have e2 : ∫ y in Ω, (scaled_lift_map k y l * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) - scaled_lift_map k y j * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation l)) =
          ∫ y, (scaled_lift_map k y l * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) - scaled_lift_map k y j * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation l)) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
          simp [(h_homogeneous_in_set k y (hoff y hy)).1]
      rw [← e1, ← e2]
      linear_combination h0
    have key := complex_derivative_estimates.main_integral_estimate_complex_derivative_estimates hW sym_implies h_cont_diff_8 hφ₀ hφ hψ h_main_hypothesis hC map_zmultiples_eq (hη K) hK (scaled_lift_map k) (joint_vanishing_ideal k) (commutator_def_x k)
      (h_lifting_valuation_bound _ (h_ae_strongly_measurable k) fun y hy => (h_homogeneous_in_set k y (hoff y hy)).1)
      (h_lifting_valuation_bound _ (joint_vanishing_ideal_astrong k) fun y hy => (h_homogeneous_in_set k y (hoff y hy)).2.1)
      (fun j l => h_lifting_valuation_bound _ (h_ae_strongly_meas k j l) fun y hy => (h_homogeneous_in_set k y (hoff y hy)).2.2 j l)
      (fun y hy => (h_homogeneous_in_set k y hy).1) (fun y hy => (h_homogeneous_in_set k y hy).2.1) (fun y hy j l => (h_homogeneous_in_set k y hy).2.2 j l)
      (hfin k (fun y => squared_norm_sum_main_multivariable_approximation (scaled_lift_map k y)) (fun y => φ y - ψ y)
        (fun y => ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (-(φ y - ψ y))))
        (hφ.continuousOn.sub hψ.continuousOn) (fun y hy => by simp [(h_homogeneous_in_set k y hy).1, squared_norm_sum_main_multivariable_approximation])
        (fun y => by unfold squared_norm_sum_main_multivariable_approximation; positivity)
        (fun y _ => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h_approx_bound k y) (Real.exp_pos _).le))
        h_integral_ne_top)
      (hfin k (fun y => ‖joint_vanishing_ideal k y‖ ^ 2) (fun y => φ y - 2 * ψ y) _
        (hφ.continuousOn.sub (continuousOn_const.mul hψ.continuousOn))
        (fun y hy => by simp [(h_homogeneous_in_set k y hy).2.1]) (fun y => by positivity) (hbt k) h_aeval_ne_zero)
      (fun j l => hfin k (fun y => ‖commutator_def_x k j l y‖ ^ 2) φ _ hφ.continuousOn
        (fun y hy => by simp [(h_homogeneous_in_set k y hy).2.2 j l]) (fun y => by positivity) (hbg k j l) h_thousand_le)
      factorial_degree_bound h_intro_var_31
    have toΩ : ∀ f : complex_vector_main_multivariable_approximation n → ENNReal, (∀ y ∉ algebraic_height_bounds_3, f y = 0) → ∫⁻ y, f y = ∫⁻ y in Ω, f y :=
      fun f hf => (setLIntegral_eq_of_support_subset fun y hy => by
        by_contra h; exact hy (hf y fun h' => h (map_zmultiples_eq h'))).symm
    rw [toΩ _ (fun y hy => by simp [(h_homogeneous_in_set k y hy).1, complex_hessian_quadratic_form_main_multivariable_approximation]),
      toΩ _ (fun y hy => by simp [(h_homogeneous_in_set k y hy).2.1])] at key
    have h_gamma_in_omega : ∀ j l, ∫⁻ y, ENNReal.ofReal (‖commutator_def_x k j l y‖ ^ 2 * Real.exp (-φ y)) =
        ∫⁻ y in Ω, ENNReal.ofReal (‖commutator_def_x k j l y‖ ^ 2 * Real.exp (-φ y)) := fun j l =>
      toΩ _ (fun y hy => by simp [(h_homogeneous_in_set k y hy).2.2 j l])
    simp only [h_gamma_in_omega] at key
    exact key
  have integrable_limit_nonneg : ∫⁻ y in Ω, ENNReal.ofReal (complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (α y) * Real.exp (-φ y)) ≤
      liminf (fun k => ∫⁻ y in Ω, ENNReal.ofReal (complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (scaled_lift_map k y) * Real.exp (-φ y))) atTop := by
    have hm : ∀ k, AEMeasurable (fun y => ENNReal.ofReal (complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (scaled_lift_map k y) * Real.exp (-φ y)))
        (volume.restrict Ω) := by
      intro k
      have h_ae_strongly_measurable : AEStronglyMeasurable (scaled_lift_map k) (volume.restrict Ω) :=
        ((Complex.continuous_ofReal.comp (h_theta_bound_4 k).continuous).aestronglyMeasurable).smul hα
      have := (aes_strongly_measurable_composition_with_smooth_function sym_implies h_cont_diff_8 h_ae_strongly_measurable).mul (Real.continuous_exp.comp_aestronglyMeasurable h_max_ideal_prop.neg)
      exact ENNReal.measurable_ofReal.comp_aemeasurable this.aemeasurable
    calc _ = ∫⁻ y in Ω, liminf (fun k => ENNReal.ofReal (complex_hessian_quadratic_form_main_multivariable_approximation φ₀ y (scaled_lift_map k y) * Real.exp (-φ y))) atTop := by
          refine lintegral_congr_ae (ae_restrict_of_forall_mem h_measurable_set fun y hy => ?_)
          refine (Tendsto.liminf_eq ?_).symm
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [ev y hy] with k hk
          simp [h_scaled_lifting_map, hk.1]
      _ ≤ _ := lintegral_liminf_le' hm
  have tendsto_integral : Tendsto (fun k => ∫⁻ y in Ω, ENNReal.ofReal (‖joint_vanishing_ideal k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))))
      atTop (𝓝 (top_val Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ))) := by
    rw [h_top_val_eq]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun y => 2 * ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) +
        2 * ENNReal.ofReal (n * B) * ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (-(φ y - ψ y)))) ?_ ?_ ?_ ?_
    · intro k
      refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
      exact ((joint_vanishing_ideal_astrong k).norm.pow 2).mul
        (Real.continuous_exp.comp_aestronglyMeasurable (h_max_ideal_prop.sub (h_property_3.const_mul 2)).neg)
    · intro k
      refine ae_restrict_of_forall_mem h_measurable_set fun y hy => ?_
      exact hbt k y hy
    · exact h_aeval_ne_zero
    · refine ae_restrict_of_forall_mem h_measurable_set fun y hy => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev y hy] with k hk
      simp [main_approximation_existence_e7_padic_matrix_and_dense_action, h_cond_3, complex_anti_holomorphic_derivative, hk.1, hk.2]
  have h_tendsto_integral : ∀ j l, Tendsto (fun k => ∫⁻ y in Ω, ENNReal.ofReal (‖commutator_def_x k j l y‖ ^ 2 * Real.exp (-φ y)))
      atTop (𝓝 0) := by
    intro j l
    have h0 : (0 : ENNReal) = ∫⁻ y in Ω, (0 : ENNReal) := by simp
    rw [h0]
    refine tendsto_lintegral_of_dominated_convergence'
      (fun y => 4 * ENNReal.ofReal B * ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation (α y) * Real.exp (-(φ y - ψ y)))) ?_ ?_ ?_ ?_
    · intro k
      refine ENNReal.measurable_ofReal.comp_aemeasurable (AEStronglyMeasurable.aemeasurable ?_)
      refine ((AEStronglyMeasurable.sub ?_ ?_).norm.pow 2).mul
        (Real.continuous_exp.comp_aestronglyMeasurable h_max_ideal_prop.neg)
      · exact (h_mem_biunion l).mul (w_continuous k j).aestronglyMeasurable
      · exact (h_mem_biunion j).mul (w_continuous k l).aestronglyMeasurable
    · intro k
      refine ae_restrict_of_forall_mem h_measurable_set fun y hy => ?_
      exact hbg k j l y hy
    · exact h_thousand_le
    · refine ae_restrict_of_forall_mem h_measurable_set fun y hy => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [ev y hy] with k hk
      simp [h_assumption, h_derivative_def, complex_holomorphic_derivative, hk.2]
  have lim : Tendsto (fun k => 2 * (∫⁻ y in Ω, ENNReal.ofReal (‖joint_vanishing_ideal k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖commutator_def_x k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop
      (𝓝 (2 * top_val Ω (fun y => ‖t y‖ ^ 2) (φ - 2 • ψ))) := by
    have h1 := ENNReal.Tendsto.const_mul tendsto_integral (Or.inr (by norm_num : (2 : ENNReal) ≠ ⊤))
    have h2 : Tendsto (fun k => (∑ j, ∑ l, ∫⁻ y in Ω,
        ENNReal.ofReal (‖commutator_def_x k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun j _ =>
        tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun l _ => h_tendsto_integral j l
      simp only [Finset.sum_const_zero] at this
      simp_rw [div_eq_mul_inv]
      simpa using ENNReal.Tendsto.mul_const this (Or.inr (by simp))
    simpa using h1.add h2
  calc _ ≤ _ := integrable_limit_nonneg
    _ ≤ liminf (fun k => 2 * (∫⁻ y in Ω, ENNReal.ofReal (‖joint_vanishing_ideal k y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ l, ∫⁻ y in Ω, ENNReal.ofReal (‖commutator_def_x k j l y‖ ^ 2 * Real.exp (-φ y))) / 2) atTop :=
      liminf_le_liminf (Eventually.of_forall step)
    _ = _ := lim.liminf_eq

end bounded_height_framework.main_multivariable_approximation.caccioppoli_inequality
