import Proofs.viscosity_solution_equiv
import Proofs.second_deriv_quadratic_defect
import Proofs.hermitian_quadratic_forms
import Proofs.smooth_matrix_operations

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation

open second_derivative_quadratic_defect hermitian_quadratic_forms matrix_smoothness

private theorem quadratic_form_triangle_bound {k : ℕ} (M : Fin k → Fin k → ℂ) (l : complex_vector_main_multivariable_approximation k) :
    |product_upper_set (Matrix.of M) l| ≤ (k : ℝ) ^ 2 * ‖l‖ ^ 2 * ‖M‖ := by
  unfold product_upper_set
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
  calc ‖∑ i, star (l i) * ∑ j, M i j * l j‖ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ‖l‖ * (‖M‖ * ‖l‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star, ← Finset.mul_sum]
        gcongr
        · exact norm_le_pi_norm l i
        · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [norm_mul]
          gcongr
          · exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
          · exact norm_le_pi_norm l j
    _ = (k : ℝ) ^ 2 * ‖l‖ ^ 2 * ‖M‖ := by simp [Finset.sum_const, Finset.card_univ]; ring

private theorem entry_bounded_by_norm {k : ℕ} (W : complex_vector_main_multivariable_approximation k) : ‖W‖ ^ 2 ≤ squared_norm_sum_main_multivariable_approximation W := by
  have h0 : 0 ≤ squared_norm_sum_main_multivariable_approximation W := Finset.sum_nonneg fun i _ => by positivity
  have h : ‖W‖ ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation W) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖W i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  calc ‖W‖ ^ 2 ≤ Real.sqrt (squared_norm_sum_main_multivariable_approximation W) ^ 2 := by gcongr
    _ = squared_norm_sum_main_multivariable_approximation W := Real.sq_sqrt h0

private theorem compact_positive_lower_bound_main_multivariable_approximation {α : Type*} [TopologicalSpace α] {K : Set α} {f : α → ℝ} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hpos : ∀ x ∈ K, 0 < f x) : ∃ m > 0, ∀ x ∈ K, m ≤ f x := by
  rcases K.eq_empty_or_nonempty with rfl | kernel_nonzero
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨x₀, hx₀, exists_orthogonal_nilpotent_element⟩ := hK.exists_isMinOn kernel_nonzero hf
    exact ⟨f x₀, hpos x₀ hx₀, fun x hx => exists_orthogonal_nilpotent_element hx⟩

private theorem quadratic_form_bounded_on_compact {N : ℕ} {S : Set (complex_vector_main_multivariable_approximation N)} (hS : IsCompact S) :
    ∃ D ≥ 0, ∀ s ∈ S, squared_norm_sum_main_multivariable_approximation s ≤ D := by
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (smooth_2 (n := 0)).continuous.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun s hs => ((le_abs_self _).trans (hC s hs)).trans (le_max_left _ _)⟩

private theorem star_dot_self_eq_quadratic_form {k : ℕ} (x : complex_vector_main_multivariable_approximation k) : star x ⬝ᵥ x = (squared_norm_sum_main_multivariable_approximation x : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', squared_norm_sum_main_multivariable_approximation]
  push_cast
  rfl

private theorem dot_product_analytic {k : ℕ} (w : complex_vector_main_multivariable_approximation k) {f : ℂ → complex_vector_main_multivariable_approximation k} {z : ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (fun t => star w ⬝ᵥ f t) z := by
  simp only [dotProduct]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul (((ContinuousLinearMap.proj i : complex_vector_main_multivariable_approximation k →L[ℂ] ℂ).analyticAt _).comp hf)

private theorem has_deriv_at_dot_product {k : ℕ} (w : complex_vector_main_multivariable_approximation k) {f : ℂ → complex_vector_main_multivariable_approximation k} {f' : complex_vector_main_multivariable_approximation k} {z : ℂ}
    (hf : HasDerivAt f f' z) : HasDerivAt (fun t => star w ⬝ᵥ f t) (star w ⬝ᵥ f') z := by
  simp only [dotProduct]
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 hf i).const_mul _

private def real_part_mulvec_continuous_linear_map {k : ℕ} (l : complex_vector_main_multivariable_approximation k) : (Fin k → Fin k → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => product_upper_set (Matrix.of M) l
      map_add' := fun M M' => by
        simp only [product_upper_set]
        rw [show Matrix.of (M + M') = Matrix.of M + Matrix.of M' from rfl, Matrix.add_mulVec, dotProduct_add,
          Complex.add_re]
      map_smul' := fun r M => by
        simp only [product_upper_set, RingHom.id_apply]
        rw [show Matrix.of (r • M) = r • Matrix.of M from rfl]
        rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul] }

private theorem real_part_map_evaluation {k : ℕ} (l : complex_vector_main_multivariable_approximation k) (M : Fin k → Fin k → ℂ) :
    real_part_mulvec_continuous_linear_map l M = product_upper_set (Matrix.of M) l := rfl

private theorem real_part_map_operator_norm_bound {k : ℕ} (l : complex_vector_main_multivariable_approximation k) :
    ‖real_part_mulvec_continuous_linear_map l‖ ≤ (k : ℝ) ^ 2 * ‖l‖ ^ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M => by
    rw [Real.norm_eq_abs, real_part_map_evaluation]; exact quadratic_form_triangle_bound M l

private theorem log_inverse_quadratic_hessian_bound (hL : second_derivative_axioms) {N R : ℕ} {c : complex_vector_main_multivariable_approximation N → Fin R → Fin R → ℂ}
    {S : Set (complex_vector_main_multivariable_approximation N)} (hc : ContDiffOn ℝ ∞ c {0}ᶜ) (hS : IsCompact S) (h0 : (0 : complex_vector_main_multivariable_approximation N) ∉ S)
    (hpos : ∀ y ∈ S, (Matrix.of (c y)).PosDef) :
    ∃ M ≥ 0, ∀ s ∈ S, ∀ l : complex_vector_main_multivariable_approximation R, l ≠ 0 →
      ContDiffAt ℝ 2 (fun y => Real.log (product_upper_set (Matrix.of (c y))⁻¹ l)) s ∧
      ∀ W, complex_hessian_quadratic_form_main_multivariable_approximation (fun y => Real.log (product_upper_set (Matrix.of (c y))⁻¹ l)) s W ≤ M * squared_norm_sum_main_multivariable_approximation W := by
  classical
  let U : Set (complex_vector_main_multivariable_approximation N) := {0}ᶜ ∩ (fun y => (Matrix.of (c y)).det) ⁻¹' {0}ᶜ
  have hU : IsOpen U :=
    (cont_diff_matrix_det hc).continuousOn.isOpen_inter_preimage isOpen_compl_singleton isOpen_compl_singleton
  have hSU : S ⊆ U := fun y hy => ⟨fun h => h0 (h ▸ hy), (hpos y hy).det_pos.ne'⟩
  let integral_closure_level_bounds : complex_vector_main_multivariable_approximation N → Fin R → Fin R → ℂ := fun y i j => (Matrix.of (c y))⁻¹ i j
  have hD : ContDiffOn ℝ ∞ integral_closure_level_bounds U := cont_diff_matrix_inverse (hc.mono fun y hy => hy.1) fun y hy => hy.2
  have h_nonvanishing : ∀ y ∈ U, ContDiffAt ℝ ∞ integral_closure_level_bounds y := fun y hy => hD.contDiffAt (hU.mem_nhds hy)
  have local_cont_diff_congruence_2 : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ integral_closure_level_bounds) y) U :=
    (hD.fderiv_of_isOpen hU (m := 1) (by norm_cast)).continuousOn_fderiv_of_isOpen hU le_rfl
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (local_cont_diff_congruence_2.mono hSU)
  have hcont : ContinuousOn (fun p : complex_vector_main_multivariable_approximation N × complex_vector_main_multivariable_approximation R => product_upper_set (Matrix.of (integral_closure_level_bounds p.1)) p.2)
      (S ×ˢ sphere (0 : complex_vector_main_multivariable_approximation R) 1) := fun p hp =>
    (contdiff2_matrix_vec_dot (n := 0) (((h_nonvanishing p.1 (hSU hp.1)).of_le (by norm_cast)).comp p
      contDiffAt_fst) contDiffAt_snd).continuousAt.continuousWithinAt
  obtain ⟨m, hm, remainder_bound⟩ := compact_positive_lower_bound_main_multivariable_approximation (hS.prod (isCompact_sphere 0 1)) hcont fun p hp =>
    posDef_quadratic_form_positive (hpos p.1 hp.1).inv (by
      intro h; have := hp.2; rw [mem_sphere_zero_iff_norm, h, norm_zero] at this; exact zero_ne_one this)
  have ideal_restriction_norm_bound : ∀ s ∈ S, ∀ l : complex_vector_main_multivariable_approximation R, l ≠ 0 → m * ‖l‖ ^ 2 ≤ product_upper_set (Matrix.of (integral_closure_level_bounds s)) l := by
    intro s hs l hl
    have hn : 0 < ‖l‖ := norm_pos_iff.2 hl
    have hu : ((‖l‖⁻¹ : ℝ) : ℂ) • l ∈ sphere (0 : complex_vector_main_multivariable_approximation R) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hn), inv_mul_cancel₀ hn.ne']
    have hl' : l = ((‖l‖ : ℝ) : ℂ) • ((‖l‖⁻¹ : ℝ) : ℂ) • l := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hn.ne', Complex.ofReal_one, one_smul]
    have := remainder_bound (s, _) ⟨hs, hu⟩
    rw [hl', hermitian_form_scalar_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn, ← hl']
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  refine ⟨(R : ℝ) ^ 2 * max B 0 / m, by positivity, fun s hs l hl => ?_⟩
  let p : complex_vector_main_multivariable_approximation N → ℝ := fun y => real_part_mulvec_continuous_linear_map l (integral_closure_level_bounds y)
  have hDs : ContDiffAt ℝ 2 integral_closure_level_bounds s := (h_nonvanishing s (hSU hs)).of_le (by norm_cast)
  have hp2 : ContDiffAt ℝ 2 p s := (real_part_mulvec_continuous_linear_map l).contDiff.contDiffAt.comp s hDs
  have hps : 0 < p s := posDef_quadratic_form_positive (hpos s hs).inv hl
  have nonvanishing_log_representation : ContDiffAt ℝ 2 Real.log (p s) := Real.contDiffAt_log.2 hps.ne'
  refine ⟨nonvanishing_log_representation.comp s hp2, fun W => ?_⟩
  have group_convolution_form := hL.2.2.1 (complex_vector_main_multivariable_approximation N) Real.log p s W hp2 nonvanishing_log_representation
  have h2 : deriv (deriv Real.log) (p s) = -((p s) ^ 2)⁻¹ := by
    rw [Real.deriv_log']; exact deriv_inv
  show complex_hessian_quadratic_form_main_multivariable_approximation (Real.log ∘ p) s W ≤ _
  rw [group_convolution_form, Real.deriv_log, h2]
  have h_pos_zero_two : complex_hessian_quadratic_form_main_multivariable_approximation p s W ≤ (R : ℝ) ^ 2 * ‖l‖ ^ 2 * max B 0 * ‖W‖ ^ 2 := by
    refine (le_abs_self _).trans ((second_deriv_composed_with_continuous_linear_map_bound (real_part_mulvec_continuous_linear_map l) hDs W).trans ?_)
    gcongr
    · exact real_part_map_operator_norm_bound l
    · exact (hB s hs).trans (le_max_left _ _)
  have hnl : 0 < ‖l‖ := norm_pos_iff.2 hl
  have low_bound_apply : m * ‖l‖ ^ 2 ≤ p s := ideal_restriction_norm_bound s hs l hl
  have hW := entry_bounded_by_norm W
  have hneg : -((p s) ^ 2)⁻¹ * ‖complex_anti_holomorphic_derivative (fun z => (p z : ℂ)) s W‖ ^ 2 ≤ 0 := by
    have : 0 ≤ ((p s) ^ 2)⁻¹ * ‖complex_anti_holomorphic_derivative (fun z => (p z : ℂ)) s W‖ ^ 2 := by positivity
    linarith
  have key : (p s)⁻¹ * complex_hessian_quadratic_form_main_multivariable_approximation p s W ≤ (R : ℝ) ^ 2 * max B 0 / m * ‖W‖ ^ 2 := by
    rw [inv_mul_le_iff₀ hps]
    refine h_pos_zero_two.trans ?_
    have : (R : ℝ) ^ 2 * ‖l‖ ^ 2 * max B 0 * ‖W‖ ^ 2 = (m * ‖l‖ ^ 2) * ((R : ℝ) ^ 2 * max B 0 / m * ‖W‖ ^ 2) := by
      field_simp
    rw [this]
    gcongr
  have omega1_relation : 0 ≤ (R : ℝ) ^ 2 * max B 0 / m := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hW omega1_relation]

private theorem log_quadratic_analytic_lower_bound (hL : second_derivative_axioms) (hG : weight_bound_properties) {N R : ℕ}
    {c : complex_vector_main_multivariable_approximation N → Fin R → Fin R → ℂ} {S : Set (complex_vector_main_multivariable_approximation N)} (hc : ContDiffOn ℝ ∞ c {0}ᶜ)
    (hhom : ∀ (a : ℂ) y, a ≠ 0 → c (a • y) = c y) (hS : IsCompact S) (h0 : (0 : complex_vector_main_multivariable_approximation N) ∉ S)
    (hpos : ∀ y ∈ S, (Matrix.of (c y)).PosDef) (is_K : ∀ y, (Matrix.of (c y)).IsHermitian) :
    ∃ b ≥ 0, ∀ (X : ℂ → complex_vector_main_multivariable_approximation N) (η : ℂ → complex_vector_main_multivariable_approximation R) (z : ℂ), AnalyticAt ℂ X z → AnalyticAt ℂ η z →
      η z ≠ 0 → (∃ a : ℂ, a • X z ∈ S) →
        -b * normalized_schur_complement (X z) (deriv X z) ≤ complex_hessian_quadratic_form_main_multivariable_approximation (fun t => Real.log (product_upper_set (Matrix.of (c (X t))) (η t))) z 1 := by
  classical
  obtain ⟨M, omega1_relation, hM⟩ := log_inverse_quadratic_hessian_bound hL hc hS h0 hpos
  obtain ⟨hensel_lift_main, h_coeff_zero, h_sum_le_height⟩ := quadratic_form_bounded_on_compact hS
  refine ⟨M * hensel_lift_main, mul_nonneg omega1_relation h_coeff_zero, fun X η z hX hη h_eta_minus_inv_ne_zero ⟨a, ha⟩ => ?_⟩
  have ha0 : a ≠ 0 := by rintro rfl; exact h0 (by simpa using ha)
  have hx₀ : X z ≠ 0 := by intro h; exact h0 (by simpa [h] using ha)
  have hcs : c (a • X z) = c (X z) := hhom a (X z) ha0
  have hnpos : 0 < squared_norm_sum_main_multivariable_approximation (X z) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx₀
    exact Finset.sum_pos' (fun i _ => by positivity) ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.2 (by simpa using hi)) 2⟩
  have hnx : (squared_norm_sum_main_multivariable_approximation (X z) : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
  set κ : ℂ := star (X z) ⬝ᵥ deriv X z / (squared_norm_sum_main_multivariable_approximation (X z) : ℂ) with hκ
  let φ : ℂ → ℂ := fun t => star (X z) ⬝ᵥ X t / (squared_norm_sum_main_multivariable_approximation (X z) : ℂ)
  have h_phi_prop_2 : φ z = 1 := by simp only [φ, star_dot_self_eq_quadratic_form]; exact div_self hnx
  have hφ : AnalyticAt ℂ φ z := (dot_product_analytic _ hX).div analyticAt_const hnx
  let Y : ℂ → complex_vector_main_multivariable_approximation N := fun t => (a / φ t) • X t
  have hY : AnalyticAt ℂ Y z := (analyticAt_const.div hφ (by rw [h_phi_prop_2]; exact one_ne_zero)).smul hX
  have yz_snd_ne_zero : Y z = a • X z := by simp only [Y, h_phi_prop_2, div_one]
  have h_phi_4 : HasDerivAt φ κ z := (has_deriv_at_dot_product _ hX.differentiableAt.hasDerivAt).div_const _
  have factorial_divisibility_preservation : HasDerivAt (fun t => a / φ t) (-(a * κ)) z := by
    have := (h_phi_4.inv (by rw [h_phi_prop_2]; exact one_ne_zero)).const_mul a
    simp only [div_eq_mul_inv]
    convert this using 1
    rw [h_phi_prop_2]; ring
  have h_diff_at_5 : deriv Y z = a • (deriv X z - κ • X z) := by
    refine (factorial_divisibility_preservation.smul hX.differentiableAt.hasDerivAt).deriv.trans ?_
    rw [h_phi_prop_2, div_one, smul_sub, smul_smul, neg_smul, sub_eq_add_neg]
  have h_norm_sum_eq : squared_norm_sum_main_multivariable_approximation (deriv Y z) = squared_norm_sum_main_multivariable_approximation (a • X z) * normalized_schur_complement (X z) (deriv X z) := by
    rw [h_diff_at_5]; exact gram_schmidt_inner_product_identity hx₀ _ a
  set s := a • X z with hs
  set C₀ := Matrix.of (c s) with h_c0_def
  have hC₀ : C₀.PosDef := hpos s ha
  set ℓ := C₀ *ᵥ η z with h_lift_sum
  set q₀ := product_upper_set C₀ (η z) with q0_def
  have hq₀ : 0 < q₀ := posDef_quadratic_form_positive hC₀ h_eta_minus_inv_ne_zero
  have h_inner_product_2 : star ℓ ⬝ᵥ η z = (q₀ : ℂ) := hermitian_matrix_symmetric_inner hC₀.isHermitian _
  have hℓ : ℓ ≠ 0 := by
    intro h
    have h' := h_inner_product_2
    rw [h, star_zero, zero_dotProduct] at h'
    exact hq₀.ne' (by exact_mod_cast h'.symm)
  have product_eq_q : product_upper_set C₀⁻¹ ℓ = q₀ := quadratic_form_inverse_identity hC₀ _
  obtain ⟨hK2, h_val_equiv⟩ := hM s ha ℓ hℓ
  set K : complex_vector_main_multivariable_approximation N → ℝ := fun y => Real.log (product_upper_set (Matrix.of (c y))⁻¹ ℓ) with hK
  let L : ℂ → complex_vector_main_multivariable_approximation 1 := fun t _ => star ℓ ⬝ᵥ η t
  have h_norm_sq_eq : ∀ t, squared_norm_sum_main_multivariable_approximation (L t) = ‖star ℓ ⬝ᵥ η t‖ ^ 2 := fun t => by simp [squared_norm_sum_main_multivariable_approximation, L]
  have h_dot_product_analytic : AnalyticAt ℂ (fun t => star ℓ ⬝ᵥ η t) z := dot_product_analytic _ hη
  have h_analytic_on_ball_2 : AnalyticAt ℂ L z := analyticAt_pi_iff.2 fun _ => h_dot_product_analytic
  have ps_eq_z : L z ≠ 0 := by
    intro h
    have := congrFun h 0
    simp only [L, h_inner_product_2, Pi.zero_apply] at this
    exact hq₀.ne' (by exact_mod_cast this)
  have squared_norm_sum_ne_zero : squared_norm_sum_main_multivariable_approximation (L z) ≠ 0 := by rw [h_norm_sq_eq, h_inner_product_2]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 (by exact_mod_cast hq₀.ne'))
  have hX2 : ContDiffAt ℝ 2 X z := hX.contDiffAt.restrict_scalars ℝ
  have h_lift_solution : ContDiffAt ℝ 2 η z := hη.contDiffAt.restrict_scalars ℝ
  have h_bound_plus_kappa : ContDiffAt ℝ 2 Y z := hY.contDiffAt.restrict_scalars ℝ
  have hL2 : ContDiffAt ℝ 2 L z := h_analytic_on_ball_2.contDiffAt.restrict_scalars ℝ
  have c_le_x : ContDiffAt ℝ 2 (fun t => c (X t)) z :=
    ((hc.contDiffAt (isOpen_compl_singleton.mem_nhds hx₀)).of_le (by norm_cast)).comp z hX2
  have norm_inv_two_rat_le_one := contdiff2_matrix_vec_dot c_le_x h_lift_solution
  have u_ne_zero_2 : product_upper_set (Matrix.of (c (X z))) (η z) = q₀ := by rw [q0_def, h_c0_def, hcs]
  have hu2 : ContDiffAt ℝ 2 (fun t => Real.log (product_upper_set (Matrix.of (c (X t))) (η t))) z :=
    (Real.contDiffAt_log.2 (by rw [u_ne_zero_2]; exact hq₀.ne')).comp z norm_inv_two_rat_le_one
  have h_cont_diff_at_3 : ContDiffAt ℝ 2 (fun w : complex_vector_main_multivariable_approximation 1 => Real.log (squared_norm_sum_main_multivariable_approximation w)) (L z) :=
    (Real.contDiffAt_log.2 squared_norm_sum_ne_zero).comp _ smooth_2.contDiffAt
  have hv₁ : ContDiffAt ℝ 2 (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (L t))) z := h_cont_diff_at_3.comp z hL2
  have sub_ideal : ContDiffAt ℝ 2 K (Y z) := by rw [yz_snd_ne_zero]; exact hK2
  have h_canonical_choice : ContDiffAt ℝ 2 (fun t => K (Y t)) z := sub_ideal.comp z h_bound_plus_kappa
  have hessian_log_eq_zero : complex_hessian_quadratic_form_main_multivariable_approximation (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (L t))) z 1 = 0 := by
    have h := hL.2.1 ℂ (complex_vector_main_multivariable_approximation 1) (fun w => Real.log (squared_norm_sum_main_multivariable_approximation w)) L z 1 h_cont_diff_at_3 h_analytic_on_ball_2
    rw [show (fun t => Real.log (squared_norm_sum_main_multivariable_approximation (L t))) = (fun w : complex_vector_main_multivariable_approximation 1 => Real.log (squared_norm_sum_main_multivariable_approximation w)) ∘ L from rfl, h,
      (((hG 1 0).2 (L z) ps_eq_z).2 _).1, normalized_schur_complement_vanishes_dim_one]
  have h_hessian_eq : complex_hessian_quadratic_form_main_multivariable_approximation (fun t => K (Y t)) z 1 = complex_hessian_quadratic_form_main_multivariable_approximation K s (deriv Y z) := by
    have h := hL.2.1 ℂ (complex_vector_main_multivariable_approximation N) K Y z 1 sub_ideal hY
    rw [show (fun t => K (Y t)) = K ∘ Y from rfl, h, yz_snd_ne_zero, fderiv_apply_one_eq_deriv]
  have hsub := sub_linearity hv₁ h_canonical_choice 1
  beta_reduce at hsub
  have hPs : ∀ᶠ y in 𝓝 s, (Matrix.of (c y)).PosDef :=
    pos_def_locally_persistent (hc.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds
      (fun h => h0 (h ▸ ha)))) is_K hC₀
  have h_stabilizes_eventually : Tendsto Y (𝓝 z) (𝓝 s) := yz_snd_ne_zero ▸ hY.continuousAt
  have phi_injective_2 : ∀ᶠ t in 𝓝 z, φ t ≠ 0 := hφ.continuousAt.eventually_ne (by rw [h_phi_prop_2]; exact one_ne_zero)
  have h_det_ne_zero_3 : ∀ᶠ t in 𝓝 z, star ℓ ⬝ᵥ η t ≠ 0 :=
    h_dot_product_analytic.continuousAt.eventually_ne (by rw [h_inner_product_2]; exact_mod_cast hq₀.ne')
  have hle : ∀ᶠ t in 𝓝 z, Real.log (squared_norm_sum_main_multivariable_approximation (L t)) - K (Y t) ≤
      Real.log (product_upper_set (Matrix.of (c (X t))) (η t)) := by
    filter_upwards [h_stabilizes_eventually.eventually hPs, phi_injective_2, h_det_ne_zero_3] with t h_bound_30 hφt hdt
    have hct : c (X t) = c (Y t) := (hhom (a / φ t) (X t) (div_ne_zero ha0 hφt)).symm
    have cauchy_schwarz := cauchy_schwarz_ineq h_bound_30 ℓ (η t)
    have h_16 : 0 < product_upper_set (Matrix.of (c (Y t)))⁻¹ ℓ := posDef_quadratic_form_positive h_bound_30.inv hℓ
    have hn : 0 < ‖star ℓ ⬝ᵥ η t‖ ^ 2 := by have := norm_pos_iff.2 hdt; positivity
    simp only [hK]
    rw [hct, h_norm_sq_eq, ← Real.log_div hn.ne' h_16.ne']
    exact Real.log_le_log (div_pos hn h_16) ((div_le_iff₀ h_16).2 cauchy_schwarz)
  have heq : Real.log (squared_norm_sum_main_multivariable_approximation (L z)) - K (Y z) = Real.log (product_upper_set (Matrix.of (c (X z))) (η z)) := by
    simp only [hK]
    rw [h_norm_sq_eq, h_inner_product_2, yz_snd_ne_zero, ← h_c0_def, product_eq_q, u_ne_zero_2, Complex.norm_real, Real.norm_of_nonneg hq₀.le,
      Real.log_pow]
    push_cast; ring
  have hcmp := second_deriv_comparison_inequality hu2 (hv₁.sub h_canonical_choice) hle heq 1
  have schur_complement_nonneg : 0 ≤ normalized_schur_complement (X z) (deriv X z) := (((hG N 0).2 (X z) hx₀).2 _).2.1
  have h_pow : squared_norm_sum_main_multivariable_approximation s ≤ hensel_lift_main := h_sum_le_height s ha
  have hKW := h_val_equiv (deriv Y z)
  rw [hsub, hessian_log_eq_zero, h_hessian_eq] at hcmp
  rw [h_norm_sum_eq] at hKW
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_pow omega1_relation) schur_complement_nonneg]

theorem final_main_theorem : hypothesis_chain_e_main_multivariable_approximation := by
  unfold hypothesis_chain_e_main_multivariable_approximation cone_positive_definite_log_bound
  intro hL hG N R c S hc hhom hS h0 hpos
  have hij : ∀ i j, ContDiffOn ℝ ∞ (fun y => c y i j) {0}ᶜ := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hc i) j
  obtain ⟨b, hb, b_bound⟩ := log_quadratic_analytic_lower_bound (c := fun y i j => (c y i j + star (c y j i)) / 2)
    hL hG (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ((hij i j).add (Complex.conjCLE.contDiff.comp_contDiffOn (hij j i))).div_const 2)
    (fun a y ha => by simp only [hhom a y ha]) hS h0
    (fun y hy => by
      convert hpos y hy using 2
      ext i j
      have := (hpos y hy).isHermitian.apply i j
      simp only [Matrix.of_apply] at this ⊢
      rw [this]; ring)
    (fun y => Matrix.IsHermitian.ext fun i j => by
      simp only [Matrix.of_apply, star_div₀, star_add, star_star, star_ofNat]; ring)
  refine ⟨b, hb, fun X η z hX hη h_eta_minus_inv_ne_zero h_step_cond => ?_⟩
  have hq : ∀ t, product_upper_set (Matrix.of fun i j => (c (X t) i j + star (c (X t) j i)) / 2) (η t) =
      product_upper_set (Matrix.of (c (X t))) (η t) := fun t => quadratic_form_hermitian_part _ _
  simpa only [hq] using b_bound X η z hX hη h_eta_minus_inv_ne_zero h_step_cond

end bounded_height_framework.main_multivariable_approximation
