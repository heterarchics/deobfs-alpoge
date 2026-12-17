import Proofs.vanishing_order_bump_functions

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

namespace bounded_height_framework.height_bound_conjectures_2.Core
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

private lemma cone_squared_norm_nonnegativity {n : ℕ} (ξ : complex_vector_main_multivariable_approximation n) : 0 ≤ squared_norm_sum_main_multivariable_approximation ξ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma weight_close_points_bound {n : ℕ} (ξ z : complex_vector_main_multivariable_approximation n) (h : ‖z - ξ‖ ≤ 1) :
    1 + squared_norm_sum_main_multivariable_approximation z ≤ (2 * n + 2) * (1 + squared_norm_sum_main_multivariable_approximation ξ) := by
  have hi : ∀ i, ‖z i‖ ^ 2 ≤ 2 * ‖ξ i‖ ^ 2 + 2 := by
    intro i
    have h1 : ‖z i - ξ i‖ ≤ 1 := by simpa using (norm_le_pi_norm (z - ξ) i).trans h
    have h2 : ‖z i‖ ≤ ‖ξ i‖ + 1 := by
      calc ‖z i‖ = ‖(z i - ξ i) + ξ i‖ := by rw [sub_add_cancel]
        _ ≤ ‖z i - ξ i‖ + ‖ξ i‖ := norm_add_le _ _
        _ ≤ ‖ξ i‖ + 1 := by linarith
    have h0 : 0 ≤ ‖z i‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖ξ i‖ - 1), mul_le_mul h2 h2 h0 (by positivity)]
  have hs : squared_norm_sum_main_multivariable_approximation z ≤ 2 * squared_norm_sum_main_multivariable_approximation ξ + 2 * n := by
    unfold squared_norm_sum_main_multivariable_approximation
    calc ∑ i, ‖z i‖ ^ 2 ≤ ∑ i, (2 * ‖ξ i‖ ^ 2 + 2) := Finset.sum_le_sum fun i _ => hi i
      _ = 2 * ∑ i, ‖ξ i‖ ^ 2 + 2 * n := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
        ring
  have h0 := cone_squared_norm_nonnegativity ξ
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

private lemma ball_volume_formula_holder_condition_and_growth {n : ℕ} (ξ : complex_vector_main_multivariable_approximation n) {r : ℝ} (hr : 0 < r) :
    volume (ball ξ r) = ENNReal.ofReal ((Real.pi * r ^ 2) ^ n) := by
  rw [volume_pi_ball ξ hr]
  simp only [Complex.volume_ball, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hr.le, mul_comm]
  congr 2
  rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

private lemma mean_value_inequality_analytic_approximation_and_vanishing (l : entropy_admissibility) {n : ℕ} {X : Type} [TopologicalSpace X] (U : structure_with_polynomial_data X n)
    (hU : U.valid_branch_chart) (F : X → ℂ) (hF : U.holomorphic_on_chart F) {x : X} (hx : x ∈ U.Ω) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hΔ : ∀ ζ ∈ ball (U.p x) r, MvPolynomial.eval ζ U.Δ ≠ 0) :
    ENNReal.ofReal (‖F x‖ ^ 2 * (Real.pi * r ^ 2) ^ n) ≤
      ENNReal.ofReal (((2 * n + 2) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x))) ^ (n + 1)) *
        U.top_val fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal ((1 + squared_norm_sum_main_multivariable_approximation (U.p z)) ^ (n + 1))⁻¹ := by
  obtain ⟨-, -, threshold_bound_2, -, -, -, -, -⟩ := l.lintegral_tsum_ite_eq_change_of_vars n X U hU
  obtain ⟨σ, hσ, hbij⟩ := threshold_bound_2 (ball (U.p x) r) isOpen_ball (convex_ball (U.p x) r) hΔ
  have hxf : x ∈ U.fiber_of_p (U.p x) := ⟨hx, rfl⟩
  obtain ⟨i, -, hi⟩ := (hbij (U.p x) (mem_ball_self hr)).surjOn hxf
  have hi' : σ i (U.p x) = x := hi
  have hd : DifferentiableOn ℂ (F ∘ σ i) (ball (U.p x) r) := hF _ _ (hσ i)
  have alg_hom_result := ((l.pole_instance.complex_analytic_subalgebra_discriminant_fiber_algebra n (ball (U.p x) r) isOpen_ball).1 (F ∘ σ i) hd).2 (U.p x) r hr subset_rfl
  simp only [Function.comp_apply, hi'] at alg_hom_result
  rw [ball_volume_formula_holder_condition_and_growth (U.p x) hr, ← ENNReal.ofReal_mul (sq_nonneg _)] at alg_hom_result
  refine alg_hom_result.trans ?_
  calc ∫⁻ z in ball (U.p x) r, ENNReal.ofReal (‖F (σ i z)‖ ^ 2)
      ≤ ∫⁻ z in ball (U.p x) r, ENNReal.ofReal (((2 * n + 2) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x))) ^ (n + 1)) *
          ∑' y : U.fiber_of_p z, ‖F y‖ₑ ^ 2 * ENNReal.ofReal ((1 + squared_norm_sum_main_multivariable_approximation (U.p y)) ^ (n + 1))⁻¹ := by
        refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
        have hz' := (hσ i).2.2 z hz
        have hle : (1 + squared_norm_sum_main_multivariable_approximation z) ^ (n + 1) ≤ ((2 * n + 2) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x))) ^ (n + 1) := by
          refine pow_le_pow_left₀ (by linarith [cone_squared_norm_nonnegativity z]) (weight_close_points_bound _ _ ?_) _
          rw [← dist_eq_norm]
          exact (mem_ball.1 hz).le.trans hr1
        have hpos : 0 < (1 + squared_norm_sum_main_multivariable_approximation z) ^ (n + 1) := by have := cone_squared_norm_nonnegativity z; positivity
        calc ENNReal.ofReal (‖F (σ i z)‖ ^ 2)
            = ENNReal.ofReal ((1 + squared_norm_sum_main_multivariable_approximation z) ^ (n + 1) * (‖F (σ i z)‖ ^ 2 * ((1 + squared_norm_sum_main_multivariable_approximation z) ^ (n + 1))⁻¹)) := by
              congr 1
              field_simp
          _ ≤ ENNReal.ofReal (((2 * n + 2) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x))) ^ (n + 1) *
                (‖F (σ i z)‖ ^ 2 * ((1 + squared_norm_sum_main_multivariable_approximation z) ^ (n + 1))⁻¹)) := by
              gcongr
          _ = ENNReal.ofReal (((2 * n + 2) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x))) ^ (n + 1)) *
                (‖F (σ i z)‖ₑ ^ 2 * ENNReal.ofReal ((1 + squared_norm_sum_main_multivariable_approximation (U.p (σ i z))) ^ (n + 1))⁻¹) := by
              rw [hz'.2, ENNReal.ofReal_mul (by have := cone_squared_norm_nonnegativity (U.p x); positivity),
                ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          _ ≤ _ := by
              gcongr
              exact ENNReal.le_tsum (f := fun y : U.fiber_of_p z =>
                ‖F y‖ₑ ^ 2 * ENNReal.ofReal ((1 + squared_norm_sum_main_multivariable_approximation (U.p y)) ^ (n + 1))⁻¹) ⟨σ i z, hz'.1, hz'.2⟩
    _ = ENNReal.ofReal (((2 * n + 2) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x))) ^ (n + 1)) *
          ∫⁻ z in ball (U.p x) r, ∑' y : U.fiber_of_p z, ‖F y‖ₑ ^ 2 * ENNReal.ofReal ((1 + squared_norm_sum_main_multivariable_approximation (U.p y)) ^ (n + 1))⁻¹ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        gcongr
        exact setLIntegral_le_lintegral _ _

theorem core_main_implication_chain_holds : core_main_implication_chain := by
  intro l e h_one_le_prod n Δ
  obtain ⟨C, hC⟩ := h_one_le_prod n
  obtain ⟨cg, hcg, sieve_nonzero_cond⟩ := e.distance_p1X_2L n Δ
  refine ⟨n + 1 + 2 * Δ.totalDegree * n, fun X _ U hU h_open_cover x₀ hx₀ => ?_⟩
  subst h_open_cover
  set D := U.Δ.totalDegree
  have h_ne_zero_right : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1
  obtain ⟨F, ⟨h_f_property_2, h_field_cond, top_val_bound⟩, spectrum_map_composition_2, hF0, -⟩ := hC X U (Fin 1) (fun _ _ => (1 : ℂ)) 0 hU
    (fun _ _ _ _ => differentiableOn_const 1) le_rfl x₀ hx₀ (by simp [le_sq_bound, squared_norm_sum_main_multivariable_approximation])
  have h_diff_determinant : ∀ z, U.integrand (fun (_ : Fin 1) (_ : X) => (1 : ℂ)) 0 (n + 1) z =
      ENNReal.ofReal ((1 + squared_norm_sum_main_multivariable_approximation (U.p z)) ^ (n + 1))⁻¹ := by
    intro z
    simp only [structure_with_polynomial_data.integrand, neg_zero, ENNReal.rpow_zero, one_mul]
  simp only [h_diff_determinant] at top_val_bound
  set M := (U.top_val fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal ((1 + squared_norm_sum_main_multivariable_approximation (U.p z)) ^ (n + 1))⁻¹).toReal
  have scaled_torsion_identity : (U.top_val fun z => ‖F z‖ₑ ^ 2 * ENNReal.ofReal ((1 + squared_norm_sum_main_multivariable_approximation (U.p z)) ^ (n + 1))⁻¹) = ENNReal.ofReal M :=
    (ENNReal.ofReal_toReal top_val_bound.ne).symm
  set a : ℂ := (MvPolynomial.eval (U.p x₀) U.Δ ^ n)⁻¹ with ha
  have hP : U.holomorphic_on_chart fun x => MvPolynomial.eval (U.p x) U.Δ := ((l.weakly_differentiable_of_norm_bounded n X U hU).1 U.Δ).1
  have h_quotient_eq_3 : 0 < (Real.pi * cg ^ 2) ^ n := by have := Real.pi_pos; positivity
  refine ⟨fun x => a * MvPolynomial.eval (U.p x) U.Δ ^ n * F x, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro O σ hσ
    exact (((hP O σ hσ).pow n).const_mul a).mul (h_f_property_2 O σ hσ)
  · intro x hx
    simp [h_field_cond x hx]
  · refine ⟨‖a‖ ^ 2 * (2 * n + 2) ^ (n + 1) * M / (Real.pi * cg ^ 2) ^ n, fun x hx => ?_⟩
    set A := ‖MvPolynomial.eval (U.p x) U.Δ‖ with hA
    set Y := 1 + squared_norm_sum_main_multivariable_approximation (U.p x) with hY
    have h_poly_coeff_nonneg : 0 < A := norm_pos_iff.2 (h_ne_zero_right x hx)
    have h_r_bound_le_qy : 1 ≤ Y := by linarith [cone_squared_norm_nonnegativity (U.p x)]
    have h_finite_union_decomp : 0 < Y ^ D := by positivity
    obtain ⟨h_witness_20, h_proj_component⟩ := sieve_nonzero_cond (U.p x)
    set r := cg * A / Y ^ D
    have hr0 : 0 < r := by positivity
    have hr1 : r ≤ 1 := (div_le_one h_finite_union_decomp).2 h_witness_20
    have hball : ∀ ζ ∈ ball (U.p x) r, MvPolynomial.eval ζ U.Δ ≠ 0 := by
      intro ζ hζ h0
      have := h_proj_component ζ (ball_subset_closedBall hζ)
      rw [h0, zero_sub, norm_neg] at this
      linarith
    have h_sieve_weight := mean_value_inequality_analytic_approximation_and_vanishing l U hU F h_f_property_2 hx hr0 hr1 hball
    rw [scaled_torsion_identity, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h_sieve_weight
    have h_div_mul_cancel_2 : r * Y ^ D = cg * A := div_mul_cancel₀ _ h_finite_union_decomp.ne'
    have v_le_bound_expr : A ^ (2 * n) * (Real.pi * cg ^ 2) ^ n = (Real.pi * r ^ 2) ^ n * Y ^ (2 * D * n) := by
      calc A ^ (2 * n) * (Real.pi * cg ^ 2) ^ n = (Real.pi * (cg * A) ^ 2) ^ n := by ring
        _ = (Real.pi * (r * Y ^ D) ^ 2) ^ n := by rw [h_div_mul_cancel_2]
        _ = _ := by ring
    have exp_nilpotent_intertiner : Real.exp ((((n + 1 + 2 * D * n : ℕ) : ℝ) • U.α) x) = Y ^ (n + 1 + 2 * D * n) := by
      rw [Pi.smul_apply, smul_eq_mul, structure_with_polynomial_data.α, mul_comm, ← Real.rpow_def_of_pos (by linarith), Real.rpow_natCast]
    rw [← hY] at h_sieve_weight
    beta_reduce
    rw [exp_nilpotent_intertiner, div_mul_eq_mul_div, le_div_iff₀ h_quotient_eq_3]
    have hnorm : ‖a * MvPolynomial.eval (U.p x) U.Δ ^ n * F x‖ ^ 2 = ‖a‖ ^ 2 * A ^ (2 * n) * ‖F x‖ ^ 2 := by
      rw [norm_mul, norm_mul, norm_pow, ← hA]
      ring
    rw [hnorm]
    calc ‖a‖ ^ 2 * A ^ (2 * n) * ‖F x‖ ^ 2 * (Real.pi * cg ^ 2) ^ n
        = ‖a‖ ^ 2 * Y ^ (2 * D * n) * (‖F x‖ ^ 2 * (Real.pi * r ^ 2) ^ n) := by
          rw [show ‖a‖ ^ 2 * A ^ (2 * n) * ‖F x‖ ^ 2 * (Real.pi * cg ^ 2) ^ n =
            ‖a‖ ^ 2 * ‖F x‖ ^ 2 * (A ^ (2 * n) * (Real.pi * cg ^ 2) ^ n) by ring, v_le_bound_expr]
          ring
      _ ≤ ‖a‖ ^ 2 * Y ^ (2 * D * n) * (((2 * n + 2) * Y) ^ (n + 1) * M) := by gcongr
      _ = _ := by
          rw [mul_pow, pow_add Y (n + 1) (2 * D * n)]
          ring
  · have h := h_ne_zero_right x₀ hx₀
    simp only [ha]
    rw [spectrum_map_composition_2, mul_one, inv_mul_cancel₀ (pow_ne_zero _ h)]
  · intro x hx kernel_nonzero
    simp [hF0 x hx kernel_nonzero]

end bounded_height_framework.height_bound_conjectures_2.Core
