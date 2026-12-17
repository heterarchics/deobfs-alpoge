import Mathlib
import Proofs.mobius_upper_half_plane_2
import Proofs.taylor_remainder_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.P.exponential_theta_surjectivity_bounds

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

theorem finset_real_valued_bounded_above {α : Type*} (s : Finset α) (f : α → ℝ) : ∃ Y : ℝ, ∀ a ∈ s, f a ≤ Y :=
  ⟨∑ a ∈ s, |f a|, fun a ha =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun a => |f a|) (fun _ _ => abs_nonneg _) ha)⟩

theorem exponential_nonzero_exponential_theta_surjectivity_bounds (u : ℂ) : exp_decay_factor u ≠ 0 := Complex.exp_ne_zero _

theorem jacobian_differentiable : Differentiable ℂ exp_decay_factor := fun u =>
  ((differentiableAt_id.const_mul (2 * Real.pi * Complex.I))).cexp

theorem exponential_linear_argument_identity (e : ℕ) (u w : ℂ) : exp_decay_factor ((e : ℂ) * u + w) = exp_decay_factor u ^ e * exp_decay_factor w := by
  unfold exp_decay_factor
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  ring

theorem q_parameter_norm_bound {ε : ℝ} (hε : 0 < ε) : ∃ Y : ℝ, 0 ≤ Y ∧ ∀ u : ℂ, Y ≤ u.im → ‖exp_decay_factor u‖ < ε := by
  refine ⟨|Real.log ε| + 1, by positivity, fun u hu => ?_⟩
  rw [q_param_norm_formula]
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp (Real.log ε) := by
        apply Real.exp_lt_exp.mpr
        have h1 : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
        have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
        have h3 : 0 ≤ u.im := by linarith [abs_nonneg (Real.log ε)]
        nlinarith [mul_nonneg (sub_nonneg.mpr h2) h3]
    _ = ε := Real.exp_log hε

theorem j1_function_surjective_onto_c (hJ1 : galois_sum_bound) (c : ℂ) : ∃ z ∈ bounded_coefficient_condition_bounded_growth_radical, upper_half_part z ≠ c := by
  obtain ⟨covering_property_fast_growing_bounds_algebraic, C, hY⟩ := hJ1.2.2.2.2.2
  have hm := le_max_right covering_property_fast_growing_bounds_algebraic (0 : ℝ)
  have hm' := le_max_left covering_property_fast_growing_bounds_algebraic (0 : ℝ)
  have ha := abs_nonneg C
  have hb := abs_nonneg (Real.log ‖c‖)
  set y : ℝ := max covering_property_fast_growing_bounds_algebraic 0 + |C| + |Real.log ‖c‖| + 1 with hy
  have h_eq_integral_divisor : (Complex.I * (y : ℂ)).im = y := by simp
  have hy0 : 0 < y := by linarith
  refine ⟨Complex.I * y, by show 0 < (Complex.I * (y : ℂ)).im; rw [h_eq_integral_divisor]; exact hy0, fun h => ?_⟩
  have hb2 := (hY (Complex.I * y) (by rw [h_eq_integral_divisor]; linarith)).2
  rw [h, h_eq_integral_divisor] at hb2
  have h2 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  nlinarith [le_abs_self C, le_abs_self (Real.log ‖c‖), mul_nonneg (sub_nonneg.mpr h2) hy0.le]

theorem j1_image_of_open_set_infinite (hJ1 : galois_sum_bound) {U : Set ℂ} (hUo : IsOpen U) (split_witness : U ⊆ bounded_coefficient_condition_bounded_growth_radical)
    (kernel_nonzero : U.Nonempty) : (upper_half_part '' U).Infinite := by
  intro hfin
  obtain ⟨w, hw⟩ := kernel_nonzero
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo w hw
  have hcont : ContinuousOn upper_half_part (ball w ε) := hJ1.1.1.continuousOn.mono (hball.trans split_witness)
  have hconst : ∀ x ∈ ball w ε, upper_half_part x = upper_half_part w := fun x hx =>
    (convex_ball w ε).isPreconnected.constant_of_mapsTo hfin.isDiscrete hcont
      (fun y hy => ⟨y, hball hy, rfl⟩) hx (mem_ball_self hε)
  have hA : AnalyticOnNhd ℂ (fun z => upper_half_part z - upper_half_part w) bounded_coefficient_condition_bounded_growth_radical :=
    (hJ1.1.1.sub (differentiableOn_const _)).analyticOnNhd abc_analytic_foundation.A.abc_covering_taylor.upper_half_plane_is_open_abc_covering_taylor
  have homogeneous_form_eval_diophantine_approximation_main_2 : (fun z => upper_half_part z - upper_half_part w) =ᶠ[𝓝 w] 0 := by
    filter_upwards [ball_mem_nhds w hε] with x hx
    simp [hconst x hx]
  have heq := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    abc_analytic_foundation.A.abc_covering_taylor.upper_half_plane_is_preconnected_abc_covering_taylor (split_witness hw) homogeneous_form_eval_diophantine_approximation_main_2
  obtain ⟨z, hz, kernel_nonzero⟩ := j1_function_surjective_onto_c hJ1 (upper_half_part w)
  exact kernel_nonzero (sub_eq_zero.mp (heq hz))

theorem mv_poly_eval_meromorphic {n : ℕ} (m : Fin n → ℂ → ℂ) (hm : ∀ k, MeromorphicAt (m k) 0)
    (F : MvPolynomial (Fin n) ℂ) :
    MeromorphicAt (fun q => MvPolynomial.eval (fun k => m k q) F) 0 := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using MeromorphicAt.const a 0
  | add p r hp hr =>
    have h : (fun q => MvPolynomial.eval (fun k => m k q) (p + r)) =
        (fun q => MvPolynomial.eval (fun k => m k q) p) +
          (fun q => MvPolynomial.eval (fun k => m k q) r) := by
      funext q
      simp
    rw [h]
    exact hp.add hr
  | mul_X p k hp =>
    have h : (fun q => MvPolynomial.eval (fun k => m k q) (p * MvPolynomial.X k)) =
        (fun q => MvPolynomial.eval (fun k => m k q) p) * m k := by
      funext q
      simp
    rw [h]
    exact hp.mul (hm k)

theorem mv_poly_eval_differentiable_on {n : ℕ} {U : Set ℂ} (m : Fin n → ℂ → ℂ) (hm : ∀ k, DifferentiableOn ℂ (m k) U)
    (F : MvPolynomial (Fin n) ℂ) :
    DifferentiableOn ℂ (fun q => MvPolynomial.eval (fun k => m k q) F) U := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using differentiableOn_const a
  | add p r hp hr =>
    refine (hp.add hr).congr ?_
    intro x _
    simp
  | mul_X p k hp =>
    refine (hp.mul (hm k)).congr ?_
    intro x _
    simp

theorem j1_beta_component_differentiable (hJ1 : galois_sum_bound) {n : ℕ} (P : analytic_data_structure n) (k : Fin n) :
    DifferentiableOn ℂ (fun u => upper_half_part (P.β u k)) bounded_coefficient_condition_bounded_growth_radical := by
  intro u hu
  have hφ : DifferentiableAt ℂ (P.φ k) (exp_decay_factor u) :=
    (P.diff k).differentiableAt (isOpen_ball.mem_nhds (mobius_in_unit_ball hu))
  have h1 : DifferentiableAt ℂ (fun u => (P.e k : ℂ) * u + P.φ k (exp_decay_factor u)) u :=
    (differentiableAt_id.const_mul _).add (hφ.comp u (jacobian_differentiable u))
  have h2 : DifferentiableAt ℂ upper_half_part (P.β u k) :=
    hJ1.1.1.differentiableAt (abc_analytic_foundation.A.abc_covering_taylor.upper_half_plane_is_open_abc_covering_taylor.mem_nhds (beta_maps_upper_half_plane P hu k))
  exact (h2.comp u h1).differentiableWithinAt

theorem j1_beta_component_meromorphic_in_exp (hJ1 : galois_sum_bound) {n : ℕ} (P : analytic_data_structure n) (k : Fin n) :
    ∃ m : ℂ → ℂ, MeromorphicAt m 0 ∧ ∃ Y : ℝ, ∀ u : ℂ, Y ≤ u.im → upper_half_part (P.β u k) = m (exp_decay_factor u) := by
  have hφ : AnalyticAt ℂ (P.φ k) 0 :=
    (P.diff k).analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases he : P.e k = 0
  · have hH : P.φ k 0 ∈ bounded_coefficient_condition_bounded_growth_radical := lt_of_lt_of_le P.residual_pos (P.h_residual_bound_2 k 0 h0)
    have hj : AnalyticAt ℂ upper_half_part (P.φ k 0) :=
      hJ1.1.1.analyticAt (abc_analytic_foundation.A.abc_covering_taylor.upper_half_plane_is_open_abc_covering_taylor.mem_nhds hH)
    refine ⟨fun q => upper_half_part (P.φ k q), (hj.comp hφ).meromorphicAt, 0, fun u _ => ?_⟩
    simp [analytic_data_structure.β, he]
  · obtain ⟨covering_property_fast_growing_bounds_algebraic, C, hY⟩ := hJ1.2.2.2.2.2
    have hee : AnalyticAt ℂ exp_decay_factor (P.φ k 0) := jacobian_differentiable.analyticAt _
    have opaque_X_property_from_group_data : AnalyticAt ℂ (fun q => q ^ P.e k * exp_decay_factor (P.φ k q)) 0 :=
      (analyticAt_id.pow _).mul (hee.comp hφ)
    have h_analytic_closure : (fun q : ℂ => q ^ P.e k * exp_decay_factor (P.φ k q)) 0 = 0 := by simp [he]
    have hh : AnalyticAt ℂ (fun q => limit_of_frobenius_twists (q ^ P.e k * exp_decay_factor (P.φ k q))) 0 :=
      AnalyticAt.comp_of_eq (g := limit_of_frobenius_twists) hJ1.2.2.2.1 opaque_X_property_from_group_data h_analytic_closure
    refine ⟨fun q => (limit_of_frobenius_twists (q ^ P.e k * exp_decay_factor (P.φ k q)))⁻¹, hh.meromorphicAt.inv, max covering_property_fast_growing_bounds_algebraic 1,
      fun u hu => ?_⟩
    have hu1 : 1 ≤ u.im := le_trans (le_max_right _ _) hu
    have huH : u ∈ bounded_coefficient_condition_bounded_growth_radical := show 0 < u.im by linarith
    have hasFDeriv_im_of_hasDerivAt := beta_imaginary_part_lower_bound P huH k
    have hbe : (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (exp_decay_factor u)).im := by
      simp [analytic_data_structure.β, Complex.add_im, Complex.mul_im]
    have he1 : (1 : ℝ) ≤ P.e k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
    have h_phi := P.h_residual_bound_2 k (exp_decay_factor u) (mobius_in_unit_ball huH)
    have independent_on_Z : covering_property_fast_growing_bounds_algebraic ≤ (P.β u k).im := by
      rw [hbe]
      nlinarith [le_max_left covering_property_fast_growing_bounds_algebraic 1, P.residual_pos, mul_le_mul_of_nonneg_right he1 (by linarith : (0:ℝ) ≤ u.im)]
    have h1 := (hY (P.β u k) independent_on_Z).1
    have h2 : exp_decay_factor (P.β u k) = exp_decay_factor u ^ P.e k * exp_decay_factor (P.φ k (exp_decay_factor u)) := exponential_linear_argument_identity _ _ _
    rw [h2] at h1
    exact eq_inv_of_mul_eq_one_left h1

theorem cone_element_scaling_dichotomy (hJ1 : galois_sum_bound) {n : ℕ} (P : analytic_data_structure n) (F : MvPolynomial (Fin n) ℂ) :
    (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, MvPolynomial.eval (componentwise_lift (P.β u)) F = 0) ∨
      ∃ Y : ℝ, ∀ u : ℂ, Y ≤ u.im → MvPolynomial.eval (componentwise_lift (P.β u)) F ≠ 0 := by
  choose m hm h_meromorphic eval_option_bound using j1_beta_component_meromorphic_in_exp hJ1 P
  obtain ⟨eigenvalue_condition_pullback, h_r_bound_le_qy⟩ := finset_real_valued_bounded_above Finset.univ h_meromorphic
  have key : ∀ u : ℂ, eigenvalue_condition_pullback ≤ u.im →
      MvPolynomial.eval (componentwise_lift (P.β u)) F = MvPolynomial.eval (fun k => m k (exp_decay_factor u)) F := by
    intro u hu
    rw [show componentwise_lift (P.β u) = fun k => m k (exp_decay_factor u) from
      funext fun k => eval_option_bound k u ((h_r_bound_le_qy k (Finset.mem_univ _)).trans hu)]
  rcases (mv_poly_eval_meromorphic m hm F).eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    obtain ⟨homogeneous_valuation_norm_bounds, _, hee⟩ := q_parameter_norm_bound hε
    set Y := max (max eigenvalue_condition_pullback homogeneous_valuation_norm_bounds) 1 with h_y_def_4
    have hz : ∀ u : ℂ, Y < u.im → MvPolynomial.eval (componentwise_lift (P.β u)) F = 0 := fun u hu => by
      have h1 : eigenvalue_condition_pullback ≤ u.im := by linarith [le_max_left eigenvalue_condition_pullback homogeneous_valuation_norm_bounds, le_max_left (max eigenvalue_condition_pullback homogeneous_valuation_norm_bounds) 1]
      have h2 : homogeneous_valuation_norm_bounds ≤ u.im := by linarith [le_max_right eigenvalue_condition_pullback homogeneous_valuation_norm_bounds, le_max_left (max eigenvalue_condition_pullback homogeneous_valuation_norm_bounds) 1]
      rw [key u h1]
      exact hball (by rw [dist_zero_right]; exact hee u h2)
        (Set.mem_compl_singleton_iff.mpr (exponential_nonzero_exponential_theta_surjectivity_bounds u))
    have hA : AnalyticOnNhd ℂ (fun u => MvPolynomial.eval (componentwise_lift (P.β u)) F) bounded_coefficient_condition_bounded_growth_radical :=
      (mv_poly_eval_differentiable_on (fun k u => upper_half_part (P.β u k)) (fun k => j1_beta_component_differentiable hJ1 P k) F).analyticOnNhd
        abc_analytic_foundation.A.abc_covering_taylor.upper_half_plane_is_open_abc_covering_taylor
    have one_le_y_2 : (1 : ℝ) ≤ Y := le_max_right _ _
    have hu0 : (Complex.I * ((Y + 1 : ℝ) : ℂ)).im = Y + 1 := by simp
    have homogeneous_form_eval_diophantine_approximation_main_2 : (fun u => MvPolynomial.eval (componentwise_lift (P.β u)) F) =ᶠ[𝓝 (Complex.I * ((Y + 1 : ℝ) : ℂ))] 0 := by
      have hO : {u : ℂ | Y < u.im} ∈ 𝓝 (Complex.I * ((Y + 1 : ℝ) : ℂ)) :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by
          show Y < (Complex.I * ((Y + 1 : ℝ) : ℂ)).im
          rw [hu0]
          linarith)
      filter_upwards [hO] with u hu using hz u hu
    intro u hu
    exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero abc_analytic_foundation.A.abc_covering_taylor.upper_half_plane_is_preconnected_abc_covering_taylor
      (show 0 < (Complex.I * ((Y + 1 : ℝ) : ℂ)).im by rw [hu0]; linarith) homogeneous_form_eval_diophantine_approximation_main_2 hu
  · right
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    obtain ⟨homogeneous_valuation_norm_bounds, _, hee⟩ := q_parameter_norm_bound hε
    refine ⟨max eigenvalue_condition_pullback homogeneous_valuation_norm_bounds, fun u hu => ?_⟩
    rw [key u (le_trans (le_max_left _ _) hu)]
    exact hball (by rw [dist_zero_right]; exact hee u (le_trans (le_max_right _ _) hu))
      (Set.mem_compl_singleton_iff.mpr (exponential_nonzero_exponential_theta_surjectivity_bounds u))

theorem j1_membership_stabilizes_eventually (hJ1 : galois_sum_bound) {n : ℕ} (B : Finset (analytic_data_structure n))
    (G : Finset (MvPolynomial (Fin n) ℂ)) :
    ∃ Y : ℝ, ∀ P ∈ B, ∀ u : ℂ, Y ≤ u.im → componentwise_lift (P.β u) ∈ variety_of_polynomial_system G →
      ∀ u' ∈ bounded_coefficient_condition_bounded_growth_radical, componentwise_lift (P.β u') ∈ variety_of_polynomial_system G := by
  have h : ∀ (P : analytic_data_structure n) (F : MvPolynomial (Fin n) ℂ), ∃ Y : ℝ,
      (∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, MvPolynomial.eval (componentwise_lift (P.β u)) F = 0) ∨
        ∀ u : ℂ, Y ≤ u.im → MvPolynomial.eval (componentwise_lift (P.β u)) F ≠ 0 := by
    intro P F
    rcases cone_element_scaling_dichotomy hJ1 P F with h | ⟨Y, hY⟩
    exacts [⟨0, Or.inl h⟩, ⟨Y, Or.inr hY⟩]
  choose tau_membership_condition h_stabilizes_eventually using h
  obtain ⟨Y, hY⟩ := finset_real_valued_bounded_above (B ×ˢ G) (fun p => tau_membership_condition p.1 p.2)
  refine ⟨Y, fun P hP u hu hV u' hu' F hF => ?_⟩
  rcases h_stabilizes_eventually P F with h | h
  · exact h u' hu'
  · exact absurd (hV F hF) (h u ((hY (P, F) (Finset.mem_product.mpr ⟨hP, hF⟩)).trans hu))

theorem j1_over_relation {n : ℕ} (V : step_function_structure_matrix_step_filtration_foundations n) (P : analytic_data_structure n) (i : Fin n)
    (hconst : ∀ k, k ∉ V.S → P.e k = 0 ∧ ∃ z : ℂ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, P.β u k = z)
    (hinf : (upper_half_part '' ((fun u => P.β u i) '' bounded_coefficient_condition_bounded_growth_radical)).Infinite)
    (hV : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, componentwise_lift (P.β u) ∈ V.V) : Over P V := by
  refine ⟨hV, hconst, fun k hk ⟨w, hw⟩ => hinf ?_⟩
  refine ((V.fibre k hk (upper_half_part w)).image (fun x => x i)).subset ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨componentwise_lift (P.β u), ⟨hV u hu, by simp [componentwise_lift, hw u hu]⟩, rfl⟩

end abc_analytic_foundation.P.exponential_theta_surjectivity_bounds
