import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace derivative_bundle_alternative_result

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate ContDiff
open main_multivariable_approximation (complex_vector_main_multivariable_approximation pderiv_addMonoidHom complex_holomorphic_derivative pigeonhole_large_coordinate)

variable {n : ℕ}

theorem valuation_add_decomposition (v a a' : complex_vector_main_multivariable_approximation n) : shifted_pair v (a + a') = shifted_pair v a + shifted_pair v a' := by
  simp [shifted_pair, mul_add, Finset.sum_add_distrib]

theorem sesquilinear_form_smul (v a : complex_vector_main_multivariable_approximation n) (c : ℂ) : shifted_pair v (c • a) = conj c * shifted_pair v a := by
  simp only [shifted_pair, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, map_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem computable_pair_at_zero_is_zero (v : complex_vector_main_multivariable_approximation n) : shifted_pair v 0 = 0 := by simp [shifted_pair]

theorem inner_product_basis_vector (v : complex_vector_main_multivariable_approximation n) (c : ℂ) (j : Fin n) : shifted_pair v (c • pigeonhole_large_coordinate j) = v j * conj c := by
  rw [sesquilinear_form_smul]
  simp [shifted_pair, pigeonhole_large_coordinate, Pi.single_apply, mul_comm]

theorem taylor_derivative_well_defined {f g : complex_vector_main_multivariable_approximation n → ℂ} {y : complex_vector_main_multivariable_approximation n} (h : f =ᶠ[𝓝 y] g) (z : complex_vector_main_multivariable_approximation n) :
    pderiv_addMonoidHom f y z = pderiv_addMonoidHom g y z := by
  simp only [main_multivariable_approximation.pderiv_addMonoidHom, h.fderiv_eq]

theorem taylor_map_of_zero (f : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n) (y : complex_vector_main_multivariable_approximation n) (h : f =ᶠ[𝓝 y] 0) :
    matrix_vector_bilinear_form f y = 0 := by
  unfold matrix_vector_bilinear_form
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk : (fun z => f z k) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := h.mono fun z hz => by simp [hz]
  rw [taylor_derivative_well_defined hk]
  simp [main_multivariable_approximation.pderiv_addMonoidHom]

theorem directional_derivative_conj_smul_basis (F : directional_derivative_properties) (f : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n) (θ : complex_vector_main_multivariable_approximation n → ℂ) (j : Fin n)
    (y : complex_vector_main_multivariable_approximation n) (h : f =ᶠ[𝓝 y] fun z => conj (θ z) • pigeonhole_large_coordinate j) :
    matrix_vector_bilinear_form f y = conj (complex_holomorphic_derivative θ y (pigeonhole_large_coordinate j)) := by
  unfold matrix_vector_bilinear_form
  rw [Finset.sum_eq_single j]
  · have hj : (fun z => f z j) =ᶠ[𝓝 y] fun z => conj (θ z) :=
      h.mono fun z hz => by simp [hz, pigeonhole_large_coordinate]
    rw [taylor_derivative_well_defined hj]
    exact (F.star n θ y (pigeonhole_large_coordinate j)).1
  · intro k _ hk
    have hk' : (fun z => f z k) =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
      h.mono fun z hz => by simp [hz, pigeonhole_large_coordinate, hk]
    rw [taylor_derivative_well_defined hk']
    simp [main_multivariable_approximation.pderiv_addMonoidHom]
  · simp

end derivative_bundle_alternative_result

namespace derivative_bundle_alternative_result

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate ContDiff
open main_multivariable_approximation (complex_vector_main_multivariable_approximation pderiv_addMonoidHom complex_holomorphic_derivative pigeonhole_large_coordinate)

theorem rank_bound_induction : prop_implication_f_main_implication_framework := by
  intro pair_eliminate bounded_linear_rep n Y _ _ C w v M hC hw h_ne_zero_5 fatou_component hM hest
  have G : C.manifold_structure := pair_eliminate.germ n Y C hC
  have bounded_integral_matrix : C.measure_structure_fiber_bundle_lifts_and_structures := pair_eliminate.mass n Y C hC
  have tangent_space_structure : C.differential_operator_structure := pair_eliminate.form n Y C hC
  have weighted_summable_submodule : directional_derivative_properties := pair_eliminate.first
  have := hC.borel
  have hvc : ContinuousOn v C.base_preimage := (G.smooth (complex_vector_main_multivariable_approximation n) v fatou_component).1
  have hsq : ContinuousOn (fun x => ((Real.sqrt (w x) : ℝ) : ℂ)) C.base_preimage :=
    Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.comp_continuousOn hw)
  let S : Submodule ℂ (Y → complex_vector_main_multivariable_approximation n) :=
    { carrier := {a | C.smooth_lift_on_base a ∧ ∃ K, C.compactly_supported_on_base K a}
      add_mem' := by
        rintro a a' ⟨ha, K, hK⟩ ⟨ha', K', hK'⟩
        refine ⟨(tangent_space_structure.linear a a' 1 ha ha').1, K ∪ K', hK.1.union hK'.1,
          union_subset hK.2.1 hK'.2.1, fun x hx hxK => ?_⟩
        simp only [mem_union, not_or] at hxK
        simp [hK.2.2 x hx hxK.1, hK'.2.2 x hx hxK.2]
      zero_mem' := by
        refine ⟨fun x _ => ?_, ∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩
        show ContDiffAt ℝ ∞ (fun _ => (0 : complex_vector_main_multivariable_approximation n)) _
        exact contDiffAt_const
      smul_mem' := by
        rintro c a ⟨ha, K, hK⟩
        refine ⟨(tangent_space_structure.linear a a c ha ha).2.1, K, hK.1, hK.2.1, fun x hx hxK => ?_⟩
        simp [hK.2.2 x hx hxK] }
  have kernel_in_ideal : ∀ a : S, C.smooth_lift_on_base (a : Y → complex_vector_main_multivariable_approximation n) ∧ ∃ K, C.compactly_supported_on_base K (a : Y → complex_vector_main_multivariable_approximation n) :=
    fun a => a.2
  have h_lift_preserves_pair : ∀ a : S, Integrable (fun x => shifted_pair (v x) ((a : Y → complex_vector_main_multivariable_approximation n) x)) C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := kernel_in_ideal a
    have hac : ContinuousOn (a : Y → complex_vector_main_multivariable_approximation n) C.base_preimage := (G.smooth (complex_vector_main_multivariable_approximation n) _ ha).1
    have hc : ContinuousOn (fun x => shifted_pair (v x) ((a : Y → complex_vector_main_multivariable_approximation n) x)) C.base_preimage := by
      unfold shifted_pair
      refine continuousOn_finsetSum _ fun j _ => ?_
      exact ((continuous_apply j).comp_continuousOn hvc).mul
        (Complex.continuous_conj.comp_continuousOn ((continuous_apply j).comp_continuousOn hac))
    have h_apply_3 : C.compactly_supported_on_base K (fun x => shifted_pair (v x) ((a : Y → complex_vector_main_multivariable_approximation n) x)) :=
      ⟨hK.1, hK.2.1, fun x hx hxK => by simp [hK.2.2 x hx hxK, computable_pair_at_zero_is_zero]⟩
    exact memLp_one_iff_integrable.1 ((bounded_integral_matrix.cont ℂ _ hc).2.1 K 1 h_apply_3)
  let D : S → Y → ℂ := fun a x => C.monomial_weight (a : Y → complex_vector_main_multivariable_approximation n) x * ((Real.sqrt (w x) : ℝ) : ℂ)
  have hD : ∀ a, MemLp (D a) 2 C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := kernel_in_ideal a
    obtain ⟨hs, -, h_alg_map_in_e⟩ := tangent_space_structure.monomial_weight _ ha
    have hc : ContinuousOn (D a) C.base_preimage := (G.smooth ℂ _ hs).1.mul hsq
    have h_apply_3 : C.compactly_supported_on_base K (D a) :=
      ⟨hK.1, hK.2.1, fun x hx hxK => by simp [D, (h_alg_map_in_e K hK).2.2 x hx hxK]⟩
    exact (bounded_integral_matrix.cont ℂ _ hc).2.1 K 2 h_apply_3
  have bound_add_diophantine_approximation_bounds_7 : ∀ a a' : S, D (a + a') =ᵐ[C.μ] D a + D a' := by
    intro a a'
    filter_upwards [bounded_integral_matrix.h_measure_vanishing] with x hx
    simp only [D, Submodule.coe_add, Pi.add_apply]
    rw [((tangent_space_structure.linear _ _ 1 (kernel_in_ideal a).1 (kernel_in_ideal a').1).2.2 x hx).1]
    ring
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (c : ℂ) (a : S), D (c • a) =ᵐ[C.μ] c • D a := by
    intro c a
    filter_upwards [bounded_integral_matrix.h_measure_vanishing] with x hx
    simp only [D, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [((tangent_space_structure.linear _ _ c (kernel_in_ideal a).1 (kernel_in_ideal a).1).2.2 x hx).2]
    ring
  let Λ : S →ₗ[ℂ] ℂ :=
    { toFun := fun a => conj (∫ x, shifted_pair (v x) ((a : Y → complex_vector_main_multivariable_approximation n) x) ∂C.μ)
      map_add' := fun a a' => by
        simp only [Submodule.coe_add, Pi.add_apply, valuation_add_decomposition]
        rw [integral_add (h_lift_preserves_pair a) (h_lift_preserves_pair a'), map_add]
      map_smul' := fun c a => by
        simp only [Submodule.coe_smul, Pi.smul_apply, sesquilinear_form_smul, RingHom.id_apply, smul_eq_mul]
        rw [integral_const_mul, map_mul, Complex.conj_conj] }
  have hbound : ∀ a, ‖Λ a‖ ^ 2 ≤ M * ∫ x, ‖D a x‖ ^ 2 ∂C.μ := by
    intro a
    obtain ⟨ha, K, hK⟩ := kernel_in_ideal a
    have h1 := hest _ K ha hK
    have h2 : ∫ x, ‖C.monomial_weight (a : Y → complex_vector_main_multivariable_approximation n) x‖ ^ 2 * w x ∂C.μ = ∫ x, ‖D a x‖ ^ 2 ∂C.μ := by
      refine integral_congr_ae ?_
      filter_upwards [bounded_integral_matrix.h_measure_vanishing] with x hx
      simp only [D, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (h_ne_zero_5 x hx).le]
    rw [← h2]
    simpa [Λ] using h1
  obtain ⟨h, h_infimum, h_le_maximal, hΛ⟩ := bounded_linear_rep Y S C.μ D Λ M hM hD bound_add_diophantine_approximation_bounds_7 aeval_scaling_homogeneous_norm_and_integral_dependence hbound
  have hum :
      AEStronglyMeasurable (fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))) C.μ :=
    ((Complex.continuous_conj.comp_aestronglyMeasurable h_infimum.aestronglyMeasurable).mul
      (bounded_integral_matrix.cont ℂ _ hsq).1).neg
  refine ⟨fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ)), ?_, ?_⟩
  · have hint : Integrable (fun x => ‖h x‖ ^ 2) C.μ := h_infimum.norm.integrable_sq
    calc ∫⁻ x, ENNReal.ofReal (‖-(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))‖ ^ 2 / w x) ∂C.μ
        = ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2) ∂C.μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [bounded_integral_matrix.h_measure_vanishing] with x hx
          have hx0 := h_ne_zero_5 x hx
          congr 1
          rw [norm_neg, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, mul_pow,
            sq_abs, Real.sq_sqrt hx0.le]
          field_simp
      _ = ENNReal.ofReal (∫ x, ‖h x‖ ^ 2 ∂C.μ) :=
          (ofReal_integral_eq_lintegral_ofReal hint
            (Eventually.of_forall fun x => sq_nonneg ‖h x‖)).symm
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal h_le_maximal
  intro O σ hσ
  have h_transcendental_cond : MeasurableSet O := hσ.1.measurableSet
  have h_zero_locus_prop : IsOpen (σ '' O) := (G.lintegral_tsum_ite_eq_change_of_vars O σ hσ).1
  refine ⟨?_, fun θ hθ j => ?_⟩
  · intro ξ hξ
    obtain ⟨r, hr, h_inv_two_real_le_one⟩ := Metric.isOpen_iff.1 hσ.1 ξ hξ
    have h_subset_8 : ball ξ (r / 2) ⊆ O := (ball_subset_ball (by linarith)).trans h_inv_two_real_le_one
    have closure_eq_3 : closure (ball ξ (r / 2)) ⊆ C.base :=
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))).trans
        (h_inv_two_real_le_one.trans hσ.2.1)
    have hBc : IsCompact (closure (ball ξ (r / 2))) := isBounded_ball.isCompact_closure
    have sigma_b_ne_zero : C.local_section (ball ξ (r / 2)) σ :=
      ⟨isOpen_ball, h_subset_8.trans hσ.2.1, hσ.2.2.1.mono h_subset_8, fun z hz => hσ.2.2.2 z (h_subset_8 hz)⟩
    obtain ⟨b, hb⟩ := ((bounded_integral_matrix.cont ℂ _ hsq).2.2 _ isOpen_ball hBc closure_eq_3).1
    have pm_intertwining_2 : MeasurableSet (C.p ⁻¹' ball ξ (r / 2)) :=
      (isOpen_ball.preimage hC.cont).measurableSet
    have hu : MemLp (fun x => -(conj (h x) * ((Real.sqrt (w x) : ℝ) : ℂ))) 2
        (C.μ.restrict (C.p ⁻¹' ball ξ (r / 2))) := by
      refine MemLp.of_le_mul (c := b) (h_infimum.restrict _) hum.restrict ?_
      filter_upwards [ae_restrict_mem pm_intertwining_2] with x hx
      rw [norm_neg, norm_mul, Complex.norm_conj, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)
    have hsub : σ '' ball ξ (r / 2) ⊆ C.p ⁻¹' ball ξ (r / 2) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_preimage, hσ.2.2.2 z (h_subset_8 hz)]
      exact hz
    have hu' := ((bounded_integral_matrix.lintegral_tsum_ite_eq_change_of_vars ℂ _ σ _ sigma_b_ne_zero).2 2).1 (hu.mono_measure (Measure.restrict_mono hsub le_rfl))
    have : IsFiniteMeasure (volume.restrict (ball ξ (r / 2))) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    exact ⟨ball ξ (r / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds ξ (by linarith)),
      hu'.integrable one_le_two⟩
  · obtain ⟨hθs, h_continuous_theta, h_theta_in_o⟩ := hθ
    let θ' : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation n := fun z => conj (θ z) • pigeonhole_large_coordinate j
    have h_cont_diff_theta : ContDiff ℝ ∞ θ' := (Complex.conjCLE.contDiff.comp hθs).smul contDiff_const
    have hsupp : Function.support θ' ⊆ Function.support θ := fun z hz h0 => hz (by simp [θ', h0])
    obtain ⟨val_le_sup_2, obtain_snd, h_witness_88⟩ :=
      G.lift (complex_vector_main_multivariable_approximation n) O σ θ' hσ h_cont_diff_theta (h_continuous_theta.mono hsupp) ((closure_mono hsupp).trans h_theta_in_o)
    have hmem : C.lift O σ θ' ∈ S := ⟨val_le_sup_2, tsupport θ', obtain_snd⟩
    have hpa : ∀ x, shifted_pair (v x) (C.lift O σ θ' x) =
        (σ '' O).indicator (fun x => v x j * θ (C.p x)) x := by
      intro x
      by_cases hx : x ∈ σ '' O
      · simp [measurable_fibration_structure.lift, hx, θ', inner_product_basis_vector]
      · simp [measurable_fibration_structure.lift, hx, computable_pair_at_zero_is_zero]
    have hL : ∫ x, shifted_pair (v x) (C.lift O σ θ' x) ∂C.μ = ∫ ξ in O, v (σ ξ) j * θ ξ := by
      rw [integral_congr_ae (ae_of_all _ hpa), integral_indicator h_zero_locus_prop.measurableSet,
        (bounded_integral_matrix.lintegral_tsum_ite_eq_change_of_vars ℂ O σ _ hσ).1]
      exact setIntegral_congr_fun h_transcendental_cond fun ξ hξ => by simp [hσ.2.2.2 ξ hξ]
    have hR : ∫ x, h x * D ⟨C.lift O σ θ', hmem⟩ x ∂C.μ =
        ∫ ξ in O, h (σ ξ) * (conj (complex_holomorphic_derivative θ ξ (pigeonhole_large_coordinate j)) * ((Real.sqrt (w (σ ξ)) : ℝ) : ℂ)) := by
      have hae : (fun x => h x * D ⟨C.lift O σ θ', hmem⟩ x) =ᵐ[C.μ] (σ '' O).indicator
          (fun x => h x * (conj (complex_holomorphic_derivative θ (C.p x) (pigeonhole_large_coordinate j)) * ((Real.sqrt (w x) : ℝ) : ℂ))) := by
        filter_upwards [bounded_integral_matrix.h_measure_vanishing] with x hx
        by_cases h_x_ne_zero : x ∈ σ '' O
        · rw [indicator_of_mem h_x_ne_zero]
          simp only [D, measurable_fibration_structure.monomial_weight]
          rw [directional_derivative_conj_smul_basis weighted_summable_submodule _ θ j _ ((h_witness_88 x hx).1 h_x_ne_zero)]
        · rw [indicator_of_notMem h_x_ne_zero]
          simp only [D, measurable_fibration_structure.monomial_weight]
          rw [taylor_map_of_zero _ _ ((h_witness_88 x hx).2 h_x_ne_zero)]
          ring
      rw [integral_congr_ae hae, integral_indicator h_zero_locus_prop.measurableSet, (bounded_integral_matrix.lintegral_tsum_ite_eq_change_of_vars ℂ O σ _ hσ).1]
      exact setIntegral_congr_fun h_transcendental_cond fun ξ hξ => by simp only [hσ.2.2.2 ξ hξ]
    have h_analytic_at_5 := hΛ ⟨C.lift O σ θ', hmem⟩
    simp only [Λ, LinearMap.coe_mk, AddHom.coe_mk] at h_analytic_at_5
    rw [hL, hR] at h_analytic_at_5
    have hc := congrArg conj h_analytic_at_5
    rw [Complex.conj_conj, ← integral_conj] at hc
    simp only [Function.comp_apply]
    rw [hc, ← integral_neg]
    congr 1
    funext ξ
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring

end derivative_bundle_alternative_result

theorem derivative_bundle_alternative_result : prop_implication_f_main_implication_framework := by
  exact derivative_bundle_alternative_result.rank_bound_induction

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
