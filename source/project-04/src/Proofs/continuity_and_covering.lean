import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace prop_implication_l_holds

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

theorem squared_norm_continuous_on_complex_vectors {m : ℕ} : Continuous fun z : complex_vector_main_multivariable_approximation m => squared_norm_sum_main_multivariable_approximation z := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

theorem continuous_projection_from_pair {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {m : ℕ}
    (C : measurable_fibration_structure Y m) (hp : Continuous C.p) : Continuous C.α := by
  show Continuous fun x => Real.log (1 + squared_norm_sum_main_multivariable_approximation (C.p x))
  refine Continuous.log (continuous_const.add (squared_norm_continuous_on_complex_vectors.comp hp)) fun x => ?_
  have : 0 ≤ squared_norm_sum_main_multivariable_approximation (C.p x) := Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem finite_set_separation_bound {m : ℕ} (a : complex_vector_main_multivariable_approximation (m + 1)) (B N Ω : Set (complex_vector_main_multivariable_approximation (m + 1)))
    (hK : IsCompact (closure B)) (h_closure_subset_2 : closure B ⊆ Ω) (hN : IsOpen N)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ z ∈ Ω, cross_rel a z = 0 → z ∈ N) (hcont : Continuous (cross_rel a)) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ B ∩ {z | ‖cross_rel a z‖ < ε} ⊆ N := by
  have hK' : IsCompact (closure B \ N) := hK.diff hN
  rcases (closure B \ N).eq_empty_or_nonempty with h | h
  · refine ⟨1, one_pos, le_rfl, fun z hz => ?_⟩
    by_contra h_kappa_in_set
    have hz' : z ∈ closure B \ N := ⟨subset_closure hz.1, h_kappa_in_set⟩
    rw [h] at hz'
    exact hz'
  · obtain ⟨z0, norm_nonneg_z, exists_orthogonal_nilpotent_element⟩ := hK'.exists_isMinOn h hcont.norm.continuousOn
    have hpos : 0 < ‖cross_rel a z0‖ := by
      rw [norm_pos_iff]
      intro h0
      exact norm_nonneg_z.2 (house_zero_eq_zero_house_function_and_theta_polynomials z0 (h_closure_subset_2 norm_nonneg_z.1) h0)
    refine ⟨min ‖cross_rel a z0‖ 1, lt_min hpos one_pos, min_le_right _ _, fun z hz => ?_⟩
    by_contra h_kappa_in_set
    have hm : ‖cross_rel a z0‖ ≤ ‖cross_rel a z‖ :=
      isMinOn_iff.mp exists_orthogonal_nilpotent_element z ⟨subset_closure hz.1, h_kappa_in_set⟩
    have hlt : ‖cross_rel a z‖ < ‖cross_rel a z0‖ := lt_of_lt_of_le hz.2 (min_le_left _ _)
    exact absurd hm (not_le.mpr hlt)

theorem pi_times_eps_sq_bound (ε : ℝ) :
    ENNReal.ofReal (Real.pi * ε ^ 2) * 3 ≤ ENNReal.ofReal (ε ^ 2) * 10 := by
  have h1 : ENNReal.ofReal (Real.pi * ε ^ 2 * 3) = ENNReal.ofReal (Real.pi * ε ^ 2) * 3 := by
    rw [ENNReal.ofReal_mul (p := Real.pi * ε ^ 2) (q := 3) (by positivity), ENNReal.ofReal_ofNat]
  have h2 : ENNReal.ofReal (ε ^ 2 * 10) = ENNReal.ofReal (ε ^ 2) * 10 := by
    rw [ENNReal.ofReal_mul (p := ε ^ 2) (q := 10) (by positivity), ENNReal.ofReal_ofNat]
  rw [← h1, ← h2]
  apply ENNReal.ofReal_le_ofReal
  have hπ : Real.pi < 10 / 3 := by
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  nlinarith [hπ, sq_nonneg ε]

theorem rank_bound_induction : prop_implication_l_main_implication_framework := by
  intro full_closure_structure_instance step_matrix_sub _ analytic_continuation_imaginary_axis h_analytic_cont
  obtain ⟨c, hc⟩ := h_analytic_cont
  refine ⟨10 * c, ?_⟩
  intro n Y _ _ C a B φ f M hC hB hBc h_closure_subset_2 hφ hf hM
  have stalk_ring_hom_condition_implies_extension : C.manifold_structure := full_closure_structure_instance.germ (n + 1) Y C hC
  have bound_witness_2 : B ⊆ C.base := subset_closure.trans h_closure_subset_2
  have hφc : ContinuousOn φ C.base_preimage := (stalk_ring_hom_condition_implies_extension.smooth ℝ φ hφ.1).1
  have h_compact_support_3 : ContinuousOn (φ + C.α) C.base_preimage :=
    hφc.add (continuous_projection_from_pair C hC.cont).continuousOn
  obtain ⟨N, g, is_open_n, h_valuation_bound_23, h_analytic_cont_2, hg, hgf, h_analytic_cont_result⟩ := analytic_continuation_imaginary_axis n Y C a (φ + C.α) f hC h_compact_support_3 hf
  have hell : Continuous (cross_rel a) :=
    continuous_iff_continuousAt.2 fun z => ((step_matrix_sub n a).1 z).1.continuousAt
  obtain ⟨ε, hε, epsilon_minus_one_mem, h_witness_57⟩ := finite_set_separation_bound a B N C.base hBc h_closure_subset_2 is_open_n h_analytic_cont_2 hell
  set S := B ∩ {z | ‖cross_rel a z‖ < ε} with hS
  have hSo : IsOpen S := hB.1.inter (isOpen_lt hell.norm continuous_const)
  have h_mem_omega : S ⊆ C.base := h_witness_57.trans h_valuation_bound_23
  have hCB : (C.mk_chart_data B).good_function_structure_probabilistic_independence_bounds := stalk_ring_hom_condition_implies_extension.restrict B hB.1 bound_witness_2
  have hCS : (C.mk_chart_data S).good_function_structure_probabilistic_independence_bounds := stalk_ring_hom_condition_implies_extension.restrict S hSo h_mem_omega
  have h_c0_le_n : (C.mk_chart_data N).good_function_structure_probabilistic_independence_bounds := stalk_ring_hom_condition_implies_extension.restrict N is_open_n h_valuation_bound_23
  have manifold_structure_instance : (C.mk_chart_data N).manifold_structure := full_closure_structure_instance.germ (n + 1) Y (C.mk_chart_data N) h_c0_le_n
  have mass_fiber_lifts : (C.mk_chart_data S).measure_structure_fiber_bundle_lifts_and_structures := full_closure_structure_instance.mass (n + 1) Y (C.mk_chart_data S) hCS
  have alg_elem_in_bot_over_alg_closed : ContinuousOn g (C.mk_chart_data N).base_preimage :=
    (manifold_structure_instance.smooth ℂ g (manifold_structure_instance.V_smoothness_transfer g hg).1).1
  have hwc : ContinuousOn (wt g (φ + C.α)) (C.mk_chart_data S).base_preimage := by
    have hsub : (C.mk_chart_data S).base_preimage ⊆ (C.mk_chart_data N).base_preimage := fun x hx => h_witness_57 hx
    have h_support_subset_2 : (C.mk_chart_data S).base_preimage ⊆ C.base_preimage := fun x hx => h_mem_omega hx
    unfold wt
    exact ENNReal.continuous_ofReal.comp_continuousOn
      (((alg_elem_in_bot_over_alg_closed.mono hsub).norm.pow 2).mul (h_compact_support_3.mono h_support_subset_2).neg.rexp)
  have top_val_eq : ∫⁻ x in (C.mk_chart_data B).p ⁻¹' ((C.mk_chart_data B).base ∩ {z | ‖cross_rel a z‖ < ε}),
      wt g (φ + (C.mk_chart_data B).α) x ∂(C.mk_chart_data B).μ ≤
        ENNReal.ofReal (ε ^ 2) * ((10 * M : ℝ≥0) : ℝ≥0∞) := by
    have := hC.borel
    have local_smoothness : MeasurableSet (C.p ⁻¹' S) := (hSo.preimage hC.cont).measurableSet
    have hμ : ((C.mk_chart_data B).μ).restrict
        ((C.mk_chart_data B).p ⁻¹' ((C.mk_chart_data B).base ∩ {z | ‖cross_rel a z‖ < ε})) =
          (C.mk_chart_data S).μ := by
      show (C.μ.restrict (C.p ⁻¹' B)).restrict (C.p ⁻¹' S) = C.μ.restrict (C.p ⁻¹' S)
      rw [Measure.restrict_restrict local_smoothness, inter_eq_left.2 (preimage_mono inter_subset_left)]
    rw [hμ]
    refine (mass_fiber_lifts.fibre _ hwc).trans_le ?_
    calc ∫⁻ ξ in (C.mk_chart_data S).base, ∑' x : (C.mk_chart_data S).p ⁻¹' {ξ}, wt g (φ + C.α) x
        ≤ ∫⁻ ξ in S, 3 * ∑' x : C.p ⁻¹' {pair_shift a (Fin.tail ξ)}, wt f (φ + C.α) x :=
          setLIntegral_mono' hSo.measurableSet fun ξ hξ => h_analytic_cont_result ξ (h_witness_57 hξ)
      _ ≤ ∫⁻ ξ in {z | ‖cross_rel a z‖ < ε},
            3 * ∑' x : C.p ⁻¹' {pair_shift a (Fin.tail ξ)}, wt f (φ + C.α) x :=
          lintegral_mono_set inter_subset_right
      _ ≤ ENNReal.ofReal (Real.pi * ε ^ 2) *
            ∫⁻ η, 3 * ∑' x : C.p ⁻¹' {pair_shift a η}, wt f (φ + C.α) x :=
          (step_matrix_sub n a).2.2 (fun η => 3 * ∑' x : C.p ⁻¹' {pair_shift a η}, wt f (φ + C.α) x) ε
      _ = ENNReal.ofReal (Real.pi * ε ^ 2) * (3 * C.fiber_sum_integral a (wt f (φ + C.α))) :=
          congrArg (fun t => ENNReal.ofReal (Real.pi * ε ^ 2) * t)
            (lintegral_const_mul' 3 _ (by norm_num))
      _ ≤ ENNReal.ofReal (Real.pi * ε ^ 2) * (3 * M) := by gcongr
      _ = ENNReal.ofReal (Real.pi * ε ^ 2) * 3 * M := by ring
      _ ≤ ENNReal.ofReal (ε ^ 2) * 10 * M := mul_le_mul_of_nonneg_right (pi_times_eps_sq_bound ε) zero_le
      _ = ENNReal.ofReal (ε ^ 2) * ((10 * M : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
  have h_bound_on_o : (C.mk_chart_data B).smooth_nonneg_potential φ :=
    ⟨fun x hx => hφ.1 x (bound_witness_2 hx), fun x hx v => hφ.2 x (bound_witness_2 hx) v⟩
  have h_bound_instance : ((C.mk_chart_data B).mk_chart_data ((C.mk_chart_data B).base ∩ {z | ‖cross_rel a z‖ < ε})).holomorphic_on_chart g :=
    fun x hx => hg x (h_witness_57 hx)
  obtain ⟨F, hF, hFg, f_exists⟩ :=
    hc n Y (C.mk_chart_data B) a φ g ε (10 * M) hCB hB h_bound_on_o hε epsilon_minus_one_mem h_bound_instance top_val_eq
  refine ⟨F, hF, fun x hxB hx0 => (hFg x hxB hx0).trans (hgf x (bound_witness_2 hxB) hx0), ?_⟩
  calc ∫⁻ x in C.p ⁻¹' B, wt F (φ + 2 • C.α) x ∂C.μ
      = ∫⁻ x, wt F (φ + 2 • (C.mk_chart_data B).α) x ∂(C.mk_chart_data B).μ := rfl
    _ ≤ c * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation a) * ((10 * M : ℝ≥0) : ℝ≥0∞) := f_exists
    _ = ((10 * c : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation a) * M := by push_cast; ring

end prop_implication_l_holds

theorem prop_implication_l_holds : prop_implication_l_main_implication_framework := by
  exact _root_.bounded_height_framework.height_bound_conjectures_2.main_implication_framework.prop_implication_l_holds.rank_bound_induction

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
