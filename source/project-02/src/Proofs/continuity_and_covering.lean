import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace prop_implication_l_holds

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

theorem sum_sq_norms_continuous {m : ℕ} : Continuous fun z : lifting_data_valuation_ring_axioms m => squared_norm_sum_main_multivariable_approximation z := by
  unfold squared_norm_sum_main_multivariable_approximation
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2

theorem continuous_projection_from_pair {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y] {m : ℕ}
    (C : open_cover_compatible_family Y m) (hp : Continuous C.p) : Continuous C.α := by
  show Continuous fun x => Real.log (1 + squared_norm_sum_main_multivariable_approximation (C.p x))
  refine Continuous.log (continuous_const.add (sum_sq_norms_continuous.comp hp)) fun x => ?_
  have : 0 ≤ squared_norm_sum_main_multivariable_approximation (C.p x) := Finset.sum_nonneg fun i _ => by positivity
  linarith

theorem beta_re_strictly_interior {m : ℕ} (a : lifting_data_valuation_ring_axioms (m + 1)) (B N Ω : Set (lifting_data_valuation_ring_axioms (m + 1)))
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

theorem h_vanishes_on_U : prop_implication_l_main_implication_framework := by
  intro extended_scheme_structure_instance scaled_y0_plus_theta _ analytic_continuation_imaginary_axis h_analytic_cont
  obtain ⟨c, hc⟩ := h_analytic_cont
  refine ⟨10 * c, ?_⟩
  intro n Y _ _ C a B φ f M hC hB hBc h_closure_subset_2 hφ hf hM
  have stalk_ring_hom_compatibility : C.manifold_structure := extended_scheme_structure_instance.germ (n + 1) Y C hC
  have bound_witness_2 : B ⊆ C.base := subset_closure.trans h_closure_subset_2
  have hφc : ContinuousOn φ C.image_subring := (stalk_ring_hom_compatibility.smooth ℝ φ hφ.1).1
  have h_compact_support_2 : ContinuousOn (φ + C.α) C.image_subring :=
    hφc.add (continuous_projection_from_pair C hC.cont).continuousOn
  obtain ⟨N, g, is_open_n, h_valuation_bound_19, h_analytic_cont_2, hg, hgf, h_analytic_cont_result⟩ := analytic_continuation_imaginary_axis n Y C a (φ + C.α) f hC h_compact_support_2 hf
  have hell : Continuous (cross_rel a) :=
    continuous_iff_continuousAt.2 fun z => ((scaled_y0_plus_theta n a).1 z).1.continuousAt
  obtain ⟨ε, hε, epsilon_minus_one_mem, h_witness_89⟩ := beta_re_strictly_interior a B N C.base hBc h_closure_subset_2 is_open_n h_analytic_cont_2 hell
  set S := B ∩ {z | ‖cross_rel a z‖ < ε} with hS
  have hSo : IsOpen S := hB.1.inter (isOpen_lt hell.norm continuous_const)
  have h_mem_omega : S ⊆ C.base := h_witness_89.trans h_valuation_bound_19
  have hCB : (C.restrict_embedding_to_smaller_subalgebra B).good_function_structure_probabilistic_independence_bounds := stalk_ring_hom_compatibility.restrict B hB.1 bound_witness_2
  have hCS : (C.restrict_embedding_to_smaller_subalgebra S).good_function_structure_probabilistic_independence_bounds := stalk_ring_hom_compatibility.restrict S hSo h_mem_omega
  have h_c0_le_n : (C.restrict_embedding_to_smaller_subalgebra N).good_function_structure_probabilistic_independence_bounds := stalk_ring_hom_compatibility.restrict N is_open_n h_valuation_bound_19
  have manifold_structure_instance : (C.restrict_embedding_to_smaller_subalgebra N).manifold_structure := extended_scheme_structure_instance.germ (n + 1) Y (C.restrict_embedding_to_smaller_subalgebra N) h_c0_le_n
  have mass_fiber_lifts : (C.restrict_embedding_to_smaller_subalgebra S).measure_structure_fiber_bundle_lifts_and_structures := extended_scheme_structure_instance.mass (n + 1) Y (C.restrict_embedding_to_smaller_subalgebra S) hCS
  have alg_elem_in_bot_over_alg_closed : ContinuousOn g (C.restrict_embedding_to_smaller_subalgebra N).image_subring :=
    (manifold_structure_instance.smooth ℂ g (manifold_structure_instance.V_smoothness_transfer g hg).1).1
  have hwc : ContinuousOn (wt g (φ + C.α)) (C.restrict_embedding_to_smaller_subalgebra S).image_subring := by
    have hsub : (C.restrict_embedding_to_smaller_subalgebra S).image_subring ⊆ (C.restrict_embedding_to_smaller_subalgebra N).image_subring := fun x hx => h_witness_89 hx
    have h_support_subset : (C.restrict_embedding_to_smaller_subalgebra S).image_subring ⊆ C.image_subring := fun x hx => h_mem_omega hx
    unfold wt
    exact ENNReal.continuous_ofReal.comp_continuousOn
      (((alg_elem_in_bot_over_alg_closed.mono hsub).norm.pow 2).mul (h_compact_support_2.mono h_support_subset).neg.rexp)
  have top_val_eq : ∫⁻ x in (C.restrict_embedding_to_smaller_subalgebra B).p ⁻¹' ((C.restrict_embedding_to_smaller_subalgebra B).base ∩ {z | ‖cross_rel a z‖ < ε}),
      wt g (φ + (C.restrict_embedding_to_smaller_subalgebra B).α) x ∂(C.restrict_embedding_to_smaller_subalgebra B).μ ≤
        ENNReal.ofReal (ε ^ 2) * ((10 * M : ℝ≥0) : ℝ≥0∞) := by
    have := hC.borel
    have local_smoothness_2 : MeasurableSet (C.p ⁻¹' S) := (hSo.preimage hC.cont).measurableSet
    have hμ : ((C.restrict_embedding_to_smaller_subalgebra B).μ).restrict
        ((C.restrict_embedding_to_smaller_subalgebra B).p ⁻¹' ((C.restrict_embedding_to_smaller_subalgebra B).base ∩ {z | ‖cross_rel a z‖ < ε})) =
          (C.restrict_embedding_to_smaller_subalgebra S).μ := by
      show (C.μ.restrict (C.p ⁻¹' B)).restrict (C.p ⁻¹' S) = C.μ.restrict (C.p ⁻¹' S)
      rw [Measure.restrict_restrict local_smoothness_2, inter_eq_left.2 (preimage_mono inter_subset_left)]
    rw [hμ]
    refine (mass_fiber_lifts.fibre _ hwc).trans_le ?_
    calc ∫⁻ ξ in (C.restrict_embedding_to_smaller_subalgebra S).base, ∑' x : (C.restrict_embedding_to_smaller_subalgebra S).p ⁻¹' {ξ}, wt g (φ + C.α) x
        ≤ ∫⁻ ξ in S, 3 * ∑' x : C.p ⁻¹' {pair_shift a (Fin.tail ξ)}, wt f (φ + C.α) x :=
          setLIntegral_mono' hSo.measurableSet fun ξ hξ => h_analytic_cont_result ξ (h_witness_89 hξ)
      _ ≤ ∫⁻ ξ in {z | ‖cross_rel a z‖ < ε},
            3 * ∑' x : C.p ⁻¹' {pair_shift a (Fin.tail ξ)}, wt f (φ + C.α) x :=
          lintegral_mono_set inter_subset_right
      _ ≤ ENNReal.ofReal (Real.pi * ε ^ 2) *
            ∫⁻ η, 3 * ∑' x : C.p ⁻¹' {pair_shift a η}, wt f (φ + C.α) x :=
          (scaled_y0_plus_theta n a).2.2 (fun η => 3 * ∑' x : C.p ⁻¹' {pair_shift a η}, wt f (φ + C.α) x) ε
      _ = ENNReal.ofReal (Real.pi * ε ^ 2) * (3 * C.fiber_sum_integral a (wt f (φ + C.α))) :=
          congrArg (fun t => ENNReal.ofReal (Real.pi * ε ^ 2) * t)
            (lintegral_const_mul' 3 _ (by norm_num))
      _ ≤ ENNReal.ofReal (Real.pi * ε ^ 2) * (3 * M) := by gcongr
      _ = ENNReal.ofReal (Real.pi * ε ^ 2) * 3 * M := by ring
      _ ≤ ENNReal.ofReal (ε ^ 2) * 10 * M := mul_le_mul_of_nonneg_right (pi_times_eps_sq_bound ε) zero_le
      _ = ENNReal.ofReal (ε ^ 2) * ((10 * M : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
  have h_bound_on_o : (C.restrict_embedding_to_smaller_subalgebra B).smooth_nonneg_potential φ :=
    ⟨fun x hx => hφ.1 x (bound_witness_2 hx), fun x hx v => hφ.2 x (bound_witness_2 hx) v⟩
  have h_bound_instance : ((C.restrict_embedding_to_smaller_subalgebra B).restrict_embedding_to_smaller_subalgebra ((C.restrict_embedding_to_smaller_subalgebra B).base ∩ {z | ‖cross_rel a z‖ < ε})).monodromy_around_circle g :=
    fun x hx => hg x (h_witness_89 hx)
  obtain ⟨F, hF, hFg, f_exists⟩ :=
    hc n Y (C.restrict_embedding_to_smaller_subalgebra B) a φ g ε (10 * M) hCB hB h_bound_on_o hε epsilon_minus_one_mem h_bound_instance top_val_eq
  refine ⟨F, hF, fun x hxB hx0 => (hFg x hxB hx0).trans (hgf x (bound_witness_2 hxB) hx0), ?_⟩
  calc ∫⁻ x in C.p ⁻¹' B, wt F (φ + 2 • C.α) x ∂C.μ
      = ∫⁻ x, wt F (φ + 2 • (C.restrict_embedding_to_smaller_subalgebra B).α) x ∂(C.restrict_embedding_to_smaller_subalgebra B).μ := rfl
    _ ≤ c * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation a) * ((10 * M : ℝ≥0) : ℝ≥0∞) := f_exists
    _ = ((10 * c : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (1 + squared_norm_sum_main_multivariable_approximation a) * M := by push_cast; ring

end prop_implication_l_holds

theorem prop_implication_l_holds : prop_implication_l_main_implication_framework := by
  exact _root_.bounded_height_framework.height_bound_conjectures_2.main_implication_framework.prop_implication_l_holds.h_vanishes_on_U

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
