import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)


namespace smooth_ae_extension

open MeasureTheory Set Filter Topology
open main_multivariable_approximation (lifting_data_valuation_ring_axioms complex_holomorphic_derivative standard_basis_vector_main_multivariable_approximation compact_support_test_function)
open scoped ContDiff

theorem cont_diff_extension_ae_equal (hk : main_prop_structure) (hw : cauchy_riemann_approximation) {n : ℕ} {B : Set (lifting_data_valuation_ring_axioms n)} {w g : lifting_data_valuation_ring_axioms n → ℂ}
    {v : lifting_data_valuation_ring_axioms n → lifting_data_valuation_ring_axioms n} (hB : IsOpen B) (hwk : locally_integrable_adjoint_condition B w v) (hg : ContDiffOn ℝ ∞ g B)
    (coeff_eval_eq : ∀ ξ ∈ B, braid_vector g ξ = v ξ) :
    ∃ f : lifting_data_valuation_ring_axioms n → ℂ, ContDiffOn ℝ ∞ f B ∧ (∀ ξ ∈ B, braid_vector f ξ = v ξ) ∧
      w =ᵐ[volume.restrict B] f := by
  have h_abs_m_bound : MeasurableSet B := hB.measurableSet
  have hgl : LocallyIntegrableOn g B volume := hg.continuousOn.locallyIntegrableOn h_abs_m_bound
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ θ, compact_support_test_function B θ → ∀ j,
      ∫ y in B, (fun y => w y - g y) y * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) = 0 := by
    intro θ hθ j
    obtain ⟨-, -, -, hdt, -, sixth_component⟩ := hk.second.parts n B g θ (standard_basis_vector_main_multivariable_approximation j) hB hg hθ
    have hpg : ∫ y in B, g y * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) = -∫ y in B, complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) * θ y := sixth_component
    have hw1 : ∫ y in B, w y * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) = -∫ y in B, v y j * θ y := hwk.2 θ hθ j
    have hK : IsCompact (tsupport fun z => complex_holomorphic_derivative θ z (standard_basis_vector_main_multivariable_approximation j)) := hdt.2.1.isCompact
    have h_param_ineq := hdt.2.2
    have hc : ContinuousOn (fun z => complex_holomorphic_derivative θ z (standard_basis_vector_main_multivariable_approximation j)) (tsupport fun z => complex_holomorphic_derivative θ z (standard_basis_vector_main_multivariable_approximation j)) :=
      hdt.1.continuous.continuousOn
    have choice_I2_lower_bound : IntegrableOn (fun y => w y * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j)) B := by
      refine IntegrableOn.of_forall_sdiff_eq_zero
        (s := tsupport fun z => complex_holomorphic_derivative θ z (standard_basis_vector_main_multivariable_approximation j)) ?_ h_abs_m_bound ?_
      · exact ((hwk.1.mono_set h_param_ineq).integrableOn_isCompact hK).mul_continuousOn hc hK
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy.2]
    have choice_alpha_exponential_bound : IntegrableOn (fun y => g y * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j)) B := by
      refine IntegrableOn.of_forall_sdiff_eq_zero
        (s := tsupport fun z => complex_holomorphic_derivative θ z (standard_basis_vector_main_multivariable_approximation j)) ?_ h_abs_m_bound ?_
      · exact ((hgl.mono_set h_param_ineq).integrableOn_isCompact hK).mul_continuousOn hc hK
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy.2]
    have e1 : ∫ y in B, (fun y => w y - g y) y * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) =
        (∫ y in B, w y * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j)) - ∫ y in B, g y * complex_holomorphic_derivative θ y (standard_basis_vector_main_multivariable_approximation j) := by
      have := integral_sub choice_I2_lower_bound choice_alpha_exponential_bound
      simp only [sub_mul] at this ⊢
      exact this
    have e2 : ∫ y in B, complex_holomorphic_derivative g y (standard_basis_vector_main_multivariable_approximation j) * θ y = ∫ y in B, v y j * θ y :=
      setIntegral_congr_fun h_abs_m_bound fun ξ hξ => by
        show braid_vector g ξ j * θ ξ = v ξ j * θ ξ
        rw [coeff_eval_eq ξ hξ]
    rw [e1, hw1, hpg, e2]
    ring
  obtain ⟨h, hh, hae⟩ := hw n B (fun y => w y - g y) hB (hwk.1.sub hgl) house_zero_eq_zero_house_function_and_theta_polynomials
  have han := ((hk.V_smoothness_transfer n B hB).1 h hh).1
  have term_uxvmsb : ContDiffOn ℝ ∞ h B := (han.contDiffOn hB.uniqueDiffOn).restrict_scalars ℝ
  refine ⟨fun y => g y + h y, hg.add term_uxvmsb, fun ξ hξ => ?_, ?_⟩
  · have dg : DifferentiableAt ℝ g ξ := (hg.contDiffAt (hB.mem_nhds hξ)).differentiableAt (by simp)
    have polynomial_hom_add_variable : DifferentiableAt ℝ h ξ :=
      (term_uxvmsb.contDiffAt (hB.mem_nhds hξ)).differentiableAt (by simp)
    have h0 : braid_vector h ξ = 0 := (hk.first.V_smoothness_transfer n h ξ polynomial_hom_add_variable).1 (han ξ hξ).differentiableAt
    funext j
    have := (hk.first.ring n g h ξ (standard_basis_vector_main_multivariable_approximation j) dg polynomial_hom_add_variable).2.1
    show complex_holomorphic_derivative (fun z => g z + h z) ξ (standard_basis_vector_main_multivariable_approximation j) = v ξ j
    rw [this, ← coeff_eval_eq ξ hξ]
    show braid_vector g ξ j + braid_vector h ξ j = braid_vector g ξ j
    rw [h0]
    simp
  · filter_upwards [hae] with y hy
    show w y = g y + h y
    rw [← hy]
    ring

theorem local_smooth_representative_on_rectification (hk : extended_prop_structure_with_germ_mass_form) (hw : cauchy_riemann_approximation) {n : ℕ} {Y : Type} [MeasurableSpace Y]
    [TopologicalSpace Y] (C : open_cover_compatible_family Y n) (hC : C.good_function_structure_probabilistic_independence_bounds) (u : Y → ℂ) (v : Y → lifting_data_valuation_ring_axioms n)
    (frame_derivative_formula : C.global_zeta_properties v) (hu : ∀ O σ, C.local_section O σ → locally_integrable_adjoint_condition O (u ∘ σ) (v ∘ σ)) (x : Y)
    (hx : x ∈ C.image_subring) :
    ∃ (B : Set (lifting_data_valuation_ring_axioms n)) (f : lifting_data_valuation_ring_axioms n → ℂ), C.local_section B (C.sec x) ∧ C.p x ∈ B ∧
      ContDiffOn ℝ ∞ f B ∧ (∀ ξ ∈ B, braid_vector f ξ = v (C.sec x ξ)) ∧
      (u ∘ C.sec x) =ᵐ[volume.restrict B] f := by
  obtain ⟨⟨O, hO, h_x_ne_zero⟩, -⟩ := hC.sec x hx
  obtain ⟨g, hg⟩ := frame_derivative_formula x hx
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hg
  have hB : C.local_section (O ∩ U) (C.sec x) :=
    ⟨hO.1.inter hUo, inter_subset_left.trans hO.2.1, hO.2.2.1.mono inter_subset_left,
      fun ξ hξ => hO.2.2.2 ξ hξ.1⟩
  obtain ⟨f, hf1, hf2, degree_bound_result⟩ := cont_diff_extension_ae_equal hk.tomain_prop_structure hw hB.1 (hu _ _ hB)
    (fun ξ hξ => (hU ξ hξ.2).1.contDiffWithinAt) (fun ξ hξ => (hU ξ hξ.2).2)
  exact ⟨O ∩ U, f, hB, ⟨h_x_ne_zero, hxU⟩, hf1, hf2, degree_bound_result⟩

theorem h_vanishes_on_U : prop_h_cone_bound_implication_chain := by
  intro hk hw n Y _ _ C u v hC frame_derivative_formula hu
  have := hC.t2
  have := hC.second
  have := hC.borel
  have hG : C.manifold_structure := hk.germ n Y C hC
  have hM : C.measure_structure_fiber_bundle_lifts_and_structures := hk.mass n Y C hC
  choose! B f hB using local_smooth_representative_on_rectification hk hw C hC u v frame_derivative_formula hu
  set u' : Y → ℂ := fun y => f y (C.p y) with hu'
  have key : ∀ x ∈ C.image_subring, ∀ ξ ∈ B x, u' (C.sec x ξ) = f x ξ := by
    intro x hx ξ hξ
    obtain ⟨hS, -, hfc, -, hae⟩ := hB x hx
    have hpy : C.p (C.sec x ξ) = ξ := hS.2.2.2 ξ hξ
    have hy : C.sec x ξ ∈ C.image_subring := by
      show C.p (C.sec x ξ) ∈ C.base
      rw [hpy]
      exact hS.2.1 hξ
    obtain ⟨hS', h_choose_7, continuous_f', -, ae_prod_measure⟩ := hB _ hy
    rw [hpy] at h_choose_7
    obtain ⟨T, hT, h_is_open_t, h_mem_t_2⟩ := eventually_nhds_iff.1 ((hG.lintegral_tsum_ite_eq_change_of_vars _ _ hS).2 ξ hξ)
    have h_is_open_w : IsOpen (T ∩ B x ∩ B (C.sec x ξ)) := (h_is_open_t.inter hS.1).inter hS'.1
    have hWx : T ∩ B x ∩ B (C.sec x ξ) ⊆ B x := inter_subset_left.trans inter_subset_right
    have h1 : f (C.sec x ξ) =ᵐ[volume.restrict (T ∩ B x ∩ B (C.sec x ξ))] f x := by
      have a1 := ae_restrict_of_ae_restrict_of_subset
        (s := T ∩ B x ∩ B (C.sec x ξ)) inter_subset_right ae_prod_measure
      have a2 := ae_restrict_of_ae_restrict_of_subset hWx hae
      filter_upwards [a1, a2, ae_restrict_mem h_is_open_w.measurableSet] with z h1 h2 hz
      rw [← h1, ← h2]
      simp only [Function.comp_apply]
      rw [hT z hz.1.1]
    have := Measure.eqOn_open_of_ae_eq h1 h_is_open_w (continuous_f'.continuousOn.mono inter_subset_right)
      (hfc.continuousOn.mono hWx)
    show f (C.sec x ξ) (C.p (C.sec x ξ)) = f x ξ
    rw [hpy]
    exact this ⟨⟨h_mem_t_2, hξ⟩, h_choose_7⟩
  have hloc : ∀ x ∈ C.image_subring, u' ∘ C.sec x =ᶠ[𝓝 (C.p x)] f x := by
    intro x hx
    obtain ⟨hS, hxB, -⟩ := hB x hx
    filter_upwards [hS.1.mem_nhds hxB] with ξ hξ using key x hx ξ hξ
  refine ⟨u', ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨hS, hxB, hfc, -⟩ := hB x hx
    exact (hfc.contDiffAt (hS.1.mem_nhds hxB)).congr_of_eventuallyEq (hloc x hx)
  · obtain ⟨hS, hxB, -, hgr, -⟩ := hB x hx
    show braid_vector (u' ∘ C.sec x) (C.p x) = v x
    have e : braid_vector (u' ∘ C.sec x) (C.p x) = braid_vector (f x) (C.p x) := by
      funext j
      simp only [braid_vector, main_multivariable_approximation.complex_holomorphic_derivative, (hloc x hx).fderiv_eq (𝕜 := ℝ)]
    rw [e, hgr _ hxB, hG.sec_eq_self x hx]
  · have hSo : ∀ x ∈ C.image_subring, IsOpen (C.sec x '' B x) := fun x hx => (hG.lintegral_tsum_ite_eq_change_of_vars _ _ (hB x hx).1).1
    obtain ⟨T, h_poly_ideal, h_continuous_4, hTU⟩ :=
      TopologicalSpace.isOpen_biUnion_countable C.image_subring (fun x => C.sec x '' B x) hSo
    have hcov : C.image_subring ⊆ ⋃ x ∈ T, C.sec x '' B x := by
      rw [hTU]
      intro x hx
      exact mem_biUnion hx ⟨C.p x, (hB x hx).2.1, hG.sec_eq_self x hx⟩
    have hmeas : MeasurableSet (⋃ x ∈ T, C.sec x '' B x) :=
      (isOpen_biUnion fun x hx => hSo x (h_poly_ideal hx)).measurableSet
    have h1 : ∀ᵐ y ∂C.μ.restrict (⋃ x ∈ T, C.sec x '' B x), u' y = u y := by
      rw [ae_restrict_biUnion_iff (fun x => C.sec x '' B x) h_continuous_4]
      intro x h_prod_ne_zero
      have hx := h_poly_ideal h_prod_ne_zero
      obtain ⟨hS, -, -, -, hae⟩ := hB x hx
      rw [(hM.ae_iff_and_integral_change_of_vars _ _ hS).1 (fun y => u' y = u y)]
      filter_upwards [hae, ae_restrict_mem hS.1.measurableSet] with ξ h1 h2
      rw [key x hx ξ h2]
      exact h1.symm
    filter_upwards [hM.h_measure_vanishing, (ae_restrict_iff' hmeas).1 h1] with y hy h
    exact h (hcov hy)

end smooth_ae_extension

theorem smooth_ae_extension : prop_h_cone_bound_implication_chain := by
  exact smooth_ae_extension.h_vanishes_on_U

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
